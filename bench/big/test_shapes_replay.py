"""PyTorch's shape functions against PyTorch itself.

`torch/jit/_shape_functions.py` works out the size of an operation's result from the sizes that go in. PyTorch tests these functions
in C++, from a file that is generated out of the Python one, so a changed Python file is not looked at there. This does the same check
on the Python functions: it runs PyTorch's own sample inputs (OpInfo) and compares the size that the function gives with the real one.
A few operations take sizes that PyTorch's shape functions don't know yet, such as images without a batch. Those answers of the untouched
code are listed in `shapes-known.json` and left alone. Importing the module also compiles every shape function with TorchScript, as PyTorch does when that file is loaded.
"""

import inspect
import json
import os
import re

from pathlib import Path

import pytest
import torch
from torch.jit import _shape_functions as shapes
from torch.testing._internal.common_methods_invocations import op_db
from torch.utils._python_dispatch import TorchDispatchMode

BY_SCRIPT = {id(script): function for function, script in shapes.script_func_map.items()}


def kind(schema):
    """An operation by its name and the types it takes. Newer PyTorch writes SymInt and ScalarType where the shape file still has int."""
    types = [re.sub(r"\([a-z]!?\)", "", re.sub(r"SymInt|ScalarType|Layout|MemoryFormat", "int", str(a.type))) for a in schema.arguments]
    return schema.name, schema.overload_name, *types


FOR_OP = {kind(torch._C.parse_schema(schema)): BY_SCRIPT[id(script)] for schema, script in shapes.shape_compute_graph_mapping.items()}
SAMPLES = 60
LIST = Path(__file__).with_name("shapes-known.json")
KNOWN = set(json.loads(LIST.read_text())) if LIST.exists() else set()


def plain(value):
    if isinstance(value, torch.Tensor):
        return list(value.shape)
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    return value


class Watch(TorchDispatchMode):
    """Sees every basic operation that a sample runs."""

    def __init__(self):
        super().__init__()
        self.wrong = []
        self.seen = 0

    def __torch_dispatch__(self, func, types, args=(), kwargs=None):
        kwargs = kwargs or {}
        spec = func._schema.arguments
        given = [args[i] if i < len(args) else kwargs.get(a.name, a.default_value) for i, a in enumerate(spec)]
        out = func(*args, **kwargs)
        function = FOR_OP.get(kind(func._schema))
        if function is not None:
            inputs = [plain(v) for v in given][: len(inspect.signature(function).parameters)]
            self.seen += 1
            try:
                got = function(*inputs)
            except Exception as error:
                got = f"{type(error).__name__}: {error}"
            real = [list(o.shape) for o in out if isinstance(o, torch.Tensor)] if isinstance(out, (tuple, list)) else list(out.shape) if isinstance(out, torch.Tensor) else None
            if real is not None and (list(map(list, got)) if isinstance(got, tuple) else got) != real:
                note = f"{func} {inputs} gives {got}, and the real result has {real}"
                if note not in KNOWN and note not in self.wrong:
                    self.wrong.append(note)
        return out


@pytest.mark.parametrize("op", op_db, ids=lambda op: f"{op.name}_{op.variant_test_name}")
def test_shape(op):
    dtype = torch.float32 if torch.float32 in op.supported_dtypes("cpu") else torch.int64 if torch.int64 in op.supported_dtypes("cpu") else None
    if dtype is None:
        pytest.skip("no plain type on the CPU")
    torch.manual_seed(0)
    watch = Watch()
    # In inference mode the watch sees operations whole, such as conv2d. Without gradients it sees the parts they are made of.
    for mode in (torch.inference_mode, torch.no_grad):
        with mode():
            for number, sample in enumerate(op.sample_inputs("cpu", dtype, requires_grad=False)):
                if number >= SAMPLES:
                    break
                with watch:
                    try:
                        op(sample.input, *sample.args, **sample.kwargs)
                    except (RuntimeError, NotImplementedError, TypeError, ValueError, AssertionError):
                        continue  # the operation itself doesn't run here
    if not watch.seen:
        pytest.skip("no shape function for this operation")
    if os.environ.get("SHAPES_RECORD"):
        LIST.write_text(json.dumps(sorted(KNOWN.union(watch.wrong)), indent=0) + "\n")
        KNOWN.update(watch.wrong)
    assert not watch.wrong, watch.wrong[:3]
