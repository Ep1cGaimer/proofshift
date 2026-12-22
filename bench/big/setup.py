"""The two repos of the big test, and how to open them."""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "src"))

from nightlemma.repo import Repo  # noqa: E402

HOME = Path(os.environ.get("BIG_HOME", "/home/user/big"))
PYTHON = str(HOME / "venv" / "bin" / "python")


def text_method(call: str, args: list[object], ret: object, raises: bool = False) -> dict[str, object]:
    return {"name": "str_" + call.split("(")[0].split(".")[-1], "pattern": call, "args": args, "ret": ret, "raises": raises}


TEXT = [
    text_method("$1.strip()", ["str"], "str"), text_method("$1.lower()", ["str"], "str"), text_method("$1.upper()", ["str"], "str"),
    text_method("$1.startswith($2)", ["str", "str"], "bool"), text_method("$1.endswith($2)", ["str", "str"], "bool"),
    text_method("$1.replace($2, $3)", ["str", "str", "str"], "str"), text_method("$1.splitlines()", ["str"], ["list", "str"]),
]  # fmt: skip


def known(which: str) -> list[str]:
    """Tests that fail before anything is changed."""
    file = HERE.parents[1] / "runs" / "big" / f"suite-{which}-start.json"
    return [t for t, o in json.loads(file.read_text())["tests"].items() if o == "failed"] if file.exists() else []


def sympy(root: Path | None = None) -> Repo:
    names = {"MPZ": "int", "dup": "list", "Domain": "ZZ", "monom": "seq", "Er": "int", "Eeuclid": "int", "Ef": "int", "Eabs": "int", "Eordered": "int"}
    ints = ["int", "int"]
    gcdex = ["tuple", "int", "int", "int"]
    # Left as unknown functions. A proof may only use that equal inputs give equal outputs.
    externs = [
        {"name": "ring_invert", "pattern": "K.invert($1, $2)", "args": ints, "ret": "int", "raises": True},
        {"name": "ring_gcd", "pattern": "K.gcd($1, $2)", "args": ints, "ret": "int", "raises": False},
        {"name": "ring_lcm", "pattern": "K.lcm($1, $2)", "args": ints, "ret": "int", "raises": False},
        {"name": "ring_gcdex", "pattern": "K.gcdex($1, $2)", "args": ints, "ret": gcdex, "raises": False},
        {"name": "ring_exquo", "pattern": "K.exquo($1, $2)", "args": ints, "ret": "int", "raises": True},
        {"name": "ring_sqrt", "pattern": "K.sqrt($1)", "args": ["int"], "ret": "int", "raises": True},
        {"name": "ring_factorial", "pattern": "K.factorial($1)", "args": ["int"], "ret": "int", "raises": True},
        {"name": "zz_gcdex", "pattern": "ZZ.gcdex($1, $2)", "args": ints, "ret": gcdex, "raises": False},
        {"name": "invert", "pattern": "invert($1, $2)", "args": ints, "ret": "int", "raises": True},
        {"name": "gcd", "pattern": "gcd($1, $2)", "args": ints, "ret": "int", "raises": False},
        {"name": "math_gcd", "pattern": "math.gcd($1, $2)", "args": ints, "ret": "int", "raises": False},
        {"name": "igcd", "pattern": "igcd($1, $2)", "args": ints, "ret": "int", "raises": False},
        {"name": "isqrt", "pattern": "isqrt($1)", "args": ["int"], "ret": "int", "raises": True},
        {"name": "powmod", "pattern": "pow($1, $2, $3)", "args": ["int"] * 3, "ret": "int", "raises": True},
        {"name": "ring_revert", "pattern": "K.revert($1)", "args": ["int"], "ret": "int", "raises": True},
        {"name": "use_heu_gcd", "pattern": "query('USE_HEU_GCD')", "args": [], "ret": "bool", "raises": False},
        {"name": "prod_one", "pattern": "prod($1, start=K.one)", "args": [["list", "int"]], "ret": "int", "raises": False},
        {"name": "prod", "pattern": "prod($1)", "args": [["list", "int"]], "ret": "int", "raises": False},
        {"name": "bit_length", "pattern": "$1.bit_length()", "args": ["int"], "ret": "int", "raises": False},
    ]  # fmt: skip
    equal = [{"name": f"same{i}", "pattern": p, "args": ["int"], "ret": "int", "raises": False} for i, p in enumerate(("as_int($1)", "MPZ($1)", "K.convert($1)", "int(MPZ($1))"))]
    space = {"K": "sympy.polys.domains:ZZ", "ZZ": "sympy.polys.domains:ZZ", "invert": "sympy.external.gmpy:invert", "gcd": "sympy.external.gmpy:gcd", "math": "math",
             "igcd": "sympy.core.intfunc:igcd", "isqrt": "math:isqrt", "query": "sympy.polys.polyconfig:query", "prod": "math:prod"}  # fmt: skip
    return Repo(root or HOME / "sympy", "sympy", HOME / "types" / "sympy", names=names, externs=externs, equal=equal, space=space, fixed={("sympy.external.gmpy", "GROUND_TYPES"): "python"}, python=PYTHON, tests={"sympy.ntheory.residue_ntheory": ["sympy/ntheory/tests/test_residue.py"]}, known_failures=known("sympy"))


def pytorch(root: Path | None = None) -> Repo:
    """The installed 2.16.0 package, whose Python files are the ones in the repo at that tag. The tests come from the repo."""
    shapes = str(HERE / "test_shapes_replay.py")
    tests = {
        "torch.jit._shape_functions": [shapes],
        "torch._functorch._aot_autograd.codegen": ["functorch/test_codegen_runtime_wrapper.py", "functorch/test_codegen_dedup.py", "functorch/test_codegen_debug_assert.py"],
        "torch._inductor.cpp_builder": ["inductor/test_cpp_builder.py"],
        # No test file is named after these, so they get small ones whose runs reached the function.
        "torch._inductor.ir": ["inductor/test_compile.py"],
        "torch._inductor.utils": ["inductor/test_compile.py"],
        "torch._inductor.runtime.triton_heuristics": ["inductor/test_template_heuristics_registry.py"],
        "torch.distributed._local_tensor": ["distributed/test_local_tensor.py"],
    }
    checkout = HOME / "pytorch" / "test"
    repo = Repo(root or HOME / "trees" / "pytorch-start", "torch", HOME / "types" / "pytorch", names={}, externs=TEXT, python=PYTHON, tests=tests, known_failures=known("pytorch"), extra_path=[str(HERE), str(HERE / "shims"), str(checkout)])
    repo.test_home, repo.test_flags = checkout, ["-c", "/dev/null", "--rootdir", ".", "-W", "ignore"]
    return repo


OPEN = {"sympy": sympy, "pytorch": pytorch}
