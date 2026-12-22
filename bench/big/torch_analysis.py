"""What PyTorch's shape analysis finds when it uses the Python shape functions of one tree.

    torch_analysis.py run OUT.json          with PYTHONPATH pointing at the tree
    torch_analysis.py compare START.json CHANGED.json

The shape functions are compiled, and the analysis runs them on sizes that are only partly known. So it matters which operations a
function uses, and not only which values it returns: a function can be right on every input and still tell the analysis less.
Sizes are written as numbers, and as a, b, c for the ones that are unknown but equal to each other.
"""

import json
import re
import sys
from pathlib import Path

CASES = [  # what to compute, and the sizes of x and y with None for unknown
    ("x * y", [None, None], [None, None]), ("x * y", [4, None, 8], [8]), ("x * y", [None, 3], [5, 1, 3]),
    ("torch.lerp(x, y, y)", [4, None], [4, 1]), ("x.expand_as(y)", [None, 3], [None, None]), ("x.expand([4, 3, -1])", [None], None),
    ("x.view([3, -1])", [3, 8], None), ("x.view([3, -1])", [None, 8], None), ("x.view([3, 4])", [None, None], None),
    ("torch.dropout(x, 0.1, False)", [None, 3], None), ("torch.relu(x)", [None, 3], None), ("torch.tanh(x)", [None, None, 7], None),
    ("torch.softmax(x, 1)", [None, 3], None), ("x.unsqueeze(1)", [None, 3], None), ("x.unsqueeze(-1)", [None, 3], None),
    ("x.squeeze()", [1, 3], None), ("x.squeeze(1)", [None, 1, 3], None), ("x.squeeze(1)", [None, 4, 3], None), ("x.squeeze([0, 1])", [1, 1, None, 1], None), ("x.squeeze([0, -1])", [1, 1, 5, None], None),
    ("x.select(1, 0)", [None, 8, None], None), ("x.select(0, -1)", [None, 8, None], None), ("x.transpose(0, -1)", [None, 8, None], None), ("x.t()", [None, 8], None),
    ("x[1:3]", [None, 3], None), ("x[1:3]", [8, None], None), ("x[:, 1:]", [None, 8], None), ("torch.index_select(x, 1, y)", [None, 3], [7]), ("torch.embedding(x, y)", [None, 3], [7, None]),
    ("x.permute([2, 0, 1])", [None, 3, 4], None), ("x.permute([-1, 0, 1])", [None, None, 4], None), ("x.flatten(1, -1)", [None, 3, 4], None), ("x.flatten(1, -1)", [4, None, 4, 5], None), ("x.flatten(0, 1)", [4, 3, None, 5], None),
    ("torch.cat([x, y], 1)", [None, 3], [None, 4]), ("torch.stack([x, y], 0)", [None, 3], [None, 3]), ("torch.topk(x, 2)[0]", [None, 5], None), ("torch.topk(x, 2)[0]", [7, None], None),
    ("torch.argmax(x, 1, False)", [None, 3, 4], None), ("torch.argmax(x, -1, True)", [None, 3, 4], None), ("torch.mm(x, y)", [None, 3], [3, None]), ("torch.bmm(x, y)", [None, 2, 3], [None, 3, 4]), ("torch.matmul(x, y)", [None, 3], [3, 5]),
    ("torch.conv1d(x, y)", [None, 3, 20], [6, 3, 3]), ("torch.conv2d(x, y)", [None, 3, 20, 20], [6, 3, 3, 3]), ("torch.conv2d(x, y)", [1, 3, None, 20], [6, 3, 3, 3]), ("torch.conv3d(x, y)", [None, 3, 20, 20, 20], [6, 3, 3, 3, 3]),
    ("torch.convolution(x, y, None, [1, 1], [1, 1], [1, 1], False, [0, 0], 1)", [None, 3, 20, 20], [6, 3, 3, 3]), ("torch.max_pool2d(x, [2, 2], [2, 2], [1, 1])", [None, 3, 8, 8], None), ("torch.max_pool2d(x, [2, 2], [2, 2], [1, 1])", [None, None, None, None], None),
    ("torch._C._nn.max_pool2d_with_indices(x, [2, 2], [2, 2], [1, 1])[0]", [None, 3, 8, 8], None), ("torch._C._nn.adaptive_avg_pool2d(x, [5, 5])", [None, 3, 8, 9], None),
    ("torch.batch_norm(x, None, None, None, None, True, 0.1, 0.1, True)", [None, 3, 4], None), ("torch.native_batch_norm(x, None, None, None, None, True, 0.1, 0.1)[1]", [None, 3, 4], None), ("torch.native_layer_norm(x, [4], None, None, 0.1)[1]", [None, 3, 4], None),
]  # fmt: skip


def run(out: Path) -> None:
    import torch
    from torch.jit import _shape_functions as shapes

    def kind(schema):
        types = [re.sub(r"\([a-z]!?\)", "", re.sub(r"SymInt|ScalarType|Layout|MemoryFormat", "int", str(a.type))) for a in schema.arguments]
        return schema.name, schema.overload_name, *types

    for_op = {kind(torch._C.parse_schema(s)): script for s, script in shapes.shape_compute_graph_mapping.items()}
    torch._C._jit_set_symbolic_shapes_test_mode(True)
    found = {}
    known = set()
    for expr, x, y in CASES:
        unit = torch.jit.CompilationUnit(f"def f(x{', y' if y else ''}):\n    return {expr}\n")
        graph = unit.f.graph
        for clean in (torch._C._jit_pass_inline, torch._C._jit_pass_peephole, torch._C._jit_pass_constant_propagation):
            clean(graph)
        for value, sizes in zip(graph.inputs(), [x, y] if y else [x], strict=True):
            value.setType(torch._C.TensorType.get().with_sizes(sizes))
        used = []
        for node in graph.nodes():
            if node.schema() == "(no schema)":
                continue
            op = kind(torch._C.parse_schema(node.schema()))
            if op in for_op:
                if op not in known:
                    torch._C._jit_register_shape_compute_graph_for_node(node, for_op[op].graph.copy())
                    known.add(op)
                used.append(node)
        torch._C._jit_pass_propagate_shapes_on_graph(graph)
        sizes = [list(o.type().symbolic_sizes() or ["not known"]) for n in used for o in n.outputs() if isinstance(o.type(), torch._C.TensorType)]
        names: dict[int, str] = {}
        found[f"{expr}  x={x}" + (f" y={y}" if y else "")] = [[names.setdefault(s, chr(97 + len(names))) if isinstance(s, int) and s < 0 else s for s in one] for one in sizes]
    out.write_text(json.dumps(found, indent=1) + "\n")
    print(len(found), "cases,", sum(v != [] for v in found.values()), "with a shape function")


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(Path(sys.argv[2]))
    else:
        a, b = (json.loads(Path(p).read_text()) for p in sys.argv[2:4])
        for case, sizes in a.items():
            if b[case] != sizes:
                print(case, "\n   before", sizes, "\n   after ", b[case])
        print(sum(b[c] != a[c] for c in a), "of", len(a), "differ")
