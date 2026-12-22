"""The adapters refuse what they can't translate faithfully, and say what to change."""

import pytest

from nightlemma.adapters.python import Program
from nightlemma.ir import Unsupported

REFUSED = {
    "while with else": "def f(n: int) -> int:\n    while n > 0:\n        n -= 1\n    else:\n        n = 5\n    return n\n",
    "try": "def f(n: int) -> int:\n    try:\n        return n\n    except ValueError:\n        return 0\n",
    "two functions that call each other": "def f(n: int) -> int:\n    return g(n)\n\n\ndef g(n: int) -> int:\n    return f(n)\n",
    "a parameter changed before it is copied": "def f(xs: list[int]) -> list[int]:\n    xs.append(1)\n    xs = list(xs)\n    return xs\n",
    "a parameter given a second name and changed": "def f(xs: list[int]) -> list[int]:\n    ys = xs\n    ys.append(1)\n    return ys\n",
    "a missing type hint": "def f(n):\n    return n\n",
    "an unknown call": "def f(n: int) -> int:\n    return open('x')\n",
    "a parameter changed in place": "def f(xs: list[int]) -> list[int]:\n    xs.append(1)\n    return xs\n",
    "two names for one list": "def f(n: int) -> list[int]:\n    a: list[int] = []\n    b = a\n    a.append(n)\n    return b\n",
    "a list changed while it is read": "def f(xs: list[int]) -> list[int]:\n    a = list(xs)\n    for x in a:\n        a.append(x)\n    return a\n",
    "a path with no return": "def f(n: int) -> int:\n    if n > 0:\n        return n\n",
    "a default that is worked out": "def f(n: int = len('ab')) -> int:\n    return n\n",
    "one list under two new names": "def f(n: int) -> list[int]:\n    a = b = [n]\n    a.append(n)\n    return b\n",
    "+= on a list with two names": "def f(n: int) -> list[int]:\n    a = [n]\n    b = a\n    a += [n]\n    return b\n",
    "a parameter that loses its last item": "def f(xs: list[int]) -> int:\n    x = xs.pop()\n    return x\n",
    "a row that is shared": "def f(n: int) -> list[list[int]]:\n    a = [[0]] * n\n    a[0].append(n)\n    return a\n",
    "rows taken from a list that changes later": "def f(xs: list[list[int]]) -> list[list[int]]:\n    a = [[1]]\n    b = a + xs\n    a[0].append(2)\n    return b\n",
    "an exception nobody defined": "def f(n: int) -> int:\n    raise Whatever(n)\n",
    "equality of floats in lists": "def f(a: list[float], b: list[float]) -> bool:\n    return a == b\n",
    "a decorator": "import functools\n\n\n@functools.cache\ndef f(n: int) -> int:\n    return n\n",
    "a name that may not exist": "def f(n: int) -> int:\n    if n > 0:\n        m = 1\n    return m\n",
    "a float that starts as an int": "def f(xs: list[float]) -> float:\n    t = 0\n    for x in xs:\n        t += x\n    return t\n",
    "a syntax error": "def f(n: int) -> int:\n    return (\n",
}


@pytest.mark.parametrize("name", REFUSED)
def test_python_refuses(small, name):
    source = REFUSED[name]
    project = small("def f(n: int) -> int:\n    return n\n")
    with pytest.raises(Unsupported) as error:
        project.translate("f", source)
    assert len(str(error.value)) > 10


SCRIPT = {
    "a while loop": "let n = 0; while (n < 3) { n += 1; } return [0, 0, 0, n];",
    "loose equality": "return [encoded == '' ? 1 : 0, 0, 0, 0];",
    "an unknown call": "return [Date.now(), 0, 0, 0];",
    "two names for one array": "const a: number[] = []; const b = a; a.push(1); return [b[0], 0, 0, 0];",
}


@pytest.mark.parametrize("name", SCRIPT)
def test_typescript_refuses(project, name):
    file = next(s["text"] for s in project.sources("selectedBounds") if s["name"].endswith("features.ts"))
    start = file.index("export function selectedBounds")
    text = file[:start] + "export function selectedBounds(encoded: string): Bounds {\n" + SCRIPT[name] + "\n}\n"
    with pytest.raises(Unsupported):
        project.translate("selectedBounds", text)


def test_a_rewrite_must_fit_in_its_file(project):
    bad = {
        "import os\n\n\ndef latency_summary(durations: list[float]) -> tuple[float, float]:\n    return (0.0, 0.0)\n": "only contain functions",
        "def other(x: int) -> int:\n    return x\n": "exactly once",
        "def percentile(a: int) -> int:\n    return a\n\n\ndef latency_summary(durations: list[float]) -> tuple[float, float]:\n    return (0.0, 0.0)\n": "already exists",
        "def latency_summary(values: list[float]) -> tuple[float, float]:\n    return (0.0, 0.0)\n": "exactly as they were",
        "def latency_summary(": "syntax error",
    }
    for text, reason in bad.items():
        with pytest.raises(Unsupported, match=reason):
            project.splice("latency_summary", text)
    script = {
        "import x from 'y';\n": "only contain functions",
        "export function qualityColor() {}\nexport function selectedBounds(encoded: string): Bounds { return [0, 0, 0, 0]; }": "already exists",
        "export function selectedBounds(text: string): Bounds { return [0, 0, 0, 0]; }": "exactly as it was",
        "function helper(): number { return 1; }": "exactly once",
    }
    for text, reason in script.items():
        with pytest.raises(Unsupported, match=reason):
            project.splice("selectedBounds", text)


def test_original_text_can_be_put_back(project):
    for target in ("latency_summary", "selectedBounds"):
        file = next(s["text"] for s in project.sources(target) if s["name"] == project.targets[target]["file"])
        assert project.splice(target, project.original(target)).strip() == file.strip()


def test_a_helper_that_hands_back_its_own_list_is_not_a_copy(tmp_path):
    """Changing what `same` returns would change the caller's list."""
    source = "def same(xs: list[int]) -> list[int]:\n    return xs\n\n\ndef f(xs: list[int]) -> list[int]:\n    a = same(xs)\n    a.append(1)\n    return a\n"
    program = Program([source], [])
    with pytest.raises(Unsupported, match="second name"):
        program.translate("f")


def test_a_function_that_gives_nothing_back_is_no_target():
    program = Program(["def f(n: int) -> None:\n    if n > 3:\n        raise ValueError('no')\n"], [])
    with pytest.raises(Unsupported, match="gives nothing back"):
        program.translate("f")
