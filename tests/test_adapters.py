"""The adapters refuse what they can't translate faithfully, and say what to change."""

import pytest

from nightlemma.ir import Unsupported

REFUSED = {
    "a while loop": "def f(n: int) -> int:\n    while n > 0:\n        n -= 1\n    return n\n",
    "try": "def f(n: int) -> int:\n    try:\n        return n\n    except ValueError:\n        return 0\n",
    "recursion": "def f(n: int) -> int:\n    return f(n - 1)\n",
    "a missing type hint": "def f(n):\n    return n\n",
    "an unknown call": "def f(n: int) -> int:\n    return open('x')\n",
    "a parameter changed in place": "def f(xs: list[int]) -> list[int]:\n    xs.append(1)\n    return xs\n",
    "two names for one list": "def f(n: int) -> list[int]:\n    a: list[int] = []\n    b = a\n    a.append(n)\n    return b\n",
    "a list changed while it is read": "def f(xs: list[int]) -> list[int]:\n    a = list(xs)\n    for x in a:\n        a.append(x)\n    return a\n",
    "a path with no return": "def f(n: int) -> int:\n    if n > 0:\n        return n\n",
    "a default argument": "def f(n: int = 3) -> int:\n    return n\n",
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
