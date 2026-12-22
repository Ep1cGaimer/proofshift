"""C++ and Java: the adapters against the real compilers and runtimes."""

from __future__ import annotations

import os
import random
import re
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest
from samples import FILES, HERE, SMALL, project, value

from nightlemma.conformance import compare, lean_check
from nightlemma.gate import write_statement
from nightlemma.ir import Unsupported
from nightlemma.lean import emit
from nightlemma.project import Runner

if not (shutil.which("clang++") and shutil.which("javac")) and not os.environ.get("CI"):
    pytest.skip("clang++ and a JDK are needed for C++ and Java", allow_module_level=True)

NAMES = {
    "java": re.findall(r"^    static [^=;(]+? (\w+)\(", (HERE / "java" / FILES["java"]).read_text(), re.MULTILINE),
    "cpp": re.findall(r"^inline [^=;(]+? (\w+)\(", (HERE / "cpp" / FILES["cpp"]).read_text(), re.MULTILINE),
}


def check(language: str, name: str, work: Path) -> tuple[list[str], set[str]]:
    """The real function, the shared form and Lean on the same random inputs."""
    with Runner(project(language), name, work) as runner:
        rng = random.Random(name)
        odd = language == "java" or "sorted" not in name
        cases = [runner.encode([value(rng, t, runner.structs, small=name in SMALL, odd=odd) for t in runner.types]) for _ in range(100)]
        problems, runs, texts = compare(runner, "old", runner.module, cases)
        if not problems:
            lean = work / "lean"
            lean.mkdir()
            write_statement(lean, emit(runner.module, runner.module))
            problems = lean_check(runner, runner.module, "Old", cases[:25], runs[:25], texts[:25], lean)
        return problems, {t[2:] for t in texts if t.startswith("E:")}


@pytest.fixture(scope="session")
def checked(tmp_path_factory: pytest.TempPathFactory) -> dict[tuple[str, str], Any]:
    jobs = [(language, name) for language, names in NAMES.items() for name in names]
    with ThreadPoolExecutor(4) as pool:
        return {job: pool.submit(check, *job, tmp_path_factory.mktemp(f"{job[0]}-{job[1]}")) for job in jobs}


@pytest.mark.parametrize(("language", "name"), [(language, name) for language, names in NAMES.items() for name in names])
def test_samples_mean_the_same_in_lean(checked: Any, language: str, name: str) -> None:
    problems, _ = checked[language, name].result()
    assert problems == []


def test_samples_reach_every_kind_of_failure(checked: Any) -> None:
    seen: dict[str, set[str]] = {"java": set(), "cpp": set()}
    for (language, _), job in checked.items():
        seen[language] |= job.result()[1]
    assert seen == {"java": {"index", "zeroDiv", "value", "key", "null"}, "cpp": {"index", "value", "ub"}}


def translate(language: str, body: str) -> Any:
    """The function f, on its own."""
    head = {
        "java": "import java.util.*;\npublic final class Samples {\n%s\n}\n",
        "cpp": "#pragma once\n#include <algorithm>\n#include <map>\n#include <numeric>\n#include <optional>\n#include <random>\n#include <stdexcept>\n#include <string>\n#include <unordered_map>\n#include <vector>\nnamespace samples {\n%s\n}\n",
    }[language]
    made = project(language)
    made.config = {"languages": {language: {"root": ".", "files": [FILES[language]]}}}
    made.sources = lambda target, text=None: [{"name": FILES[language], "text": head % body}]  # type: ignore[method-assign]
    return made.translate("f")


JAVA_REFUSED = {
    # Two names for one object
    "static int[] f(int[] xs) { xs[0] = 1; return xs; }": "parameter xs is changed in place",
    "static int f(int[] xs) { int[] ys = xs; ys[0] = 1; return xs[0]; }": "must start as a new object",
    "static int f() { int[] a = new int[2]; int[] b = a; a[0] = 1; return b[0]; }": "gets a second name here",
    "static int f(int n) { int[][] g = new int[2][2]; int[] r = g[0]; r[0] = n; return g[0][0]; }": "must start as a new object",
    "static List<List<Integer>> f(List<Integer> xs) { List<List<Integer>> out = new ArrayList<>(); List<Integer> now = new ArrayList<>(); for (int x : xs) { now.add(x); out.add(now); } return out; }": "store a copy",
    "static int f(List<List<Integer>> xs) { for (List<Integer> x : xs) { x.add(1); } return xs.size(); }": "loop variable x is changed in place",
    "static int[] g(int[] a) { return a; } static int f() { int[] a = new int[1]; int[] b = g(a); a[0] = 2; return b[0]; }": "gets a second name here",
    "static List<List<Integer>> f(List<Integer> p) { List<List<Integer>> g = new ArrayList<>(); g.add(p); g.get(0).add(1); return g; }": "must be a new object",
    # Order and identity
    "static int f(Integer a, Integer b) { return a == b ? 1 : 0; }": "== on objects",
    "static boolean f(String a) { return a == \"x\"; }": "== on objects",
    "static List<String> f(List<String> xs) { Map<String, Integer> m = new HashMap<>(); for (String x : xs) m.put(x, 1); List<String> out = new ArrayList<>(); for (String k : m.keySet()) out.add(k); return out; }": "LinkedHashMap",
    "static Map<String, Integer> f(String a) { Map<String, Integer> m = new HashMap<>(); m.put(a, 1); return m; }": "LinkedHashMap",
    "static boolean f(Map<Long, Integer> m, int k) { return m.containsKey(k); }": "must be a java.lang.Long",
    "static int f(int[] xs, int i, int d) { int[] ys = xs.clone(); ys[i / d] = 1 / d; return ys[0]; }": "both the position and the value can fail",
    # Null
    "static List<Integer> f(Map<Integer, Integer> m) { List<Integer> out = new ArrayList<>(); out.add(m.get(1)); return out; }": "may be null",
    "static List<Integer> f(Map<Integer, List<Integer>> m) { return m.get(1); }": "may be null",
    "static List<Integer> f() { List<Integer> out = new ArrayList<>(); out.add(null); return out; }": "null can't be stored",
    # Loops
    "static int f(int n) { int s = 0; for (int i = 0; i <= n; i++) s += i; return s; }": "i < limit + 1",
    "static int f(int n) { int s = 0; for (int i = 0; i < n; i += 2) s += i; return s; }": "a for loop must look like",
    "static int f(int n) { while (n > 1) n /= 2; return n; }": "while loop is not supported",
    "static int f(List<Integer> xs) { List<Integer> ys = new ArrayList<>(xs); for (int i = 0; i < ys.size(); i++) ys.add(1); return 1; }": "changed while the loop counts up to it",
    "static int f(int n) { return n < 1 ? 0 : f(n - 1); }": "calls itself",
    # Things outside the subset
    "static int last; static int f(int n) { return last + n; }": "is a field",
    "static int f(char c) { return c + 1; }": "type char",
    "static int f(String s) { return s.length(); }": "length",
    "static int f(List<Integer> xs) { return xs.stream().mapToInt(x -> x).sum(); }": "not supported",
    "record P(int x) { P { if (x < 0) throw new IllegalArgumentException(); } } static int f(P p) { return p.x(); }": "own constructor",
    "static int f(int a) { try { return 1 / a; } catch (ArithmeticException e) { return 0; } }": "try",
    "static int f(int a) { int b = a++; return b; }": "statements of their own",
    "static int f(int a) { return missing(a); }": "doesn't compile",
}

CPP_REFUSED = {
    # References and iterators
    "inline int f(std::vector<int> xs) { int& a = xs[0]; xs.push_back(1); a = 2; return xs[0]; }": "is used while the reference",
    "inline int f(std::vector<int> xs) { const int& a = xs[0]; xs.push_back(1); return a; }": "changes while a still refers to it",
    "inline int f(std::vector<int> xs, int i) { int& a = xs[i]; i = 0; a = 2; return xs[i]; }": "changes while the reference",
    "inline int f(int a, int b) { const int& c = std::min(a, b); a = 9; return c; }": "one of several values",
    "inline int f(std::vector<int>& xs) { return xs[0]; }": "only values and const references",
    "inline int f(std::vector<int> xs) { for (auto& x : xs) x += 1; return xs[0]; }": "loop variable x is changed",
    "inline int f(std::unordered_map<int, int> m) { return m.at(0); }": "a map in m is not supported",
    "inline int f(int k) { std::map<int, int> m; m[k] = 1; auto it = m.find(k); it->second = 2; return m.at(k); }": "behind an iterator",
    "inline int f(int k) { std::map<int, int> m; std::map<int, int> n; auto it = m.find(k); return it == n.end() ? 1 : 0; }": "end() of its own map",
    "inline int f(std::vector<int> xs) { std::vector<int> ys = std::move(xs); return xs[0] + ys[0]; }": "used after std::move",
    # Order
    "inline int f(const std::vector<int>& xs, int a) { return xs.at(a) + 1 / a; }": "doesn't fix the order",
    "inline int f(int k) { std::unordered_map<int, int> m; m[k] = 1; int s = 0; for (const auto& [a, b] : m) s += b; return s; }": "the order of a map",
    "inline int f(int k) { std::unordered_map<int, int> m; return m[k]; }": "would add it to the map",
    # Undefined or not fixed by the language
    "inline int f(int a) { int b; if (a > 0) b = 1; return b; }": "give b a starting value",
    "inline int f(int a) { static int n = 0; n += a; return n; }": "static variables",
    "inline int f(int n) { int s = 0; for (int i = 0; i <= n; ++i) s ^= i; return s; }": "i < limit + 1",
    "inline int f(const std::vector<int>& xs) { int s = 0; for (int i = 0; i < xs.size(); ++i) s ^= i; return s; }": "a counter of the same type",
    "inline unsigned long f() { return std::mt19937::max(); }": "calling max is not supported",
    # Things outside the subset
    "template <class T> inline int f(T a) { return a; }": "is not a function",
    "inline int f(float a) { return a > 1; }": "type float",
    "inline int f(const std::vector<int>& xs) { int s = 0; for (const short x : xs) s ^= x; return s; }": "type short",
    "inline double f(double a) { float b = a; return b; }": "type float",
    "inline int f(const std::vector<bool>& a) { return a[0]; }": "std::vector<bool>",
    "inline int f(const std::vector<int>& a) { return std::accumulate(a.begin(), a.end(), 0); }": "not supported",
    "inline int f(int a) noexcept { return a; }": "noexcept",
    "struct P { int x; P(int a) : x(a) {} }; inline int f(P p) { return p.x; }": "plain struct",
    "inline int f(int a) { auto g = [](int x) { return x; }; return g(a); }": "not supported",
    "inline int f(int a) { return missing(a); }": "doesn't compile",
    "using std::max; inline int f(int a) { return a; }": "using",
    "}\nint outside() { return 1; }\nnamespace samples { inline int f(int a) { return a; }": "one named namespace",
    "\n#define A 1\ninline int f(int a) { return A; }": "only #pragma once",
}


@pytest.mark.parametrize("body", JAVA_REFUSED)
def test_java_refuses(body: str) -> None:
    with pytest.raises(Unsupported, match=re.escape(JAVA_REFUSED[body])):
        translate("java", body)


@pytest.mark.parametrize("body", CPP_REFUSED)
def test_cpp_refuses(body: str) -> None:
    with pytest.raises(Unsupported, match=re.escape(CPP_REFUSED[body])):
        translate("cpp", body)
