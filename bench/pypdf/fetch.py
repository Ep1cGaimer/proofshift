"""The files that pypdf's tests download, for set B of CHECK_PLAN.md.

    fetch.py PYPDF_TESTS_FOLDER OUT_FOLDER LIST.json

The certificate is checked. A GovDocs1 file comes out of the zips of Digital Corpora when GitHub's copy can't be had.
"""

import ast
import concurrent.futures as cf
import io
import json
import re
import sys
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

T, B, LIST = map(Path, sys.argv[1:4])
want = {}
name = None
for line in (T / "example_files.yaml").read_text().splitlines():
    m = re.match(r"\s*-?\s*(local_filename|url):\s*(.+?)\s*$", line)
    if m and m[1] == "local_filename":
        name = m[2].strip("\"'")
    elif m:
        want[name] = m[2].strip("\"'")
for p in T.rglob("*.py"):
    tree = ast.parse(p.read_text())
    for f in ast.walk(tree):
        if isinstance(f, ast.FunctionDef):
            vals = {}
            for n in ast.walk(f):
                if isinstance(n, ast.Assign) and isinstance(n.value, ast.Constant) and isinstance(n.targets[0], ast.Name):
                    vals.setdefault(n.targets[0].id, n.value.value)
            for n in ast.walk(f):
                if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "get_data_from_url":
                    k = {a.arg: (a.value.value if isinstance(a.value, ast.Constant) else vals.get(getattr(a.value, "id", None))) for a in n.keywords}
                    if k.get("name"):
                        want.setdefault(k["name"], k.get("url"))
            # parametrised (url, name) pairs
            for n in ast.walk(f):
                if isinstance(n, ast.Tuple):
                    c = [e.value for e in n.elts if isinstance(e, ast.Constant) and isinstance(e.value, str)]
                    u = [x for x in c if x.startswith("http")]
                    o = [x for x in c if re.fullmatch(r"[^/\s]+\.\w{2,4}", x) and not x.startswith("http")]
                    if len(u) == 1 and len(o) == 1:
                        want.setdefault(o[0], u[0])


def get(url, rng=None):
    r = urllib.request.Request(urllib.parse.quote(url, safe=":/%?=&,()~+"), headers={"User-Agent": "pdf-check", **({"Range": f"bytes={rng}"} if rng else {})})
    with urllib.request.urlopen(r, timeout=60) as a:
        return a.read()


class Remote(io.RawIOBase):
    def __init__(s, url):
        s.u = url
        s.p = 0
        with urllib.request.urlopen(urllib.request.Request(url, method="HEAD"), timeout=60) as a:
            s.n = int(a.headers["Content-Length"])

    def seekable(s):
        return True

    def readable(s):
        return True

    def tell(s):
        return s.p

    def seek(s, o, w=0):
        s.p = {0: o, 1: s.p + o, 2: s.n + o}[w]
        return s.p

    def readinto(s, b):
        if s.p >= s.n:
            return 0
        d = get(s.u, f"{s.p}-{min(s.n, s.p + len(b)) - 1}")
        b[: len(d)] = d
        s.p += len(d)
        return len(d)


def one(item):
    n, u = item
    out = B / n.replace("/", "_")
    if out.exists():
        return n, "had"
    why = "no address"
    if u and not re.match(r"https?://(www\.)?github\.com/(user-attachments|py-pdf/pypdf/files)", u):
        try:
            out.write_bytes(get(u))
            return n, "fetched"
        except Exception as e:
            why = repr(e)[:80]
    elif u:
        why = "GitHub attachment, not reachable here"
    m = re.fullmatch(r"tika-(\d{6})\.pdf", n)
    if m:
        try:
            z = zipfile.ZipFile(io.BufferedReader(Remote(f"https://digitalcorpora.s3.amazonaws.com/corpora/files/govdocs1/zipfiles/{m[1][:3]}.zip"), 1 << 16))
            e = [i for i in z.namelist() if i.endswith(f"{m[1]}.pdf")]
            if e:
                out.write_bytes(z.read(e[0]))
                return n, "GovDocs1"
            why += "; not in GovDocs1"
        except Exception as e:
            why += f"; GovDocs1 {e!r}"[:80]
    return n, "MISSING: " + why


with cf.ThreadPoolExecutor(8) as pool:
    got = dict(pool.map(one, sorted(want.items())))
json.dump({n: [want[n], r] for n, r in got.items()}, LIST.open("w"), indent=1)
from collections import Counter

print(len(got), Counter(r if not r.startswith("MISSING") else re.sub(r"\d+", "N", r)[:110] for r in got.values()).most_common(14))
