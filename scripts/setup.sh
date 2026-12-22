#!/bin/sh
# Sets the project up on Linux or macOS: Lean (into .tools/), the Python package, the Node packages.
# Needs Python 3.11+, Node.js 22.18+ and curl. Run it again at any time; finished parts are skipped.
set -eu
cd "$(dirname "$0")/.."
version=4.37.1

case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) name=linux sum=989267d989e6fa830df3106dc5fccddc97abf63e3ad9e19e697f47df62e5094c ;;
  Linux-aarch64) name=linux_aarch64 sum=8cb24d17a0aeab2d3d81b2113e31775e5130a5b0da61afd6f1f1675371ca2f21 ;;
  Darwin-arm64) name=darwin_aarch64 sum=9a8b6e4ada5a92736a48dbb841fe7ce8a87a716adaa1b55cf84734e6c73f409d ;;
  Darwin-x86_64) name=darwin sum=eca187bcedcdd372d6c675cda394c6005b36194c7bcc3e4ecd5799b308e7f156 ;;
  *) echo "Install Lean $version yourself for this system: https://github.com/leanprover/lean4/releases" >&2; exit 1 ;;
esac

lean=".tools/lean-$version-$name"
if [ ! -x "$lean/bin/lean" ]; then
  mkdir -p .tools
  echo "Downloading Lean $version (about 1 GB, from its official GitHub release)"
  curl -fL --retry 3 -o .tools/lean.zip "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-$name.zip"
  python3 - "$sum" <<'PY'
import hashlib, sys
with open(".tools/lean.zip", "rb") as f:
    got = hashlib.file_digest(f, "sha256").hexdigest()
sys.exit(0 if got == sys.argv[1] else "The Lean download does not match its checksum.")
PY
  unzip -q .tools/lean.zip -d .tools
  rm .tools/lean.zip
fi
(cd lean && PATH="$PWD/../$lean/bin:$PATH" lake build)

for folder in src/nightlemma/adapters testbed/pathfinder/mobile crew; do
  (cd "$folder" && npm ci --ignore-scripts --no-audit --no-fund)
done

[ -d .venv ] || python3 -m venv .venv
.venv/bin/python -m pip install --quiet -e ".[dev]"
command -v clang++ >/dev/null || echo "clang++ was not found. You only need it to work on C++."
command -v javac >/dev/null || echo "No JDK was found. You only need one (17 or later) to work on Java."
echo "Ready. Try: .venv/bin/python -m pytest"
