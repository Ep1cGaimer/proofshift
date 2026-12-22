"""Make a working copy of the installed torch package: its Python files are copied, everything else is linked. torch_tree.py OUT..."""

import os
import shutil
import sys
from pathlib import Path

from setup import HOME

SOURCE = next((HOME / "venv" / "lib").glob("python3*")) / "site-packages" / "torch"

for name in sys.argv[1:]:
    out = Path(name) / "torch"
    for folder, folders, files in os.walk(SOURCE):
        here = out / Path(folder).relative_to(SOURCE)
        here.mkdir(parents=True, exist_ok=True)
        for skip in [d for d in folders if d in ("lib", "include", "share", "bin", "__pycache__") and Path(folder) == SOURCE or d == "__pycache__"]:
            folders.remove(skip)
            if skip != "__pycache__":
                (here / skip).symlink_to(Path(folder) / skip)
        for file in files:
            if file.endswith((".py", ".pyi")):
                shutil.copyfile(Path(folder) / file, here / file)
            else:
                (here / file).symlink_to(Path(folder) / file)
