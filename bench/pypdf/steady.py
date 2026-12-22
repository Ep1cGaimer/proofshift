"""Peak memory of a call at the shapes of the gate, once Python's own stock of freed numbers has settled.

    PYTHONPATH=TREE python steady.py GATE.json > OUT.json

Python 3.14 keeps freed integers for later use. So the first calls show 32 or 40 bytes more or less, whatever the code does. Here every shape is called 8 times and the least peak counts.
"""

import json
import re
import sys
import tracemalloc

from pypdf.generic._image_xobject import bits2byte

out = {}
for point in json.load(open(sys.argv[1]))["points"]:
    n, w, h, bits, colors, scale = re.search(r"data: (\d+) bytes, size=\[(-?\d+), (-?\d+)\], bits=(\d+), colors=(\d+), scale=(\w+)", point["what"]).groups()
    data, peaks = bytes(int(n)), []
    for _ in range(8):
        tracemalloc.start()
        got = bits2byte(data, (int(w), int(h)), int(bits), int(colors), scale == "true")
        peaks.append(tracemalloc.get_traced_memory()[1])
        tracemalloc.stop()
        del got
    out[point["what"]] = min(peaks)
print(json.dumps(out))
