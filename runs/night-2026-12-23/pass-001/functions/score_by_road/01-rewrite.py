# I cannot guarantee all these requirements.
#
# Identical float results require preserving each road's accumulation order.
# Indexing can remove repeated scans, but adds memory and tiny-input overhead.
# Streaming avoids match lists, but is not guaranteed faster on every input.
#
# The timing inputs, regression tests, and peak-memory measurement method are
# needed to validate a candidate. One baseline timing cannot establish that
# a rewrite is never slower or uses even a few bytes more memory.
