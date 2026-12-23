I can’t honestly supply a rewrite meeting all these guarantees.

“No slower on any input” cannot be guaranteed by Python source alone: timing depends on the interpreter, hardware, and measurement noise. Likewise, exact peak-memory comparisons require a specified runtime and measurement method.

The Python version also matters for correctness: built-in sum() uses improved float summation starting in Python 3.12, so replacing it with an ordinary accumulation loop can change the last bits.

Please specify the Python version, benchmark inputs, timing tolerance, and memory-measurement method. Without those, claiming a qualifying optimization would be unsupported.
