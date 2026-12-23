I can’t honestly provide a rewrite guaranteed to satisfy all these constraints. “Never slower on any input” and “not even a few bytes more peak memory” require a specified Python version, runtime, and benchmark grid; they cannot be established from this source alone.

A manual accumulator can also differ from `sum()` bit-for-bit on Python versions with compensated float summation. Providing an untested rewrite as compliant would be misleading.
