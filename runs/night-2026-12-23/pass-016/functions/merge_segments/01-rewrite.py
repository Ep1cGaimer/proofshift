I can’t honestly supply a rewrite guaranteed to satisfy all these constraints.

Bit-for-bit equivalence can be tested and reasoned about, but universal
“never slower” and “not even a few bytes more peak memory” guarantees require
a specified Python runtime, dependencies, inputs, and measurement protocol.
Timing alone also varies between identical executions.

The supplied 4.22299 ms baseline does not establish those guarantees.
Providing an unmeasured rewrite as compliant would be misleading.
