I can’t honestly provide a function guaranteed to meet all these constraints. The timing inputs, dependency version, and regression tests aren’t available, and a single baseline timing cannot establish “never slower” or “no extra peak-memory bytes” across every input.

Removing allocations or hoisting repeated work introduces trade-offs; presenting an unmeasured rewrite as satisfying your requirements would be misleading.
