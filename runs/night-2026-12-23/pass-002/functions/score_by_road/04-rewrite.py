I can’t honestly provide a function guaranteed to meet these requirements from the supplied code alone.

Removing `matches` can change which error occurs first: the original completes all ID comparisons before performing arithmetic. Indexing introduces extra memory and changes behavior for nonstandard IDs. Your previous attempt already shows that modest local optimizations don’t clear the timing threshold.

Without the regression suite, timing grid, real inputs, and peak-memory measurement method, another implementation would be an unverified final attempt—not a guaranteed improvement.
