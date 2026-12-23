I can’t certify a rewrite against these requirements from the supplied code alone.

The timing inputs, regression tests, Python version, dependency versions, and
peak-memory measurement method are missing. A 3.42268 ms baseline does not
establish that a replacement is never slower or uses no additional peak memory
on every input.

Caching the current segment and its weight is a plausible optimization, but
claiming it satisfies your zero-regression timing and byte-level memory limits
without measuring it would be misleading.
