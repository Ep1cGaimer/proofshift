I can’t honestly guarantee all these requirements. Universal no-slowdown and
byte-for-byte peak-memory limits require a specified Python runtime, measurement
method, and access to the input grid.

Also, annotations don’t enforce string IDs: dictionary indexing can change
equality behavior or raise TypeError where the original accepts unhashable IDs.
Pre-aggregation can raise on reports the original never scores.

Please provide the benchmark/regression harness and clarify whether inputs are
restricted to exact built-in strings, floats, lists, and Report instances.
