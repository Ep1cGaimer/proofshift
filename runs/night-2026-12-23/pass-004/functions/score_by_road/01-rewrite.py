# I cannot honestly supply a rewrite with these guarantees.
#
# Runtime annotations do not restrict inputs: equality and arithmetic may
# execute user-defined code. Indexing, caching, or moving operations can
# therefore change results or which exception occurs first.
#
# Even for ordinary strings and floats, no measurements or regression tests
# were supplied to establish zero slowdowns and zero additional peak bytes
# across the required input grid. Timing itself also varies between runs.
#
# A candidate optimization is possible; claiming it meets every stated
# requirement without that evidence would be misleading.
