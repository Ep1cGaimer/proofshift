# I cannot honestly supply a rewrite guaranteed to meet all these constraints.
# The timing inputs and regression tests are unavailable, so “never slower”
# and “not even a few bytes more peak memory” cannot be verified.
#
# Hoisting computations can also change which exception occurs first;
# precomputing report data can access values the original never touches.
# A spatial index adds memory, and reordered sums violate bitwise equivalence.
#
# A claimed compliant speedup without those measurements would be unsupported.
