# I cannot honestly provide a rewrite guaranteed to meet all these constraints.
# No timing inputs, regression tests, Python version, or peak-memory measurement
# method were supplied. The 8.3213 ms baseline alone cannot verify any speedup.
#
# Hoisting or caching adds storage; fast-path switches add tiny-input overhead.
# Floating-point reassociation would violate exactness.
#
# Returning the original would preserve behavior, but would not provide a speedup.
# A candidate needs testing against the actual timing and memory harness.
