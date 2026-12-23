# I cannot substantiate a rewrite meeting all these guarantees.
# The real inputs, regression tests, Python version, and timing harness
# are unavailable. Python's sum() also has version-dependent float
# behavior, so replacing it with an accumulation loop is not generally
# bit-for-bit equivalent.
#
# A plausible optimization is not evidence of zero regressions in
# timing, peak memory, results, and exceptions on every required input.
