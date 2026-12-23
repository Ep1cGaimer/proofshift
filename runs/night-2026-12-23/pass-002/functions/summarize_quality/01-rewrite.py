# I cannot honestly provide a rewrite meeting all these guarantees.
#
# No real inputs, regression tests, Python version, or timing harness are
# available here. The single baseline timing cannot establish that a change
# is never slower or never increases peak memory on the required input grid.
#
# Keeping sum() also matters: replacing it with a manual float accumulator
# can change results on Python versions that use compensated float summation.
#
# A candidate optimization is possible; claiming it satisfies your strict
# performance and memory requirements without measurement would be misleading.
