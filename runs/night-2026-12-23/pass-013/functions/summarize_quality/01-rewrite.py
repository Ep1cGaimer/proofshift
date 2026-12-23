# I cannot honestly provide a rewrite guaranteed to meet all these constraints.
#
# Keeping sum() matters: on newer Python versions, replacing it with += can
# change floating-point results. Fusing passes can change exception order.
# Materializing extra values can exceed the strict peak-memory limit.
#
# A universal no-slowdown guarantee also cannot be established from one timing.
# I need the target Python version, regression tests, benchmark inputs, and
# memory-measurement method to verify a candidate rather than claim compliance.
