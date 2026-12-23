# I cannot supply a rewrite that honestly guarantees all these requirements.
# Hoisting piece_center saves repeated work, but needs additional live state
# and must preserve evaluation order when roads or pieces are malformed.
# A fast-path switch also adds overhead on some tiny inputs.
#
# Without the actual timing grid, memory measurements, and regression tests,
# claiming “never slower, never more memory, identical errors” would be
# unsupported. The supplied baseline timing cannot establish those guarantees.
