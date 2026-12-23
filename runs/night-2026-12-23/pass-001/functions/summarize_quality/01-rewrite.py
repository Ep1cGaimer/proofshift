# I cannot honestly provide a rewrite meeting all these guarantees.
# “Never slower on any input” requires a specified runtime, benchmark
# grid, and measurement tolerance; timings alone cannot prove it.
# The strict peak-memory limit also requires a defined measurement method.
#
# A conventional fused loop is not an exact substitute: replacing sum()
# with += can change float results on Python 3.12 and later.
#
# Without those specifications and regression tests, claiming that a
# faster rewrite satisfies every requirement would be unsupported.
