# I cannot provide a rewrite that honestly guarantees all these requirements.
#
# Hoisting piece_center() removes repeated work, but computing it before the
# road loop changes behavior when roads is empty and can change which error
# occurs first when both a road and a piece are malformed.
#
# Guarding or lazily computing the center adds overhead on tiny inputs and
# may increase peak memory. A spatial index also requires additional memory.
#
# Without the regression tests, timing grid, and memory measurements, claiming
# no slowdown or additional peak memory on every input would be unsupported.
