# I cannot honestly supply a rewrite meeting all these guarantees.
# The original already sorts only once. Selection or reverse sorting can
# change NaN behavior and which signed zero is returned.
# Removing min preserves behavior for lists of floats, but your timing
# check already rejected that optimization.
# Without the actual benchmark inputs and measurements, another rewrite
# would be an unverified guess—not a guaranteed improvement.
