# I cannot honestly guarantee the requested rewrite.
#
# “Never slower on any input” requires a specified runtime and benchmark:
# even an extra branch can lose on tiny inputs.
#
# Indexing reports adds memory and can change errors: annotations do not
# enforce string IDs, and equality does not require hashability.
#
# Removing matches changes evaluation order: the original completes all
# ID comparisons before performing any arithmetic for that road.
#
# A useful optimization needs an agreed input contract and measured time
# and peak-memory limits. Without those, claiming every requirement is
# satisfied would be misleading.
