# No rewrite can honestly guarantee all these requirements as stated.
#
# “Never slower on any input” is not a deterministic Python guarantee;
# timings depend on interpreter state, allocation, scheduling, and hardware.
# Likewise, exact peak-memory dominance needs a specified runtime and metric.
#
# Type annotations do not restrict runtime inputs. Hash-based indexing can
# change equality behavior and errors; streaming can change which error occurs
# first by interleaving matching with arithmetic.
#
# A defensible optimization requires a defined input domain, runtime, memory
# metric, and timing tolerance. Without those, claiming compliance is unjustified.
