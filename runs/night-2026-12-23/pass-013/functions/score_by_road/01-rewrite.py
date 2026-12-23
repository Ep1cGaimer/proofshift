# I cannot honestly supply a function guaranteed to meet all these constraints.
#
# Preserving arithmetic order is feasible, but guaranteeing no timing regression
# and no additional peak-memory bytes on every input requires the actual runtime,
# benchmark grid, and memory-measurement rules. None are supplied.
#
# An index can eliminate repeated scans but costs memory; streaming can remove
# the matches list but can change which exception occurs first. Neither is an
# unconditional replacement under the stated requirements.
