# I can't honestly provide a rewrite guaranteed to meet all these constraints.
#
# One timing does not establish “never slower” across the input grid.
# Indexing adds memory; streaming changes error behavior because the original
# completes all matching comparisons before performing any arithmetic.
# Type annotations also don't enforce string IDs or ordinary float values.
#
# A defensible optimization requires the regression tests, benchmark grid,
# peak-memory measurement method, and precise permitted runtime input types.
