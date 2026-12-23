# I cannot honestly supply a rewrite guaranteed to meet all these constraints.
# No benchmark inputs, regression tests, or runtime are available to verify
# “never slower” and “not even a few bytes” of additional peak memory.
#
# Hoisting or caching repeated calculations can also change which error occurs
# first; reassociating arithmetic can change float bits. Preserving those
# semantics alone would not establish your timing and memory requirements.
#
# Please supply the evaluation harness and runtime so a candidate can be
# measured rather than presented with unsupported guarantees.
