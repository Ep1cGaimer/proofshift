# No rewrite can honestly guarantee all these requirements.
#
# Hoisting piece_center changes behavior for mutable or side-effecting inputs;
# computing it before scanning roads also changes errors when roads is empty.
# Retaining its result adds live state, conflicting with the strict memory limit.
#
# More fundamentally, Python timings cannot guarantee “never slower” on every
# input: interpreter state, allocation, and scheduling affect individual calls.
#
# A useful optimization needs an explicit input domain and measurable timing
# and memory tolerances. No candidate has been verified against your tests.
