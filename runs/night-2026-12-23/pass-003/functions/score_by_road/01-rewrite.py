# No rewrite can honestly guarantee all these requirements.
#
# Timing is not monotonic: even removing work cannot guarantee that no
# individual input runs slower. Exact peak memory also depends on the
# Python implementation and allocator.
#
# Type annotations do not restrict runtime inputs. Dictionary indexing
# introduces hashing and changes equality behavior for values such as NaN;
# streaming aggregation changes which error occurs first on malformed data.
#
# A useful optimization needs a defined runtime input domain and measured
# performance/memory acceptance criteria—not universal zero-regression claims.
