# No rewrite can honestly guarantee all these requirements.
#
# In particular, "never slower on any input" cannot be guaranteed:
# timing varies, and an optimization can cost more on tiny inputs.
# The supplied baseline timing also cannot establish performance
# across the required grid.
#
# A candidate can be tested for exact results, exception types,
# peak memory, and measured speed—but claiming those checks passed
# without the regression suite and representative inputs would
# be misleading.
