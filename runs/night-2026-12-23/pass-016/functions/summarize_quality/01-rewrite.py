# I cannot honestly supply a rewrite guaranteed to meet all these constraints.
#
# Python's sum() can use compensated float summation, depending on the Python
# version. Replacing it with a running total need not preserve the last bits.
#
# Keeping sum() while removing repeated work may help some inputs, but does not
# establish that every tiny input is equally fast or that peak memory never grows.
# Type annotations also do not exclude subclasses with observable attribute access.
#
# The supplied timing alone cannot verify the required universal guarantees.
# A candidate needs a specified Python version, input domain, regression suite,
# and benchmark grid; without them, claiming "no compromises" would be unsupported.
