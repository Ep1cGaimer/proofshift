I can’t honestly guarantee those constraints. Exact timings and peak memory depend on the Python version, runtime, and test inputs; none are available here. Even removing repeated attribute reads can add local storage or alter behavior for subclasses.

A candidate rewrite could be tested, but presenting it as never slower and never using extra memory would be an unsupported claim.
