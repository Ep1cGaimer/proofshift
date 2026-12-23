I can’t honestly guarantee all these requirements simultaneously.

Removing the longitude spreads changes behavior: sufficiently large inputs
can throw RangeError in the original but succeed with a loop.

Retaining them preserves that behavior, but any remaining optimization
needs the actual runtime and benchmark inputs to verify speed and peak
memory. Neither was supplied. A universal “never slower, not even a few
bytes more” claim would be unsupported.
