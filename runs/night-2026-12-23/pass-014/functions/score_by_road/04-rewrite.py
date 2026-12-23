I can’t honestly supply a rewrite guaranteed to meet all these constraints without the regression and timing harness.

Removing `matches` saves memory but can change which error occurs first: the original completes every comparison before performing arithmetic. Indexing adds memory, and even a small fast-path check can slow empty inputs. Your previous result also shows that plausible micro-optimizations aren’t sufficient evidence.

A candidate presented as guaranteed would therefore be misleading.
