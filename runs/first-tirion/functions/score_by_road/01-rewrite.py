I can’t honestly provide a rewrite guaranteed to satisfy all these conditions.

Type annotations don’t restrict runtime inputs. Streaming aggregation changes exception ordering; dictionary indexing introduces hashing and different equality behavior; memoization can change repeated evaluations. Those changes violate “every input.”

Even with ordinary strings and floats, a strict zero-byte peak-memory increase and no timing regression on *any* input cannot be established from the supplied benchmark.

A useful optimization requires a narrower contract: exact built-in strings, ordinary immutable reports and floats, and explicit memory and timing tolerances. Otherwise, presenting an indexed or streaming rewrite as fully equivalent would be misleading.
