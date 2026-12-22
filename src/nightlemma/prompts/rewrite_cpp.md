
For C++ also keep to this:

- Where the original has undefined behaviour the new function may do anything. Where it has none, the new one must have
  none either. Signed overflow is the usual trap: `sum - out + in` can be safe where `sum + in - out` overflows on the way.
  A NaN handed to `std::sort` is undefined too, so don't sort on a path where the original didn't.
- Loops look like `for (T i = a; i < b; ++i)`, `for (T i = a; i > b; --i)` or `for (const auto& x : xs)`, with the counter
  and its limit of one type. Write `i < n + 1`, not `i <= n`.
- Types: int, long, unsigned, their fixed-width names, double, bool, std::string, std::vector, std::optional, std::pair,
  std::tuple, plain structs. A std::map or std::unordered_map can be used inside the function but not looped over.
- Read maps with `find`, `contains` or `at`. `m[key]` is for writing, `m[key] += x` and `m[key].push_back(x)`.
- No pointers, lambdas, templates, iterator arithmetic, `auto&` to a part of something you change by its own name meanwhile,
  and no `std::accumulate`; write the loop. Give every variable a starting value.
