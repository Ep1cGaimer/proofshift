
## What a version may use when it has to be proven

The checker turns Python into Lean, and it reads a part of the language. It names the first thing it can't read. To save tries, keep to this:

- Numbers, text, bool, None, lists, tuples, dictionaries; `if`, `for`, `while`, `break`, `continue`, `return`, comprehensions, slices, unpacking.
- `len range enumerate zip reversed sorted sum min max abs any all divmod map list tuple`, `append extend insert pop reverse sort`, `x in list`, `//`, `%`, `**`,
  shifts, `&`. `pow(a, b, p)` with three arguments is an unknown function to Lean, so keep such calls as the original has them. The same goes for every
  outside function, such as `K.invert`, `K.gcd` and `math.gcd`: a proof can only use that equal inputs give equal outputs.
- Calls to functions of the codebase that are plain themselves, and new helper functions.
- Not: `try`, `isinstance`, `iter`/`next`, generators with `yield`, `lambda`, classes, sets, `int.from_bytes`, `to_bytes`, `list.count`, `list.index`, passing a function such as
  `K.gcd` as a value, assigning to a slot and a name in one statement (`q[i] = c = x`), and helpers that change a list they were given.
- Give an empty list or dictionary a type when the checker asks for one: `out: list[int] = []`.
- Never return the caller's own list where the original returns a copy.
