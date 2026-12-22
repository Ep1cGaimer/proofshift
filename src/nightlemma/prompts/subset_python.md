## What the checker can read

It turns Python into Lean, and it reads a part of the language. It names the first thing it can't read. To save tries, keep to this:

- Numbers, text, bool, None, lists, tuples, dictionaries; `if`, `for`, `while`, `break`, `continue`, `return`, `raise`, comprehensions, slices, unpacking, and `:=` at the start of a test.
- `len range enumerate zip reversed sorted sum min max abs any all divmod map list tuple`, `append extend insert pop reverse sort`, `x in list`, `//`, `%`, `**`, shifts, `& | ^ ~`.
- `bytes` and `bytearray`: literals, `bytes(n)`, `bytes(numbers)`, reading and storing items, slices such as `d[a:b]` and `d[a:b:2]` on both sides of `=`, `+`, `*`, `+=`, `extend`, `append`,
  `b"".join(parts)`, `d.translate(table)`, loops and comprehensions over them.
- Calls to other plain functions of the package, and new helper functions.
- Not: `try`, `isinstance`, `iter`/`next`, `yield`, `lambda`, classes, sets, `memoryview`, `int.from_bytes`, `to_bytes`, `struct`, `itertools`, negative slice steps other than `[::-1]`,
  passing a function as a value, and helpers that change a list they were given.
- Give an empty list or dictionary a type when the checker asks for one: `out: list[int] = []`.
