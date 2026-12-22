
C++'s `int` is `Int32`, `long` is `Int64`, `unsigned` is `UInt32` and `size_t` is `UInt64`. Unsigned numbers wrap around, and
`grind` proves equations between them. Signed arithmetic goes through `cAdd`, `cSub` and `cMul`, which give `.error .ub` when
the exact result doesn't fit. The statement assumes that the old code has no undefined behaviour on the input. Use that:
when the old code works, every sum it made on the way did fit, and so must each one of the new code. List sizes and positions
are whole numbers (`Int`), reached with `Machine.toInt`.
