
Java's `int` is `Int32` and `long` is `Int64`. Their `+`, `-` and `*` wrap around, so they are rings, and `grind` proves
equations between them. List sizes and positions are whole numbers (`Int`), reached with `Machine.toInt`. The statement may
assume that lists have at most 2147483647 items, because Java can't hold more.
