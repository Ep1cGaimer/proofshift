I can’t honestly provide a rewrite guaranteed to meet all these conditions.

Caching piece_center can improve normal workloads, but changes behavior for
stateful dict/list subclasses and adds retained state. Computing it eagerly
also changes errors when roads is empty.

More fundamentally, no rewrite can guarantee zero timing regressions on
every input, or byte-for-byte peak-memory nonincrease, without a specified
Python runtime and measurements. The single baseline timing cannot establish
either guarantee.

A practical optimization needs an explicit input contract and permission to
validate performance and memory on a defined benchmark grid.
