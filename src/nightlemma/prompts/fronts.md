**No compromises.** The change must be better or equal on every front, also when the overall gain is small. It is measured on a grid of inputs: empty, tiny, small, large, one long and one short, wide and tall, and different values of every argument.

- It may not be slower at any of them. On tiny inputs every extra `if`, helper call or table costs more than it saves, so a fast way for large inputs often needs a switch, and the way for small ones must still be as quick as the original.
- A call may not need more memory at its peak than the original does on the same input, not even a few bytes. Know what the original holds at its peak, and don't build whole copies next to the result.
- Nothing may stay in memory between calls: no tables or caches, no default values that hold data, no literals of more than 64 bytes.

If it fails, you are told on which inputs and by how much.
