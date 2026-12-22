
For Java also keep to this:

- `int` and `long` wrap around, and the new method must give the same wrapped numbers. An exception must be of the same kind.
- Loops look like `for (int i = a; i < b; i++)`, `for (int i = a; i > b; i--)` or `for (T x : xs)`. Write `i < n + 1`, not `i <= n`.
- Types: int, long, double, boolean, String, their boxes, arrays, List, Map, records. Collections can be ArrayList, HashMap
  and LinkedHashMap. Only a LinkedHashMap can be looped over or returned.
- Map calls: get, put, getOrDefault, containsKey, `merge(k, v, Integer::sum)`, and
  `computeIfAbsent(k, x -> new ArrayList<>()).add(v)`. Test the result of `get` for null before you use it.
- Don't change a parameter, and don't change a list or an array after a second name or another collection holds it.
- No streams, other lambdas, `==` between objects, `char`, `Set`, or StringBuilder. Use a `Map<K, Boolean>` for a set.
