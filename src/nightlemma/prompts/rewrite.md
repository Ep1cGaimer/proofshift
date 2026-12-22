Rewrite one {language} function so that it runs faster and gives exactly the same result on every input.

"Exactly the same" means: the same value down to the last bit of every float, the same order, and the
same kind of error on inputs where the original raises. Empty lists, missing values, duplicates, NaN and
negative zero are inputs too.

## The function

`{target}` in `{file}`:

```{fence}
{source}
```

## The files it lives in

{context}

## What you may write

- The function with its first line unchanged, plus new helper functions if you need them. Nothing else: no imports{aliases}.
- Plain loops, comprehensions, lists, tuples, dictionaries, arithmetic, and the outside functions the original already uses.
- No recursion, no try, no classes, no while loops, no caching between calls.
- Don't change the order of float additions or multiplications; that changes the last bits.
- Look for work that is repeated: values computed again in every pass, a scan of the whole list for each item, a list built only to be read once.
{notes}
## How it will be judged

It must pass the regression tests, and be at least 10% faster in a side-by-side timing with real inputs.
{profile}
{feedback}
Answer with one code block that holds the new function and its helpers, and nothing after it.
