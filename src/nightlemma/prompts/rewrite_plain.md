Make this {language} function faster without changing what it does.

`{target}` in `{file}`:

```{fence}
{source}
```

The files it lives in:

{context}

Keep the first line of the function as it is. You can add helper functions, but no imports{aliases}, classes or caches that live between calls.
It has to pass the regression tests and be at least 10% faster on real inputs.
{profile}
{feedback}
Answer with one code block that holds the new function and its helpers, and nothing after it.
