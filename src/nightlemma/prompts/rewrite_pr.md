Make this {language} function faster without changing what it does. The change will be offered to an open source project as a small pull request.

`{target}` in `{file}`:

```{fence}
{source}
```

The file it lives in:

{context}

Rules:

- Keep the parameters and type hints as they are. No imports, classes, decorators or caches that live between calls. Helper functions are fine, if they earn their place.
- Everything counts as behaviour: results, the kind of every error, and warnings that are written.{covered}
- It must pass the tests and be at least 10% faster on real inputs, and then the change is proven in Lean. The faster the better, but the maintainers have to read
  it: keep it short and clear, in the style of the file, with a comment only where the code can't speak for itself.
{profile}
{subset}
{feedback}
Answer with one code block that holds the new function and its helpers, and nothing after it.
