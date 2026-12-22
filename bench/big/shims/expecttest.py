"""A small stand-in for the `expecttest` package, so that PyTorch's tests can be imported without installing it.
Written for this test bed. It only compares; it never rewrites a test file."""

from __future__ import annotations

import textwrap
import unittest


class TestCase(unittest.TestCase):
    longMessage = True

    def assert_expected_inline(self, actual: str, expect: str, skip: int = 0) -> None:
        wanted = textwrap.dedent(expect[1:] if expect.startswith("\n") else expect)
        self.assertMultiLineEqual(actual.rstrip(), wanted.rstrip())

    def assertExpectedInline(self, actual: str, expect: str, skip: int = 0) -> None:  # noqa: N802
        self.assert_expected_inline(actual, expect, skip)

    def assertExpectedRaisesInline(self, error, call, expect, *args, expect_suffix=None, **kwargs) -> None:  # noqa: N802, ANN001
        with self.assertRaises(error) as caught:
            call(*args, **kwargs)
        self.assert_expected_inline(str(caught.exception), expect)


def assert_expected_inline(actual: str, expect: str, skip: int = 0) -> None:
    TestCase().assert_expected_inline(actual, expect)
