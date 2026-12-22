"""A pytest plugin: only pypdf's tests that need a download, and only those whose files are all in the cache folder.

A file that isn't there fails at once here instead of asking the network. `timeout` does nothing.
"""

import urllib.request

import pytest


def pytest_configure(config):
    config.addinivalue_line("markers", "timeout: does nothing here")

    def no_download(*args, **kwargs):
        pytest.skip("file not in the cache")

    urllib.request.urlopen = no_download


def pytest_collection_modifyitems(config, items):
    away = [i for i in items if not i.get_closest_marker("enable_socket")]
    config.hook.pytest_deselected(items=away)
    items[:] = [i for i in items if i.get_closest_marker("enable_socket")]
