"""A pytest plugin: pypdf's tests without the plugins and the downloads that this machine doesn't have.

`timeout` is a mark of pytest-timeout. Here it does nothing. Tests that need a download are left out.
"""


def pytest_configure(config):
    config.addinivalue_line("markers", "timeout: does nothing here")


def pytest_collection_modifyitems(config, items):
    away = [i for i in items if i.get_closest_marker("enable_socket")]
    config.hook.pytest_deselected(items=away)
    items[:] = [i for i in items if not i.get_closest_marker("enable_socket")]
