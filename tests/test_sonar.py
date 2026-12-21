import io
import json
import urllib.error
from contextlib import closing

import pytest

from nightlemma import sonar


@pytest.fixture
def repo(tmp_path):
    (tmp_path / "sonar-project.properties").write_text("# keys\nsonar.organization=me\nsonar.projectKey=me_repo\n")
    return tmp_path


def test_without_a_token_nothing_is_claimed(repo, monkeypatch):
    monkeypatch.delenv("SONAR_TOKEN", raising=False)
    assert sonar.check(repo)["ran"] is False


def test_the_gate_is_reported_as_it_is(repo, monkeypatch):
    monkeypatch.setenv("SONAR_TOKEN", "not-a-real-token")
    seen = []

    def opener(request, timeout):
        seen.append(request.full_url)
        return closing(io.BytesIO(json.dumps({"projectStatus": {"status": "ERROR"}}).encode()))

    result = sonar.check(repo, opener)
    assert result["ran"]
    assert result["status"] == "ERROR"
    assert seen == ["https://sonarcloud.io/api/qualitygates/project_status?projectKey=me_repo"]
    assert "not-a-real-token" not in json.dumps(result)


def test_a_dead_server_is_not_a_pass(repo, monkeypatch, tmp_path):
    monkeypatch.setenv("SONAR_TOKEN", "not-a-real-token")

    def opener(request, timeout):
        raise urllib.error.URLError("down")

    assert sonar.check(repo, opener)["ran"] is False
    assert sonar.check(tmp_path / "nowhere", opener)["ran"] is False
