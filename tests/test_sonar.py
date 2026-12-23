import io
import json
import shutil
import urllib.error
from contextlib import closing
from urllib.parse import parse_qs, urlparse

import pytest

from nightlemma import result, sonar
from nightlemma.project import Project


@pytest.fixture
def repo(tmp_path):
    (tmp_path / "sonar-project.properties").write_text("# keys\nsonar.organization=me\nsonar.projectKey=me_repo\n")
    return tmp_path


def answer(value):
    return closing(io.BytesIO(json.dumps(value).encode()))


@pytest.mark.parametrize("token", ["", "not-a-real-token"])
@pytest.mark.parametrize("status", ["OK", "ERROR"])
def test_the_gate_is_reported_as_it_is(repo, monkeypatch, token, status):
    monkeypatch.setenv("SONAR_TOKEN", token)
    seen = []

    def opener(request, timeout):
        seen.append(request)
        if "project_status" in request.full_url:
            return answer({"projectStatus": {"status": status}})
        return answer({"total": 12, "issues": [
            {"rule": "python:S1", "severity": "MAJOR", "component": "me_repo:src/code.py", "line": n, "message": "fix it"}
            for n in range(12)
        ]})

    value = sonar.check(repo, opener)
    assert value["ran"]
    assert value["status"] == status
    assert value["issues_total"] == 12
    assert len(value["issues"]) == 10
    assert value["issues"][0] == {"rule": "python:S1", "severity": "MAJOR", "file": "src/code.py", "line": 0, "message": "fix it"}
    assert seen[0].full_url == "https://sonarcloud.io/api/qualitygates/project_status?projectKey=me_repo"
    assert parse_qs(urlparse(seen[1].full_url).query) == {"componentKeys": ["me_repo"], "resolved": ["false"], "ps": ["100"]}
    assert all(bool(r.get_header("Authorization")) == bool(token) for r in seen)
    assert "not-a-real-token" not in json.dumps(value)


@pytest.mark.parametrize("code", [401, 403, 404])
def test_without_a_token_nothing_unseen_is_claimed(repo, monkeypatch, code):
    monkeypatch.delenv("SONAR_TOKEN", raising=False)
    seen = []

    def opener(request, timeout):
        seen.append(request)
        raise urllib.error.HTTPError(request.full_url, code, "denied", None, None)

    value = sonar.check(repo, opener)
    assert seen
    assert all(r.get_header("Authorization") is None for r in seen)
    assert value["ran"] is False
    assert "status" not in value
    assert "no gate was read" in value["message"]
    assert str(code) in value["message"]
    assert "private" in value["message"] or "unknown" in value["message"]


@pytest.mark.parametrize("failure", [404, {}, {"projectStatus": {"status": None}}])
def test_unread_gate_does_not_query_or_claim_zero_issues(repo, failure):
    seen = []

    def opener(request, timeout):
        seen.append(request.full_url)
        if "issues/search" in request.full_url:
            return answer({"total": 0, "issues": []})
        if failure == 404:
            raise urllib.error.HTTPError(request.full_url, 404, "unknown", None, None)
        return answer(failure)

    value = sonar.check(repo, opener)
    assert len(seen) == 1
    assert value["issues_total"] is None
    assert value["issues"] == []
    assert value["issues_message"] == "open issues were not read"


@pytest.mark.parametrize("payload", [{}, {"projectStatus": {}}, {"projectStatus": {"status": None}}])
def test_missing_gate_is_not_a_pass(repo, monkeypatch, payload):
    monkeypatch.delenv("SONAR_TOKEN", raising=False)
    value = sonar.check(repo, lambda request, timeout: answer(payload))
    assert not value["ran"]
    assert value.get("status") != "OK"


def test_a_dead_server_is_not_a_pass(repo, monkeypatch, tmp_path):
    monkeypatch.setenv("SONAR_TOKEN", "not-a-real-token")

    def opener(request, timeout):
        raise urllib.error.URLError("down")

    assert sonar.check(repo, opener)["ran"] is False
    assert sonar.check(tmp_path / "nowhere", opener)["ran"] is False


def test_issue_failure_does_not_erase_gate(repo, monkeypatch):
    monkeypatch.delenv("SONAR_TOKEN", raising=False)

    def opener(request, timeout):
        if "project_status" in request.full_url:
            return answer({"projectStatus": {"status": "OK"}})
        raise urllib.error.URLError("down")

    value = sonar.check(repo, opener)
    assert value["status"] == "OK"
    assert value["issues_total"] is None
    assert "not read" in value["issues_message"]


@pytest.mark.parametrize("status", [None, "ERROR", "OK"])
@pytest.mark.parametrize("copied", [False, True])
def test_report_gate_and_changed_function_issues(project, tmp_path, monkeypatch, status, copied):
    if copied:
        destination = tmp_path / "pass-001" / ".work" / "final"
        shutil.copytree(project.root, destination)
        project = Project(destination)
    target = "latency_summary"
    language = project.language(target)
    file = f"{language['root']}/{project.targets[target]['file']}"
    source = (project.root / file).read_text()
    original = project.original(target)
    line = source[:source.index(original)].count("\n") + 1
    monkeypatch.setattr(result, "jobs", lambda project, run: [])
    (tmp_path / "final.json").write_text(json.dumps({"kept": [target], "all_pass": True}))
    value = {"ran": status is not None, "message": "gate read" if status else "no gate was read", "issues_total": 30,
             "issues": [{"rule": "py|rule", "severity": "MAJOR\nlevel", "file": f"testbed/pathfinder/{file}", "line": line, "message": "bad|text\r\nnext"},
                        {"rule": "other", "severity": "MINOR", "file": file, "line": 99999, "message": "elsewhere"},
                        {"file": f"testbed/pathfinder/not-{file}", "line": line, "message": "partial path"},
                        {"file": file, "line": line, "message": "exact path"}]}
    if status:
        value["status"] = status
    (tmp_path / "sonar.json").write_text(json.dumps(value))
    text = result.report(project, tmp_path)
    assert ("must not be merged yet" in "\n".join(text.splitlines()[:5])) == (status != "OK")
    assert text.index("## Checks on the final code") < text.index("## SonarQube")
    assert "30 open issues" in text
    assert f"bad\\|text<br>next | {target} |" in text
    assert "elsewhere | not in a changed function |" in text
    assert "partial path | not in a changed function |" in text
    assert f"exact path | {target} |" in text
    ambiguous = Project(project.root)
    # A second configured file is also a whole-part suffix, even if it is unchanged.
    ambiguous.config["languages"]["suffix"] = {"root": ".", "files": [project.targets[target]["file"]]}
    (tmp_path / "sonar.json").write_text(json.dumps(value))
    assert "bad\\|text<br>next | not in a changed function |" in result.report(ambiguous, tmp_path)
    assert "py\\|rule" in text and "bad\\|text<br>next" in text
    assert "MAJOR<br>level" in text
    assert "elsewhere" in text
    if status == "OK":
        assert "last analysis of the main branch" in text
        assert "not for the patch" in text


def test_sonar_json_keeps_issues(repo, monkeypatch):
    expected = {"ran": True, "status": "OK", "issues_total": 1, "issues": [{"rule": "r"}]}
    monkeypatch.setattr(result, "sonar_check", lambda root: expected)
    result.sonar(repo, repo)
    assert json.loads((repo / "sonar.json").read_text()) == expected
