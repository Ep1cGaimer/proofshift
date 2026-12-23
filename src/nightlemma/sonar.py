"""Read the last quality gate and a bounded sample of open issues, never inventing a pass."""

from __future__ import annotations

import base64
import json
import os
import re
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any


def settings(root: Path) -> dict[str, str]:
    file = root / "sonar-project.properties"
    if not file.exists():
        return {}
    pairs = re.findall(r"(?m)^\s*([\w.]+)\s*=\s*(.+?)\s*$", file.read_text())
    return dict(pairs)


def check(root: Path, opener: Any = urllib.request.urlopen) -> dict[str, Any]:
    token = os.environ.get("SONAR_TOKEN", "")
    values = settings(root)
    key = values.get("sonar.projectKey", "")
    host = values.get("sonar.host.url", "https://sonarcloud.io").rstrip("/")
    result: dict[str, Any] = {"ran": False, "issues_total": None, "issues": [], "issues_message": "open issues were not read"}
    if not re.fullmatch(r"https://[\w.-]+", host) or not re.fullmatch(r"[\w.:-]+", key):
        return result | {"message": "no gate was read: sonar-project.properties has no usable project key or host"}

    def read(endpoint: str) -> Any:
        request = urllib.request.Request(f"{host}/api/{endpoint}")  # noqa: S310
        if token:
            request.add_header("Authorization", "Basic " + base64.b64encode(f"{token}:".encode()).decode())
        with opener(request, timeout=30) as response:
            return json.load(response)

    try:
        status = read(f"qualitygates/project_status?projectKey={key}")["projectStatus"]["status"]
        if not isinstance(status, str) or not status:
            raise ValueError("missing gate status")
        result.update(ran=True, status=status, message=f"quality gate {status} on the last analysis of {key}")
    except urllib.error.HTTPError as error:
        reason = "project is unknown or private" if error.code in {401, 403, 404} else "server refused the request"
        result["message"] = f"no gate was read: {reason} (HTTP {error.code})"
    except (urllib.error.URLError, KeyError, ValueError, TypeError) as error:
        result["message"] = f"no gate was read: the server gave no gate ({type(error).__name__})"
    if not result["ran"]:
        return result
    try:
        data = read(f"issues/search?componentKeys={key}&resolved=false&ps=100")
        total = data["total"]
        issues = [{"rule": issue.get("rule", ""), "severity": issue.get("severity", ""),
                   "file": issue.get("component", "").removeprefix(f"{key}:"),
                   "line": issue.get("line"), "message": issue.get("message", "")}
                  for issue in data["issues"][:10]]
        if not isinstance(total, int) or isinstance(total, bool) or total < 0:
            raise ValueError("invalid issue count")
        result.update(issues_total=total, issues=issues, issues_message=f"{total} open issues")
    except (urllib.error.URLError, KeyError, ValueError, TypeError, AttributeError) as error:
        result["issues_message"] = f"open issues were not read ({type(error).__name__})"
    return result
