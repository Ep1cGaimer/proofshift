"""The SonarQube step: reads the quality gate of the project's last analysis.

With no token it says so and stops. It never reports a pass it didn't see.
"""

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
    if not token:
        return {"ran": False, "message": "not connected, no SONAR_TOKEN was set, so no gate was read"}
    values = settings(root)
    key = values.get("sonar.projectKey", "")
    host = values.get("sonar.host.url", "https://sonarcloud.io").rstrip("/")
    if not re.fullmatch(r"https://[\w.-]+", host) or not re.fullmatch(r"[\w.:-]+", key):
        return {"ran": False, "message": "sonar-project.properties has no usable project key or host"}
    request = urllib.request.Request(f"{host}/api/qualitygates/project_status?projectKey={key}")  # noqa: S310
    request.add_header("Authorization", "Basic " + base64.b64encode(f"{token}:".encode()).decode())
    try:
        with opener(request, timeout=30) as answer:
            status = json.load(answer)["projectStatus"]["status"]
    except (urllib.error.URLError, KeyError, ValueError) as error:
        return {"ran": False, "message": f"the server gave no gate ({type(error).__name__})"}
    return {"ran": True, "status": status, "message": f"quality gate {status} on the last analysis of {key}"}
