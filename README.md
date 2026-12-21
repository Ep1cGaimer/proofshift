# Proofshift

An overnight crew that speeds up slow functions and opens a pull request only when it can prove the new version gives the same result as the old one.

**No proof, no pull request.** Tests can miss a rare input. A proof covers every input the claim describes, so a rewrite that can't be proven is dropped, even if all its tests pass.

Built for the [WeMakeDevs Night Shift hackathon](https://www.wemakedevs.org/hackathons/nightshift).

## Status

Early setup. The project skeleton and CI are in place, and the architecture is being settled. Nothing here speeds up or proves anything yet.

## Set up

You need Python 3.11 or later for the package that holds the solver. That is separate from the languages Proofshift will work on, which are still being decided.

```sh
python -m venv .venv
source .venv/bin/activate   # Windows: .venv\Scripts\activate
python -m pip install -e ".[dev]"
python -m pytest --cov
```

The agents in `crew/` will need Node.js 22.18 or later.

## SonarQube Cloud

CI runs the tests on every push, then the SonarQube Cloud scan, and fails if the quality gate fails. The scan is skipped until the repository has a `SONAR_TOKEN` secret.

1. Import the repository in SonarQube Cloud.
2. Check that the two keys in `sonar-project.properties` match the project.
3. Turn off Automatic Analysis for the project, because the scan runs in CI.
4. Add the token as a repository secret named `SONAR_TOKEN`.

## AI tools used

- **Tirion** (Sonar): the main tool the project is built with.
- **Claude** (Anthropic): design discussion, feasibility checks, and this skeleton (project config, CI, README and the setup tests).

## License

[MIT](LICENSE)
