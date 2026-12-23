"""Debt crew integration: real worktrees, fake external services and executables."""
import json
import os
import re
import shlex
import signal
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True).strip()


@pytest.fixture
def rig(tmp_path):
    repo = tmp_path / 'repo'
    repo.mkdir()
    git(repo, 'init', '-b', 'main')
    git(repo, 'config', 'user.email', 'test@example.invalid')
    git(repo, 'config', 'user.name', 'Test')
    (repo / 'sample.py').write_text('value = 1\n')
    (repo / 'test_sample.py').write_text('def test_value():\n    import sample\n    assert sample.value == 1\n')
    (repo / 'sonar-project.properties').write_text('sonar.projectKey=example\n')
    git(repo, 'add', '.')
    git(repo, 'commit', '-m', 'initial')
    state = {'calls': 0, 'gates': [], 'requests': [], 'mode': 'good'}

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            state['requests'].append(self.path)
            if 'project_pull_requests/list' in self.path:
                sha = git(repo, 'rev-parse', 'refs/heads/' + git(repo, 'for-each-ref', '--format=%(refname:short)', 'refs/heads/debt/').splitlines()[0])
                state.setdefault('first_sha', sha)
                if sha != state['first_sha'] and state.get('stale_after_second', 0):
                    state['stale_after_second'] -= 1
                    sha = state['first_sha']
                if state.get('stale', 0):
                    state['stale'] -= 1
                    sha = 'old-analysis'
                data = {'pullRequests': [{'key': '7', 'commit': {'sha': sha}}]}
            elif 'project_status' in self.path:
                status = state['gates'].pop(0) if state['gates'] else 'OK'
                if status == 'ERROR':
                    state['stale_after_second'] = 2
                data = {'projectStatus': {'status': status}}
            else:
                issues = state.get('issues', [{'key': 'issue-123', 'rule': 'python:S1',
                        'severity': 'MAJOR', 'component': 'example:sample.py', 'message': 'Improve this'}])
                data = {'total': len(issues), 'issues': issues}
            self.send_response(200)
            self.end_headers()
            self.wfile.write(json.dumps(data).encode())

        def log_message(self, *args):
            pass

    server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    tirion = tmp_path / 'tirion'
    tirion.write_text(f'''#!{sys.executable}
import json, os, pathlib, sys, time
assert '--access' in sys.argv and sys.argv[sys.argv.index('--access') + 1] == 'workspace'
assert sys.argv[sys.argv.index('--mode') + 1] == 'build'
assert sys.argv[sys.argv.index('--max-model-requests') + 1] == '40'
assert sys.argv[sys.argv.index('--prompt') + 1] == '-'
assert sys.argv[sys.argv.index('--format') + 1] == 'result-json'
folder = pathlib.Path(sys.argv[sys.argv.index('--cd') + 1])
root = pathlib.Path({str(tmp_path)!r})
prompt = sys.stdin.read()
(root / 'prompt').write_text(prompt)
counter = root / 'count'
n = int(counter.read_text()) + 1 if counter.exists() else 1
counter.write_text(str(n))
mode = (root / 'mode').read_text()
if mode == 'kill' and n == 1:
    (root / 'fixer_pid').write_text(str(os.getpid()))
    (folder / 'leftover').write_text('dirty')
    time.sleep(60)
assert not (folder / 'leftover').exists()
text = 'value = 1  # cleaned\\n'
if mode == 'retry' and n == 1:
    (folder / 'other.py').write_text('bad = True\\n')
if mode == 'suppression':
    text = 'value = 1  # NOSONAR\\n'
if mode == 'large':
    text += '# extra\\n' * 81
if mode == 'empty':
    text = 'value = 1\\n'
(folder / 'sample.py').write_text(text + ('# second\\n' if n > 1 and mode != 'empty' else ''))
print(json.dumps({{'outcome': {{'status': 'completed'}}}}))
''')
    tirion.chmod(0o755)
    gh = tmp_path / 'gh'
    gh.write_text(f'''#!{sys.executable}
import json, pathlib, sys
root = pathlib.Path({str(tmp_path)!r})
with (root / 'gh_calls').open('a') as out:
    out.write(' '.join(sys.argv[1:]) + '\\n')
pr = {{'number': 7, 'url': 'https://example.invalid/pull/7'}}
if 'list' in sys.argv:
    print(json.dumps([pr] if (root / 'created').exists() else []))
else:
    (root / 'created').touch()
    print(pr['url'])
''')
    gh.chmod(0o755)
    remote = tmp_path / 'remote.git'
    git(tmp_path, 'init', '--bare', str(remote))
    git(repo, 'remote', 'add', 'origin', str(remote))
    # Avoid hard-link creation on filesystems that do not support it.
    git(repo, 'config', 'core.createObject', 'rename')
    git(remote, 'config', 'core.createObject', 'rename')
    (tmp_path / 'mode').write_text('good')
    run = tmp_path / 'run'
    # Python-only injection: neither an environment variable nor a CLI/properties bypass.
    launcher = tmp_path / 'launcher.py'
    launcher.write_text(
        'from nightlemma import debt, sonar\n'
        f'sonar._test_host = "http://127.0.0.1:{server.server_port}"\n'
        'debt.GATE_WAIT_SECONDS = 0.3\n'
        'debt.GATE_POLL_SECONDS = 0.01\n'
        'debt.main()\n'
    )
    python = tmp_path / 'python'
    python.write_text(f'#!/bin/sh\nif [ "$2" = pytest ]; then exec {sys.executable} "$@"; fi\nexec {sys.executable} {launcher} "${{@:3}}"\n'.replace('#!/bin/sh', '#!/bin/bash'))
    python.chmod(0o755)
    command = ['node', str(ROOT / 'crew/debt.mjs'), str(run), '--python', str(python),
               '--tirion', str(tirion), '--gh', str(gh)]
    env = dict(os.environ, PYTHONPATH=str(ROOT / 'src'))

    def start(push=False):
        return subprocess.Popen(command + (['--push'] if push else []), cwd=repo, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                start_new_session=True)

    def finish(push=False):
        process = start(push)
        out, err = process.communicate(timeout=40)
        assert process.returncode == 0, out + err
        return (run / 'REPORT.md').read_text()

    yield tmp_path, state, start, finish
    server.shutdown()
    server.server_close()


def test_stale_analysis_is_not_a_pass(rig):
    root, state, _, finish = rig
    state['stale'] = 1000
    text = finish(True)
    assert 'ready to merge' not in text
    assert 'gate not read' in text
    assert not any('project_status' in p for p in state['requests'])


def test_waits_for_commit_analysis(rig):
    _, state, _, finish = rig
    state['stale'] = 2
    assert 'ready to merge' in finish(True)
    assert sum('project_pull_requests/list' in p for p in state['requests']) >= 3


def test_dependencies_cover_setup_npm_installs():
    from nightlemma.debt import DEPENDENCIES

    setup = (ROOT / 'scripts/setup.sh').read_text()
    installs = re.findall(
        r'for folder in ([^;]+); do\s*\(cd "\$folder" && npm ci\b[^\n]*\)\s*done',
        setup,
    )
    assert installs
    assert len(installs) == len(re.findall(r'\bnpm ci\b', setup))
    required = {f'{folder}/node_modules' for folders in installs for folder in shlex.split(folders)}
    assert required <= set(DEPENDENCIES), required - set(DEPENDENCIES)


def test_dependencies_source_and_pytest_feedback(rig):
    root, _, _, finish = rig
    repo = root / 'repo'
    for name in ['.tools', 'crew/node_modules', 'lean/.lake']:
        (repo / name).mkdir(parents=True)
    (repo / '.gitignore').write_text('.tools/\ncrew/node_modules/\nlean/.lake/\n')
    (repo / 'src').mkdir()
    (repo / 'src/local_value.py').write_text('VALUE = 42\n')
    (repo / 'test_dependencies.py').write_text(
        'import os\nfrom pathlib import Path\n'
        'def test_dependencies():\n'
        '    import local_value\n'
        '    assert local_value.VALUE == 42\n'
        '    assert Path(local_value.__file__).parent == Path.cwd() / "src"\n'
        '    for name in [".tools", "crew/node_modules", "lean/.lake"]:\n'
        '        assert Path(name).is_symlink()\n'
        '    assert "second" in Path("sample.py").read_text(), "DISTINCT_PYTEST_FAILURE"\n'
    )
    git(repo, 'add', '.')
    git(repo, 'commit', '-m', 'dependency checks')
    assert 'passed locally' in finish()
    assert (root / 'count').read_text() == '2'
    assert 'DISTINCT_PYTEST_FAILURE' in (root / 'prompt').read_text()
    branch = git(repo, 'for-each-ref', '--format=%(refname:short)', 'refs/heads/debt/')
    assert git(repo, 'diff', '--name-only', 'main', branch) == 'sample.py'


@pytest.mark.parametrize('mode,reason', [('empty', 'empty diff'), ('large', '80 changed lines')])
def test_empty_and_large_fixes_are_refused(rig, mode, reason):
    root, _, _, finish = rig
    (root / 'mode').write_text(mode)
    assert reason in finish()
    assert (root / 'count').read_text() == '3'


def test_triage_skips_and_ranks(rig):
    root, state, _, finish = rig
    files = ['runs/a.py', 'testbed/a.py', 'bench/a.py', 'tests/a.py', 'settings.json',
             'sample.py', 'sample.py', 'one.py', 'two.py', 'three.py']
    state['issues'] = [{'key': str(n), 'rule': 'r', 'severity': 'MINOR',
                        'component': 'example:' + file, 'message': 'data'} for n, file in enumerate(files)]
    state['issues'][6]['severity'] = 'BLOCKER'
    for file in ['one.py', 'two.py', 'three.py']:
        (root / 'repo' / file).write_text('value = 1\n')
    git(root / 'repo', 'add', '.')
    git(root / 'repo', 'commit', '-m', 'more files')
    finish()
    choices = json.loads((root / 'run/issues.json').read_text())
    assert [i['key'] for i in choices['selected']] == ['6', '7', '8']
    reasons = [i['reason'] for i in choices['skipped']]
    assert reasons.count('excluded directory') == 4
    assert 'one issue per file' in reasons
    assert 'issue limit' in reasons
    assert 'test or configuration/non-source file' in reasons


def test_good_fix_and_resume(rig):
    root, state, start, finish = rig
    assert 'passed locally, gate not asked' in finish()
    assert (root / 'count').read_text() == '1'
    finish()
    assert (root / 'count').read_text() == '1'
    assert not any('project_status' in p for p in state['requests'])
    assert git(root / 'repo', 'branch', '--show-current') == 'main'


def test_refused_then_corrected(rig):
    root, _, _, finish = rig
    (root / 'mode').write_text('retry')
    assert 'passed locally' in finish()
    assert (root / 'count').read_text() == '2'
    assert 'other' in (root / 'prompt').read_text()


def test_suppression_refused(rig):
    root, _, _, finish = rig
    (root / 'mode').write_text('suppression')
    text = finish()
    assert 'needs a person' in text
    assert 'suppression' in text
    assert (root / 'count').read_text() == '3'


def test_gate_failure_then_success(rig):
    root, state, _, finish = rig
    state['gates'] = ['ERROR', 'OK']
    assert 'ready to merge' in finish(True)
    assert (root / 'count').read_text() == '2'
    assert (root / 'gh_calls').read_text().count('pr create') == 1
    assert sum('project_pull_requests/list' in p for p in state['requests']) >= 6
    assert all('pullRequest=7' in p for p in state['requests'] if 'project_status' in p)
    finish(True)
    assert (root / 'gh_calls').read_text().count('pr create') == 1


def test_unreachable(rig):
    root, _, _, finish = rig
    launcher = root / 'launcher.py'
    launcher.write_text(launcher.read_text().replace('http://127.0.0.1:', 'http://127.0.0.2:'))
    text = finish()
    assert 'SonarQube' in text and 'not read' in text
    assert not (root / 'count').exists()


def test_killed_fixer_restarts_clean(rig):
    root, _, start, finish = rig
    (root / 'mode').write_text('kill')
    process = start()
    try:
        deadline = time.monotonic() + 20
        while not (root / 'count').exists():
            assert process.poll() is None
            assert time.monotonic() < deadline
            time.sleep(0.05)
        os.kill(process.pid, signal.SIGKILL)
        process.wait(timeout=5)
        assert 'passed locally' in finish()
        process.communicate(timeout=5)
        assert (root / 'count').read_text() == '2'
        old_pid = int((root / 'fixer_pid').read_text())
        status = subprocess.run(['ps', '-o', 'stat=', '-p', str(old_pid)], capture_output=True, text=True)
        assert not status.stdout.strip() or status.stdout.strip().startswith('Z')
    finally:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate(timeout=5)
