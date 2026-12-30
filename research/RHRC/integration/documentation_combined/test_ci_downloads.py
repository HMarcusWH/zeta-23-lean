"""Exercise bounded transport recovery offline. No external servers or Lean required."""
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Thread
import unittest

REPO = Path(__file__).resolve().parents[4]
ACTION = REPO / ".github/actions/opica4-runtime"
WORKFLOWS = REPO / ".github/workflows"


class Downloads(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.env = dict(os.environ, RUNNER_TEMP=temp.name, PATH=temp.name + ":" + os.environ["PATH"])

    def restore(self, scenario, attempts, expected):
        package = self.root / ".lake/packages/mathlib"
        package.mkdir(parents=True)
        subprocess.run(["git", "init", "-q"], cwd=package, check=True)
        subprocess.run(["git", "-c", "user.name=CI", "-c", "user.email=ci@example.org",
                        "commit", "-qm", "test pin", "--allow-empty"], cwd=package, check=True)
        pin = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package, text=True).strip()
        pkg = {"name": "mathlib", "type": "git", "rev": "1"*40 if scenario == "wrong-pin" else pin}
        (self.root / "lake-manifest.json").write_text(json.dumps({"packages": [pkg]}))
        (self.root / "sleep").write_text("#!/bin/sh\nexit 0\n")
        (self.root / "lake").write_text("""#!/bin/sh
test "$*" = "exe cache get" || exit 99
echo "$*" >> calls
case "$SCENARIO" in
  transient) if [ "$(wc -l < calls)" -eq 1 ]; then echo "fatal: early EOF"; exit 128; fi ;;
  persistent) echo "curl 92 HTTP/2 stream closed"; exit 8 ;;
  permanent) echo "error: unknown target"; exit 17 ;;
  lock-change) echo ' ' >> lake-manifest.json ;;
esac
""")
        for stub in ("sleep", "lake"):
            (self.root / stub).chmod(0o755)
        result = subprocess.run(["bash", ACTION / "restore_mathlib.sh"], cwd=self.root, timeout=15,
                                env=dict(self.env, SCENARIO=scenario), capture_output=True, text=True)
        self.assertEqual(result.returncode, expected, result)
        self.assertEqual(len((self.root / "calls").read_text().splitlines()), attempts)

    def test_transient_git_error(self):
        self.restore("transient", 2, 0)

    def test_retry_limit(self):
        self.restore("persistent", 3, 8)

    def test_permanent_error(self):
        self.restore("permanent", 1, 17)

    def test_wrong_checkout(self):
        self.restore("wrong-pin", 1, 1)

    def test_changed_manifest(self):
        self.restore("lock-change", 1, 1)

    def test_elan_configs(self):
        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                status = next(self.server.replies, 404)
                self.server.calls += 1
                self.send_response(status)
                self.end_headers()

        with HTTPServer(("127.0.0.1", 0), Handler) as server:
            Thread(target=server.serve_forever, daemon=True).start()
            try:
                for file in (ACTION / "action.yml", WORKFLOWS / "step4-pr333-orchestrate.yml"):
                    text = file.read_text()
                    self.assertIn("CURL_HOME: $" + "{{ steps.elan_curl.outputs.config }}", text)
                    self.assertEqual(text.count("id: elan_curl"), 1)
                    start = text.index('config=$(mktemp -d "$RUNNER_TEMP/elan-curl.')
                    end = '>> "$GITHUB_OUTPUT"'
                    script = text[start:text.index(end, start) + len(end)]
                    output = self.root / "outputs"
                    output.write_text("")
                    subprocess.run(["bash", "-ec", script], check=True,
                                   env=dict(self.env, GITHUB_OUTPUT=str(output)))
                    config = output.read_text().strip().removeprefix("config=")
                    self.assertEqual((Path(config) / ".curlrc").read_text().splitlines(),
                                     ["retry = 4", "retry-max-time = 90"])
                    for replies, expected in (([503, 200], 0), ([404], 22)):
                        server.calls, server.replies = 0, iter(replies)
                        result = subprocess.run(["curl", "-fsS", f"http://127.0.0.1:{server.server_port}/"],
                                                env=dict(self.env, no_proxy="127.0.0.1", CURL_HOME=config),
                                                timeout=10, capture_output=True)
                        self.assertEqual((server.calls, result.returncode), (len(replies), expected))
            finally:
                server.shutdown()

    def test_evidence_requires_a_snapshot(self):
        for number, jobs in ((2, 8), (3, 5)):
            text = (WORKFLOWS / f"rhrc_opica_round{number}.yml").read_text()
            self.assertEqual(text.count('echo "captured=true" >> "$GITHUB_OUTPUT"'), jobs)
            self.assertEqual(text.count("always() && steps.freeze.outputs.captured == 'true'"), jobs * 2)
        text = (WORKFLOWS / "rhrc_opica_composition.yml").read_text()
        self.assertIn("  lanes:\n    needs: source\n", text)
        self.assertIn("always() && steps.independent.outcome == 'failure'", text)
