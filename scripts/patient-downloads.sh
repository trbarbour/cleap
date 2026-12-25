#!/usr/bin/env bash
# Makes every later curl of this job try a failed download again: seven times, at growing pauses, about two minutes in all.
# lean-action and elan's installer fetch from GitHub with one plain curl each, and a passing 503 there failed whole runs
# (of PRs 510, 557 and 587, and main's own after 570 and 605). It changes what is tried again, never what is
# accepted: a download that still fails fails the job as before.
#
#   scripts/patient-downloads.sh              writes ~/.curlrc (CI's own machine)
#   scripts/patient-downloads.sh --self-test
set -euo pipefail

settings() {
  # Not retry-all-errors: that would also repeat a download that broke off halfway, and lean-action pipes the installer straight
  # into sh, which would then read the first part twice. So a 403 (seen once) still fails; a 503 comes before any of the body.
  # No retry-delay: curl then doubles its pause from one second. Seven, because one machine was refused for all of the
  # 31 seconds that five take, while its neighbours were served.
  # fail: every call today has -f. One without it would write the refusal's own page into the pipe, before the file.
  printf '%s\n' 'fail' 'retry = 7' 'retry-max-time = 180'
}

self_test() {
  local d; d=$(mktemp -d); trap 'kill $server 2>/dev/null || true; rm -rf "'"$d"'"' EXIT
  python3 - "$d/port" <<'PY' &
import http.server, sys
seen = {}
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        n = seen[self.path] = seen.get(self.path, 0) + 1
        ok = self.path.startswith("/passing") and n > 2
        if self.path == "/broken":      # half of the body, and the end
            self.send_response(200); self.send_header("Content-Length", "6"); self.end_headers(); self.wfile.write(b"one"); return
        self.send_response(200 if ok else 503); self.send_header("Content-Length", "3" if ok else "8"); self.end_headers()
        self.wfile.write(b"ok\n" if ok else b"refused\n")
    def log_message(self, *a): pass
s = http.server.HTTPServer(("127.0.0.1", 0), H)
open(sys.argv[1], "w").write(str(s.server_port)); s.serve_forever()
PY
  server=$!
  for _ in $(seq 50); do [ -s "$d/port" ] && break; sleep 0.1; done
  local at; at="http://127.0.0.1:$(cat "$d/port")"
  mkdir "$d/plain" "$d/patient"; settings > "$d/patient/.curlrc"
  # As lean-action calls it. A plain curl gives up at the first refusal; the patient one gets the file, once and whole.
  if CURL_HOME="$d/plain" curl --noproxy '*' "$at/plain" -sSf 2> /dev/null; then echo "patient-downloads: the test's server refuses nothing" >&2; exit 1; fi
  [ "$(CURL_HOME="$d/patient" curl --noproxy '*' "$at/passing" -sSf 2> /dev/null)" = ok ] || { echo "patient-downloads: a passing failure wasn't survived" >&2; exit 1; }
  # So also for a caller that forgets -f: no refusal's page comes before the file.
  [ "$(CURL_HOME="$d/patient" curl --noproxy '*' "$at/passing?again" -sS 2> /dev/null)" = ok ] || { echo "patient-downloads: a refusal's page got into the file" >&2; exit 1; }
  # A download that breaks off fails, and isn't begun again: whoever reads the pipe gets no part twice.
  local got; if got=$(CURL_HOME="$d/patient" curl --noproxy '*' "$at/broken" -sSf 2> /dev/null); then echo "patient-downloads: half a file passed" >&2; exit 1; fi
  [ "$got" = one ] || { echo "patient-downloads: a part was sent twice" >&2; exit 1; }
  # A lasting refusal still fails.
  settings | sed 's/^retry = 7/retry = 1/' > "$d/patient/.curlrc"
  if CURL_HOME="$d/patient" curl --noproxy '*' "$at/gone" -sSf 2> /dev/null; then echo "patient-downloads: a lasting failure passed" >&2; exit 1; fi
  echo "patient-downloads: self-test passed"
}

case "${1:-}" in
  --self-test) self_test ;;
  "") settings >> "$HOME/.curlrc" ;;
  *) echo "usage: patient-downloads.sh [--self-test]" >&2; exit 2 ;;
esac
