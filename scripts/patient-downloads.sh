#!/usr/bin/env bash
# Makes every later curl of this job try a failed download again: five times, at growing pauses, a minute in all.
# lean-action and elan's installer fetch from GitHub with one plain curl each, and a passing 503 or 403 there failed a whole run (the runs of 510, 557,
# 570, 587, 599, and that of main after 605). It changes what is tried again, never what is accepted: a download that
# still fails fails the job as before, and what is downloaded is checked where it was checked before.
#
#   scripts/patient-downloads.sh              writes ~/.curlrc (CI's own machine)
#   scripts/patient-downloads.sh --self-test
set -euo pipefail

settings() {
  # Without retry-all-errors curl doesn't repeat a 403. No retry-delay: curl then doubles its pause from one second.
  printf '%s\n' 'retry = 5' 'retry-all-errors' 'retry-max-time = 60'
}

self_test() {
  local d; d=$(mktemp -d); trap 'kill $server 2>/dev/null || true; rm -rf "'"$d"'"' EXIT
  python3 - "$d/port" <<'PY' &
import http.server, sys
seen = {}
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        n = seen[self.path] = seen.get(self.path, 0) + 1
        ok = self.path == "/passing" and n > 2
        self.send_response(200 if ok else 503 if n % 2 else 403); self.send_header("Content-Length", "3" if ok else "0"); self.end_headers()
        if ok: self.wfile.write(b"ok\n")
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
  # A lasting refusal still fails.
  settings | sed 's/^retry = 5/retry = 1/' > "$d/patient/.curlrc"
  if CURL_HOME="$d/patient" curl --noproxy '*' "$at/gone" -sSf 2> /dev/null; then echo "patient-downloads: a lasting failure passed" >&2; exit 1; fi
  echo "patient-downloads: self-test passed"
}

case "${1:-}" in
  --self-test) self_test ;;
  "") settings >> "$HOME/.curlrc" ;;
  *) echo "usage: patient-downloads.sh [--self-test]" >&2; exit 2 ;;
esac
