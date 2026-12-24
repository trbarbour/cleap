#!/usr/bin/env bash
# The evidence for the audit of step CAF3: agda/caf3/audit.sh <root>... , paths under agda/. gate.py calls it and judges what
# it prints. It works on a copy. 0: the evidence is whole. Anything else: there is none.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
if [ -z "${CLEAP_AGDA_CAF3:-}" ]; then
  command -v nix-shell >/dev/null || { echo "caf3: needs Nix (https://nixos.org/download)" >&2; exit 2; }
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/audit.sh" "$@")"
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
collect "$PILOT" "$COMPILERS/pin/reader" "$here/.." "$tmp/audit" "$@"
