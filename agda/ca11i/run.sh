#!/usr/bin/env bash
# Step CA11I: measures compiled Agda programs with each kind of memory in a field of its own (doc/reports/REPORT-CA11I.md).
# Run by hand. Nothing in the study's check or in CI runs it, and it judges no time and no amount of memory.
#
#     agda/ca11i/run.sh selftest                          the launcher and the reading of its reports, on programs that end badly;
#                                                         seconds
#     agda/ca11i/run.sh floor <raw.csv>                   what of a launcher's memory is counted with the program; 4 minutes
#     agda/ca11i/run.sh clients <samples> <raw.csv>       CA8's three clients, built, then run; 12 minutes with 7 samples
#     agda/ca11i/run.sh compare <samples> <raw.csv>       this and CA10J's harness on one executable; 6 minutes with 7 samples
#     agda/ca11i/run.sh sampling <raw.csv>                how much the most live data depends on how often it is looked at;
#                                                         4 minutes
#     agda/ca11i/run.sh one <program> [<request> [<RTS option>...]]
#                                                         the replacement command: one run of a program, all fields.
#                                                         The program must be linked with -rtsopts to have the runtime's fields
#     agda/ca11i/run.sh proposed                          the proposed changes to agda/scripts/measure.py and REPORT-CA8.md apply
#
# It enters the toolchain of toolchain.nix beside this file and works on copies, so it leaves nothing in the checkout.
# Run nothing else on the machine while `clients` or `compare` measures.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
if [ -z "${CLEAP_AGDA_CA11I:-}" ]; then
  command -v nix-shell >/dev/null || { echo "ca11i: needs Nix (https://nixos.org/download)" >&2; exit 2; }
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/run.sh" "$@")"
fi
exec python3 -B "$here/measure.py" "$@"
