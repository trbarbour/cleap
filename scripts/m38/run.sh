#!/usr/bin/env bash
# Step M38 (doc/TASK-LEAN-AFTER-625.md): the trial behind doc/reports/REPORT-M38.md, section 5. Outside the build and CI.
# Step M48 has adopted this change with more reasons, so the patch applies only to a tree from before that, such as commit b2cd9800.
#   scripts/m38/run.sh DIR    copies this tree with its build to DIR, which must not exist, and changes step M19's evidence there. A minute, after `lake build`.
# It shows what `#logic_neg_confirm` says with derivations as evidence, and runs the tests of step M19. This tree isn't changed.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ ! -e "$1" ] || { echo "$1 exists" >&2; exit 1; }
cp -a "$here/../.." "$1"
cd "$1"; copy=$(pwd)
rm -rf .git
patch -p1 < scripts/m38/confirm.patch
lake -q build Cleap.Bridge.M19Confirm Cleap.Bridge.M23Tests Cleap.Bridge.M38Client Cleap.Tests.M19Tests
{ lake -q lean scripts/m38/Trial.lean 2>&1 || true; } | sed "s#$copy/##" > trial.out
diff scripts/m38/trial.txt trial.out && cat trial.out
