# Sourced first by each file of scripts/checks.d/ (step I10.3, doc/TASK-I10.md K4). Each runs in a process of its own,
# from the repository's root, so no file sees another's variables.
set -euo pipefail

fail() { echo "test-checks: $*" >&2; exit 1; }
