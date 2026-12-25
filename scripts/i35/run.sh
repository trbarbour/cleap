#!/usr/bin/env bash
# Step I35: the whole offline suite, without network or credentials: the tests and the made-up traffic. About a minute.
# With `--round`, also the recorded round; that needs a full clone, and `lake` on the PATH for the merged trees (six minutes).
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 scripts/i35/test_batch.py
python3 scripts/i35/test_landing.py
python3 scripts/i35/test_rehearse.py
python3 scripts/i35/perf.py
if [ "${1:-}" = "--round" ]; then
  python3 scripts/i35/replay.py
  python3 scripts/i35/trees.py
fi
