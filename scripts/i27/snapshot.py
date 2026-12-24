#!/usr/bin/env python3
"""Step I27: the recorded round as one file, so that the replay reads nothing from GitHub.

Reads only (GET): each landed pull request, the integration record that scripts/integrate.py wrote on it, and the jobs of
the run it landed on; then the recent runs that needed both suites. Usage, with `gh` and a full clone:

    scripts/i27/snapshot.py > scripts/i27/round-3.17.json
"""
from __future__ import annotations

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import integrate              # noqa: E402  (its readers of GitHub, and git)
import integration_record     # noqa: E402

REPO: Final = "trbarbour/cleap"
# doc/integration/merge-log.md 3.17: the landings in order, each with the run it landed on.
LANDINGS: Final = ((451, 51550804339), (454, 51555089492), (456, 51559558397), (458, 51561322946), (455, 51562695610),
                   (457, 51564651551), (460, 51566415152), (463, 51568884329), (461, 51570414257), (462, 51572337158),
                   (471, 51574096427), (467, 51575455589), (459, 51577090113), (468, 51578818381), (469, 51580179950),
                   (464, 51583029223), (470, 51584446988), (472, 51586046113), (465, 51587920924), (466, 51589572671))
# The runs of 24 December that needed both suites, since the Agda check has five parts (step CA0's routing).
MIXED_RUNS: Final = (51536472123, 51538198092, 51592246449)


def run_of(run: int) -> dict[str, Any]:
    r = integrate.gh([f"repos/{REPO}/actions/runs/{run}"])
    jobs = integrate.gh([f"repos/{REPO}/actions/runs/{run}/jobs?per_page=100"])["jobs"]
    return {"id": run, "head": r["head_sha"], "event": r["event"], "created": r["created_at"], "attempt": r["run_attempt"],
            "jobs": [{k: j[k] for k in ("name", "conclusion", "created_at", "started_at", "completed_at")} for j in jobs]}


def landing(x: tuple[int, int]) -> dict[str, Any]:
    n, run = x
    p = integrate.gh([f"repos/{REPO}/pulls/{n}"])
    _, events = integrate.load_record(REPO, n)
    return {"pr": n, "opened": p["created_at"], "merged": p["merged_at"], "merge": p["merge_commit_sha"],
            "head": p["head"]["sha"], "events": [integration_record.encode(e) for e in events], "run": run_of(run)}


def main() -> int:
    with ThreadPoolExecutor(6) as pool:
        landings, mixed = list(pool.map(landing, LANDINGS)), list(pool.map(run_of, MIXED_RUNS))
    json.dump({"repo": REPO, "landings": landings, "mixed_runs": mixed}, sys.stdout, indent=1)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
