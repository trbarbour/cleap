#!/usr/bin/env python3
"""Step I36: what the queue's own run of a change isn't: the run on its own head, `main`'s run after it, and early builds.

Reads only (GET), for every landing in the round files. Needs `gh`. Usage:

    scripts/i36/take_costs.py scripts/i35/round-3.18.json scripts/i36/round-later.json > scripts/i36/costs.json

`own` is the newest successful run of ci.yml on the head that was last called ready, `push` the run of ci.yml on the merge
commit; each is a map from a job to its seconds, or null where GitHub shows no finished run. `early` has the early builds.
"""
from __future__ import annotations

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path
from typing import Any, Final

sys.path[:0] = [str(Path(__file__).resolve().parents[1])]
import integrate      # noqa: E402  (its reader of GitHub)

REPO: Final = "repos/trbarbour/cleap/actions"


def seconds(run: int) -> dict[str, float]:
    jobs = integrate.gh([f"{REPO}/runs/{run}/jobs?per_page=100"])["jobs"]
    return {j["name"]: (datetime.fromisoformat(j["completed_at"]) - datetime.fromisoformat(j["started_at"])).total_seconds()
            for j in jobs if j["conclusion"] != "skipped"}


def newest(commit: str, event: str) -> dict[str, float] | None:
    runs = integrate.gh([f"{REPO}/workflows/ci.yml/runs?head_sha={commit}&event={event}&per_page=50"])["workflow_runs"]
    done = [int(r["id"]) for r in runs if r["conclusion"] == "success"]
    return seconds(max(done)) if done else None


def costs(l: dict[str, Any]) -> dict[str, Any]:
    ready = [e["head"] for e in l["events"] if e["event"] == "Ready"]
    return {"pr": l["pr"], "own": newest(ready[-1] if ready else l["head"], "pull_request"), "push": newest(l["merge"], "push")}


def early(since: str) -> list[dict[str, Any]]:
    runs = integrate.gh([f"{REPO}/workflows/shadow.yml/runs?per_page=100&created=%3E{since}"])["workflow_runs"]
    return [{"branch": r["head_branch"], "conclusion": r["conclusion"], "created": r["created_at"], "jobs": seconds(int(r["id"]))} for r in runs]


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    landings = [l for f in sys.argv[1:] for l in json.loads(Path(f).read_text())["landings"]]
    with ThreadPoolExecutor(8) as pool:
        out = list(pool.map(costs, landings))
    json.dump({"landings": out, "early": early(min(l["opened"] for l in landings))}, sys.stdout, indent=1)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
