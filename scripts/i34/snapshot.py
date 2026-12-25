#!/usr/bin/env python3
"""Step I34: what GitHub holds of the queue's own clock, as one file, so that the analysis reads nothing from GitHub.

Reads only (GET). For every pull request open at some time since SINCE: its number, when it was opened, merged and closed. Also the
integration record that scripts/integrate.py wrote on it, and, if it is merged, when the checks of the landed head began and ended. No text
that a person wrote is kept but the integrator's reasons, and no name. Usage, with `gh` and a full clone:

    scripts/i34/snapshot.py SINCE > scripts/i34/landings.json        SINCE: 2026-12-23T00:00:00Z
"""
from __future__ import annotations

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import integrate              # noqa: E402  (its readers of GitHub)
import integration_record     # noqa: E402

REPO: Final = "trbarbour/cleap"


def one(p: dict[str, Any]) -> dict[str, Any]:
    n = int(p["number"])
    out: dict[str, Any] = {"pr": n, "opened": p["created_at"], "closed": p["closed_at"], "merged": p["merged_at"]}
    try:
        _, events = integrate.load_record(REPO, n)
    except integrate.ApiError as e:
        return {**out, "unreadable": str(e)[:200]}
    keep = ("at", "recorded", "event", "main", "head", "kind", "by", "until", "merge", "paused_s", "on", "reason", "why")
    out["events"] = [{k: v for k, v in integration_record.encode(e).items() if k in keep} for e in events]
    if p["merged_at"] is None:
        return out
    checks = integrate.gh([f"repos/{REPO}/commits/{p['head']['sha']}/check-runs?per_page=100"])["check_runs"]
    return {**out, "head": p["head"]["sha"], "merge": p["merge_commit_sha"],
            "checks": {"last": max((c["completed_at"] for c in checks if c["completed_at"]), default=None),
                       "first": min((c["started_at"] for c in checks if c["started_at"]), default=None),
                       "green": next((c["completed_at"] for c in checks if c["name"] == "all green"), None)}}


def main() -> int:
    [since] = sys.argv[1:]
    every = integrate.gh_pages(f"repos/{REPO}/pulls?state=all")
    mine = sorted((p for p in every if p["closed_at"] is None or p["closed_at"] >= since), key=lambda p: int(p["number"]))
    with ThreadPoolExecutor(6) as pool:
        rows = list(pool.map(one, mine))
    json.dump({"repo": REPO, "since": since, "taken": integrate.now(), "changes": rows}, sys.stdout, indent=0)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
