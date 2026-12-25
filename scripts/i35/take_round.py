#!/usr/bin/env python3
"""Step I35: the round after PR 473 as one file, so that the replay reads nothing from GitHub.

Reads only (GET): every pull request landed on `main` after the given commit, in landing order, with the integration
record that scripts/integrate.py wrote on it and the jobs of the run it landed on. Needs `gh` and a full clone. Usage:

    scripts/i35/take_round.py 2bd29f62..origin/main > scripts/i35/round-3.18.json

Format: that of scripts/i27/round-3.17.json, and `title` and `draft_until` for each landing. A landing whose run can't be
found has `run: null`; the replay marks it unknown and never guesses.
"""
from __future__ import annotations

import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "i27"))
import integrate              # noqa: E402  (its readers of GitHub, and git)
import integration_record     # noqa: E402
import snapshot as i27        # noqa: E402

REPO: Final = i27.REPO
NUMBER: Final = re.compile(r"^Merge pull request #(\d+) |\(#(\d+)\)$")


def landings(span: str) -> list[int]:
    out: list[int] = []
    for line in integrate.git("log", "--first-parent", "--reverse", "--format=%s", span).splitlines():
        m = NUMBER.search(line)
        assert m is not None, f"a commit on main that names no pull request: {line}"
        out.append(int(m.group(1) or m.group(2)))
    return out


def green_run(head: str, merged: str) -> int | None:
    """The newest pull request run of ci.yml on this head that had started before the landing and succeeded."""
    runs = integrate.gh([f"repos/{REPO}/actions/workflows/ci.yml/runs?head_sha={head}&event=pull_request&per_page=50"])
    good = [r for r in runs["workflow_runs"] if r["conclusion"] == "success" and r["created_at"] < merged]
    return max((int(r["id"]) for r in good), default=None)


def landing(n: int) -> dict[str, Any]:
    p = integrate.gh([f"repos/{REPO}/pulls/{n}"])
    _, events = integrate.load_record(REPO, n)
    run = green_run(p["head"]["sha"], p["merged_at"])
    return {"pr": n, "title": p["title"], "opened": p["created_at"], "merged": p["merged_at"], "merge": p["merge_commit_sha"],
            "head": p["head"]["sha"], "events": [integration_record.encode(e) for e in events],
            "run": None if run is None else i27.run_of(run)}


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    prs = landings(sys.argv[1])
    with ThreadPoolExecutor(6) as pool:
        json.dump({"repo": REPO, "span": sys.argv[1], "landings": list(pool.map(landing, prs))}, sys.stdout, indent=1)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
