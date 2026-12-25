#!/usr/bin/env python3
"""Fetch this run's Lake store within a bound (step I42; proposed for .github/actions/restore-build, not in use).

GitHub's download action gives up when no byte comes for 30 s, but it waits for a transfer that crawls until the job's limit.
Here one rule covers every way of not arriving: a try has DEADLINE_S seconds to bring the whole store, and is then killed.
The file gets its name only when its SHA-256 is the one that GitHub recorded at the upload, so no part is ever unpacked.

Usage: fetch_store.py --repo OWNER/NAME --run ID --name ARTIFACT --to FILE      needs `gh` (GH_TOKEN, actions: read)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal

DEADLINE_S: Final = 180.0       # the slowest of 1,045 downloads on 25 December took 127 s, the median 11
BUDGET_S: Final = 600.0         # for all tries together: a third of the check jobs' 30 minutes
PAUSES_S: Final = (5.0, 10.0, 20.0, 40.0)       # between tries, so at most five

Outcome = Literal["whole", "refused", "broke off", "wrong bytes", "overdue"]
Get = Callable[[Path, float], Outcome]      # writes what comes to the path, for at most so many seconds


@dataclass(frozen=True)
class Try:
    outcome: Outcome
    seconds: float
    size: int

    def __str__(self) -> str:
        return f"{self.outcome} after {self.seconds:.0f} s with {self.size / 1e6:.0f} MB"


def fetch(get: Get, to: Path, clock: Callable[[], float] = time.monotonic, sleep: Callable[[float], None] = time.sleep,
          tell: Callable[[Try], None] = lambda t: None) -> list[Try]:
    """The tries. `to` exists afterwards exactly when the last one is whole."""
    part = to.with_name(to.name + ".part")
    to.unlink(missing_ok=True)
    began, tries = clock(), list[Try]()
    for pause in (0.0, *PAUSES_S):
        left = BUDGET_S - (clock() - began) - pause
        if left <= 0:
            break
        sleep(pause)
        start = clock()
        try:
            outcome = get(part, min(DEADLINE_S, left))
            tries.append(Try(outcome, clock() - start, part.stat().st_size if part.exists() else 0))
            if outcome == "whole":
                os.replace(part, to)
        finally:
            part.unlink(missing_ok=True)
        tell(tries[-1])
        if outcome == "whole":
            break
    assert to.exists() == (tries[-1].outcome == "whole") and not part.exists()
    return tries


def from_github(repo: str, run: int, name: str) -> Get:
    def get(part: Path, limit: float) -> Outcome:
        end = time.monotonic() + limit
        try:
            said = subprocess.run(["gh", "api", f"repos/{repo}/actions/runs/{run}/artifacts?per_page=100&name={name}"],
                                  stdout=subprocess.PIPE, timeout=limit, check=True).stdout
            found = max((a for a in json.loads(said)["artifacts"] if a["name"] == name), key=lambda a: int(a["id"]), default=None)
            if found is None:
                return "refused"
            with part.open("wb") as f:
                subprocess.run(["gh", "api", f"repos/{repo}/actions/artifacts/{int(found['id'])}/zip"], stdout=f,
                               timeout=max(0.0, end - time.monotonic()), check=True)
        except subprocess.TimeoutExpired:
            return "overdue"
        except (subprocess.CalledProcessError, ValueError, KeyError):
            return "broke off" if part.exists() and part.stat().st_size else "refused"
        with part.open("rb") as f:
            return "whole" if found["digest"] == "sha256:" + hashlib.file_digest(f, "sha256").hexdigest() else "wrong bytes"
    return get


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True)
    p.add_argument("--run", type=int, required=True)
    p.add_argument("--name", required=True)
    p.add_argument("--to", type=Path, required=True)
    a = p.parse_args()
    a.to.parent.mkdir(parents=True, exist_ok=True)

    def tell(t: Try) -> None:
        print(f"{'' if t.outcome == 'whole' else '::warning::'}fetch_store: {t}", flush=True)
    tries = fetch(from_github(a.repo, a.run, a.name), a.to, tell=tell)
    if tries[-1].outcome == "whole":
        return 0
    print(f"::error::fetch_store: the store of run {a.run} did not arrive in {len(tries)} tries; nothing was unpacked", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
