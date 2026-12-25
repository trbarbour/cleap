#!/usr/bin/env python3
"""Step I37: writes down what GitHub recorded of the finished checks of every landing in a range of `main`.

    scripts/i37/snapshot.py FIRST LAST OUT.json.gz QUEUE.jsonl...

FIRST and LAST are commits of `main`; the landings after FIRST up to LAST are taken, in the order of `main`'s first parents.
For each one: the pull request's last CI run on the head that landed, and `main`'s own run on the merge. Of each job, its
times and its steps' times; from the logs of a Lean run, when each command of a composite step began, how long each module
took to compile, how long each self-test took and what became of an early build. From the queue's logs, when the change was first
selected after the landing before it. Nothing is measured here, and only finished runs are read.

Needs `gh` with read access and a clone that has the commits. The analysis (`path.py`) reads the file alone.
"""

import concurrent.futures
import gzip
import json
import re
import subprocess
import sys
from typing import Any

REPO = "trbarbour/cleap"
STAMP = re.compile(r"\ufeff?(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)(?:\.\d+)?Z (.*)")
BUILT = re.compile(r"\S+ \[\d+/\d+\] Built (\S+)(?: \((\d+(?:\.\d+)?)(ms|s)\))?\s*")
SELF_TEST = re.compile(r"test-checks: (\S+) passed \((\d+) s\)")


def out(*command: str) -> str:
    result = subprocess.run(command, capture_output=True, text=True, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"{' '.join(command)}: {result.stderr.strip()}")
    return result.stdout


def api(path: str) -> Any:
    return json.loads(out("gh", "api", f"repos/{REPO}/{path}"))


def from_log(job: int) -> dict[str, Any]:
    """The commands (`##[group]Run …`), modules and self-tests of a job, each with the second at which its line was written."""
    try:
        text = out("gh", "api", f"repos/{REPO}/actions/jobs/{job}/logs")
    except RuntimeError as error:
        return {"log": str(error)[:200]}
    marks, modules, tests, early = [], [], [], None
    for line in text.splitlines():
        if not (found := STAMP.fullmatch(line)):
            continue
        at, said = found.groups()
        if said.startswith("##[group]Run "):
            marks.append([at, said.removeprefix("##[group]Run ")[:80]])
        elif built := BUILT.fullmatch(said):
            name, time, unit = built.groups()
            modules.append([at, name, float(time or 0) / (1000 if unit == "ms" else 1)])
        elif test := SELF_TEST.fullmatch(said):
            tests.append([at, test[1], int(test[2])])
        elif said.startswith("early-build: {"):
            early = json.loads(said.removeprefix("early-build: "))
    return {"marks": marks, "modules": modules, "self_tests": tests, "early": early}


def run_on(head: str, event: str) -> dict[str, Any] | None:
    """The last CI run for this head and event, with its jobs (of its last attempt)."""
    runs = [r for r in api(f"actions/runs?head_sha={head}&event={event}&per_page=100")["workflow_runs"] if r["name"] == "CI"]
    if not runs:
        return None
    run = max(runs, key=lambda r: r["run_number"])
    jobs = api(f"actions/runs/{run['id']}/jobs?per_page=100")["jobs"]
    return {
        "id": run["id"], "attempt": run["run_attempt"], "created": run["created_at"], "conclusion": run["conclusion"],
        "runs_on_head": len(runs),
        "jobs": [{"id": j["id"], "name": j["name"], "conclusion": j["conclusion"], "created": j["created_at"],
                  "started": j["started_at"], "completed": j["completed_at"],
                  "steps": [[s["name"], s["conclusion"], s["started_at"], s["completed_at"]] for s in j["steps"]]} for j in jobs],
    }


def selections(paths: list[str]) -> dict[int, str]:
    """When each landed change was first selected after the landing before it."""
    events: list[dict[str, Any]] = []
    for path in paths:
        with open(path, encoding="utf-8") as file:
            events += [e for e in map(json.loads, file) if e.get("event") in ("selected", "landed")]
    chosen: dict[int, str] = {}
    since: dict[int, str] = {}
    for event in sorted(events, key=lambda e: str(e["at"])):
        if event["event"] == "selected":
            since.setdefault(event["pr"], event["at"])
        else:
            if event["pr"] in since:
                chosen.setdefault(event["pr"], since[event["pr"]])
            since = {}
    return chosen


def landing(merge: str) -> dict[str, Any]:
    base, head = out("git", "rev-parse", f"{merge}^1", f"{merge}^2").split()
    subject = out("git", "log", "-1", "--format=%s", merge)
    found = re.search(r"Merge pull request #(\d+)", subject)
    checks = run_on(head, "pull_request")
    if checks is not None:
        for job in checks["jobs"]:
            if job["conclusion"] != "skipped" and re.match(r"build|audit|imports|self-test", job["name"]):
                job.update(from_log(job["id"]))
    return {
        "pr": int(found[1]) if found else None, "merge": merge, "base": base, "head": head,
        "landed": out("git", "log", "-1", "--format=%cI", merge).strip(),
        "workflow": out("git", "rev-parse", f"{merge}:.github/workflows/ci.yml").strip(),
        "files": out("git", "diff", "--no-renames", "--name-only", base, merge).splitlines(),
        "checks": checks, "main": run_on(merge, "push"),
    }


def main() -> None:
    first, last, path, *queue = sys.argv[1:]
    first, last = (out("git", "rev-parse", f"{c}^{{commit}}").strip() for c in (first, last))
    chosen = selections(queue)
    merges = out("git", "rev-list", "--first-parent", "--merges", "--reverse", f"{first}..{last}").split()
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        landings = [{"selected": chosen.get(x["pr"]), **x} for x in pool.map(landing, merges)]
    with gzip.GzipFile(path, "wb", mtime=0) as file:
        file.write(json.dumps({"first": first, "last": last, "landings": landings}, separators=(",", ":")).encode())
    print(f"{len(landings)} landings")


if __name__ == "__main__":
    main()
