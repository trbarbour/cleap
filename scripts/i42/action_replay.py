#!/usr/bin/env python3
"""Step I42: what GitHub's download action does with a store that is refused, stands still, crawls, breaks off or is wrong.

Runs the action's own program, at the version that CI used on 25 December 2026, against the local server of clocked.mjs, on a
clock that only moves when nothing else can happen. No request leaves the machine, except to fetch the program once.
Checks each statement of doc/reports/REPORT-I42.md, section 3, and writes scripts/i42/action.tsv.

Usage: python3 scripts/i42/action_replay.py [--action FILE] [--node FILE]
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Final, Literal

HERE: Final = Path(__file__).resolve().parent
COMMIT: Final = "9000827ccba6bdab643e8b6fd33ac0654aef8333"      # actions/download-artifact v8.0.2, from the log of job 160157628870
PROGRAM: Final = "7834b909df0fd656f5ac1c4c4ab4ee3b5e2673e4f4f763549d8abbca16bc5bbe"
SIZE: Final = 1000                                              # stands for the store's 600 MB
STORE: Final = b"x" * SIZE
LIMIT_S: Final = 1800                                           # `timeout-minutes: 30` of the check jobs

End = Literal["passed", "failed", "stopped by the job's limit"]
OK: Final[dict[str, Any]] = {"do": "send"}


@dataclass(frozen=True)
class Case:
    name: str
    attempts: tuple[dict[str, Any], ...]
    end: End
    seconds: tuple[float, float]        # the clock at the end: at least, at most
    requests: int
    left: int                           # bytes that the action leaves under the store's name


SILENT: Final = {"do": "send", "sizes": [], "then": "silence"}
HALF: Final = {"do": "send", "sizes": [SIZE // 2]}
CRAWL: Final = {"do": "send", "sizes": [10] * 100}
CASES: Final = (
    Case("served", (OK,), "passed", (0, 1), 1, SIZE),
    Case("refused twice, then served", ({"do": "refuse"},) * 2 + (OK,), "passed", (10, 11), 3, SIZE),
    Case("refused always", ({"do": "refuse"},), "failed", (25, 27), 5, 0),
    Case("no answer", ({"do": "mute"},), "failed", (925, 927), 5, 0),
    Case("answered, then silent", (SILENT,), "failed", (175, 177), 5, 0),
    Case("silent once, then served", (SILENT, OK), "passed", (35, 36), 2, SIZE),
    Case("half, then silent", ({**HALF, "then": "silence"},), "failed", (175, 177), 5, SIZE // 2),
    Case("crawls, a piece every 31 s", ({**CRAWL, "gap": 31},), "failed", (175, 177), 5, 10),
    Case("crawls, a piece every 29 s", ({**CRAWL, "gap": 29},), "stopped by the job's limit", (1800, 1800), 1, 630),
    Case("slow, whole after 116 s", ({"do": "send", "sizes": [200] * 5, "gap": 29},), "passed", (116, 117), 1, SIZE),
    Case("cut off once, then served", ({**HALF, "then": "cut"}, OK), "passed", (35, 36), 2, SIZE),
    Case("ends early, length not announced", ({**HALF, "unsized": True}, OK), "failed", (0, 1), 1, SIZE // 2),
    Case("wrong bytes once", ({**OK, "corrupt": True}, OK), "failed", (0, 1), 1, SIZE),
)


@dataclass(frozen=True)
class Seen:
    end: End
    seconds: float
    requests: int
    left: int
    announced: int                      # lines "Downloading raw file", the last that the log of 25 December has

    def refutes(self, c: Case) -> bool:
        return (self.end, self.requests, self.left) != (c.end, c.requests, c.left) or not c.seconds[0] <= self.seconds <= c.seconds[1]


def program(given: Path | None, into: Path) -> Path:
    if given is None:
        url = f"https://codeload.github.com/actions/download-artifact/tar.gz/{COMMIT}"
        with urllib.request.urlopen(url, timeout=60) as r, tarfile.open(fileobj=io.BytesIO(r.read())) as t:
            member = t.extractfile(f"download-artifact-{COMMIT}/dist/index.js")
            assert member is not None
            given = into / "index.mjs"
            given.write_bytes(member.read())
    found = hashlib.sha256(given.read_bytes()).hexdigest()
    if found != PROGRAM:
        raise SystemExit(f"action_replay: not the action's program of {COMMIT[:10]}: {found}")
    return given


def run(c: Case, node: str, action: Path) -> Seen:
    with tempfile.TemporaryDirectory() as d:
        env = {"PATH": os.environ["PATH"], "GITHUB_WORKSPACE": d, "INPUT_NAME": "store", "INPUT_PATH": f"{d}/in",
               "INPUT_DIGEST-MISMATCH": "error", "INPUT_MERGE-MULTIPLE": "false", "INPUT_SKIP-DECOMPRESS": "false",
               "I42_CASE": json.dumps(c.attempts), "I42_SIZE": str(SIZE), "I42_LIMIT": str(LIMIT_S),
               "I42_DIGEST": "sha256:" + hashlib.sha256(STORE).hexdigest()}
        done = subprocess.run([node, "--import", str(HERE / "clocked.mjs"), str(action)], env=env, text=True, timeout=120,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        lines = done.stdout.splitlines()
        last: dict[str, Any] = json.loads(next(x for x in reversed(lines) if x.startswith("i42 "))[4:])
        assert last["what"] == "exit" and last["code"] == done.returncode, done.stdout
        store = Path(d) / "in/store"
        end: End = "passed" if done.returncode == 0 else "stopped by the job's limit" if done.returncode == 137 else "failed"
        assert (end == "passed") == ("Download artifact has finished successfully" in lines), done.stdout
        assert end != "passed" or store.read_bytes() == STORE, "the action accepted a wrong store"
        return Seen(end, float(last["at"]), int(last["attempts"]), store.stat().st_size if store.exists() else 0,
                    sum(x.startswith("Downloading raw file") for x in lines))


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--action", type=Path)
    p.add_argument("--node", default="node")
    a = p.parse_args()
    rows, bad = ["case\tend\tseconds\trequests\tbytes left\tannounced"], 0
    with tempfile.TemporaryDirectory() as d:
        action = program(a.action, Path(d))
        for c in CASES:
            s = run(c, a.node, action)
            bad += s.refutes(c)
            rows.append(f"{c.name}\t{s.end}\t{s.seconds:.0f}\t{s.requests}\t{s.left}\t{s.announced}" + ("\tNOT AS STATED" if s.refutes(c) else ""))
    print("\n".join(rows))
    if not bad:
        (HERE / "action.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    return min(bad, 1)


if __name__ == "__main__":
    sys.exit(main())
