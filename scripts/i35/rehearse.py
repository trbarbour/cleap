#!/usr/bin/env python3
"""Step I35, the hosted rehearsal (REPORT-I35, appendix; Tim, 25 December). **Only for a disposable repository, never for CLeaP's.**

    setup    the files and one base branch for each trial, on families that Tim's three rules protect
    pairs    R1 to R4: two green changes on one base, both asked to merge, one after the other or at once
    batch    R5 to R7: an aggregate of three changes, what the host shows of them, and a lost answer
    push     R8: a fast-forward push of a green tip

Each trial has a base branch of its own, so that trials can be prepared side by side; a family of branches has one rule:

    loose-*     as CLeaP's `main` today (strict off, administrators exempt)
    exempt-*    strict, administrators exempt
    strict-*    strict, for everybody

What came of a trial is read from the repository (`judge`), never from the answers alone. The event log is one JSON line for each trial;
`pairs` leaves out the trials that it holds already.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Final, Literal

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import landing  # noqa: E402

Family = Literal["loose", "exempt", "strict"]
Verdict = Literal["none", "one", "both", "incident"]
CLEAP: Final = "cleap"
CHECK: Final = "all green"
WORKFLOW: Final = """name: check
on: [pull_request]
permissions: {}
jobs:
  green:
    name: all green
    runs-on: ubuntu-latest
    steps:
      - run: sleep 2
"""


# ---------------------------------------------------------------------------------------------------------------
# What came of a trial. No input or output here.

@dataclass(frozen=True)
class Commit:
    sha: str
    parents: tuple[str, ...]


@dataclass(frozen=True)
class Answer:
    """To one merge request."""
    status: int                    # HTTP
    message: str
    began: float                   # seconds after the trial's start, by this machine's clock
    ended: float

    @property
    def ok(self) -> bool:
        return self.status == 200


def judge(base: str, line: Sequence[Commit], heads: tuple[str, str], answers: tuple[Answer, Answer]) -> tuple[Verdict, str]:
    """`line`: the branch's first-parent commits after `base`, oldest first. Both heads were tested on `base`, so if both are in, the
    later one landed on a base that its checks never saw. An answer that the branch contradicts is an incident, and so is any commit
    that isn't the merge of one of the heads on the tip before it."""
    before, landed = base, []
    for c in line:
        if len(c.parents) != 2 or c.parents[0] != before or c.parents[1] not in heads or c.parents[1] in landed:
            return "incident", f"{c.sha[:10]} isn't a merge of a head on the tip before it"
        landed.append(c.parents[1])
        before = c.sha
    for head, a in zip(heads, answers):
        if a.ok != (head in landed):
            return "incident", f"{head[:10]}: the answer was {a.status}, and it is {'in' if head in landed else 'not in'}"
    return ("none", "one", "both")[len(landed)], ""


def upper_bound(trials: int, confidence: float = 0.95) -> float:
    """The rate of an event that never came in so many independent trials is below this, with that confidence."""
    assert trials > 0
    return float(1.0 - (1.0 - confidence) ** (1.0 / trials))


# ---------------------------------------------------------------------------------------------------------------
# The host.

def disposable(repo: str) -> str:
    """The one place where the target is accepted."""
    owner, _, name = repo.partition("/")
    if not owner or not name or "/" in name or CLEAP in name.lower():
        raise ValueError(f"not a disposable repository: {repo!r}")
    return repo


@dataclass(frozen=True)
class Hosted:
    """The repository on GitHub and a clone of it."""
    repo: str
    clone: Path

    def __post_init__(self) -> None:
        disposable(self.repo)
        url = self.git("remote", "get-url", "origin")
        assert url.removesuffix(".git").endswith("/" + self.repo), f"the clone is of {url}, not of {self.repo}"

    def git(self, *args: str, text: str | None = None) -> str:
        r = subprocess.run(["git", *args], cwd=self.clone, capture_output=True, text=True, check=False, input=text)
        if r.returncode != 0:
            raise RuntimeError(f"git {' '.join(args)[:200]}: {r.stderr.strip()[-600:]}")
        return r.stdout.strip()

    def api(self, path: str, *args: str) -> Any:
        r = subprocess.run(["gh", "api", f"repos/{self.repo}/{path}", *args], capture_output=True, text=True, check=False)
        if r.returncode != 0:
            raise RuntimeError(f"{path}: {r.stderr.strip()[:300]} {r.stdout[:300]}")
        return json.loads(r.stdout) if r.stdout.strip() else None

    def commit(self, base: str, name: str, text: str) -> str:
        """One new file on `base`, without a checkout."""
        blob = self.git("hash-object", "-w", "--stdin", text=text)
        return self.git("commit-tree", self.tree_with(base, f"100644 blob {blob}\t{name}"), "-p", base, "-m", f"Add {name}")

    def tree_with(self, base: str, entry: str) -> str:
        return self.git("mktree", text="".join(x + "\n" for x in (*self.git("ls-tree", base).splitlines(), entry)))

    def tip(self, branch: str) -> str:
        self.git("fetch", "-q", "origin", f"+refs/heads/{branch}:refs/remotes/origin/{branch}")
        return self.git("rev-parse", f"origin/{branch}")

    def open(self, head: str, base: str, title: str) -> int:
        d = self.api("pulls", "-f", f"title={title}", "-f", f"head={head}", "-f", f"base={base}", "-f", "body=A trial.")
        return int(d["number"])

    def green(self, sha: str) -> bool:
        runs = self.api(f"commits/{sha}/check-runs?check_name={CHECK.replace(' ', '%20')}")["check_runs"]
        if any(r["conclusion"] not in (None, "success") for r in runs):
            raise RuntimeError(f"{sha}: the check isn't green")
        return any(r["conclusion"] == "success" for r in runs)

    def wait_green(self, shas: Sequence[str], limit: float = 600) -> None:
        end = time.monotonic() + limit
        for sha in shas:
            while not self.green(sha):
                if time.monotonic() > end:
                    raise RuntimeError(f"{sha}: no green check within {limit:.0f} s")
                time.sleep(5)

    def merge(self, number: int, sha: str, zero: float) -> Answer:
        """The same request as scripts/integrate.py makes."""
        began = time.monotonic() - zero
        r = subprocess.run(["gh", "api", "-i", "-X", "PUT", f"repos/{self.repo}/pulls/{number}/merge", "-f", "merge_method=merge", "-f",
                            f"sha={sha}"], capture_output=True, text=True, check=False)
        return answer(r.stdout, began, time.monotonic() - zero)

    def shown(self, number: int) -> landing.Shown:
        d = self.api(f"pulls/{number}")
        return landing.Shown(str(d["head"]["sha"]), bool(d["merged"]), d["state"] == "open")

    def close(self, number: int) -> None:
        self.api(f"pulls/{number}", "-X", "PATCH", "-f", "state=closed")

    def delete(self, branch: str) -> None:
        self.git("push", "-q", "origin", f":refs/heads/{branch}")

    def line(self, branch: str, base: str) -> tuple[Commit, ...]:
        self.git("fetch", "-q", "origin", f"+refs/heads/{branch}:refs/remotes/origin/{branch}")
        out = self.git("rev-list", "--first-parent", "--reverse", "--parents", f"{base}..origin/{branch}")
        return tuple(Commit(w[0], tuple(w[1:])) for w in (x.split() for x in out.splitlines()))


def answer(text: str, began: float, ended: float) -> Answer:
    """From the output of `gh api -i`: status line, headers, a blank line, the body."""
    head, _, body = text.replace("\r\n", "\n").partition("\n\n")
    words = head.split("\n", 1)[0].split()
    if len(words) < 2 or not words[0].startswith("HTTP/") or not words[1].isdigit():
        raise RuntimeError(f"no answer from the host: {text[:200]!r}")
    try:
        message = str(json.loads(body).get("message", ""))
    except ValueError:
        message = body[:200]
    return Answer(int(words[1]), message, round(began, 3), round(ended, 3))


# ---------------------------------------------------------------------------------------------------------------
# The trials.

def log(path: Path, entry: Mapping[str, object]) -> None:
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps({"at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), **entry}) + "\n")


def done(path: Path) -> set[str]:
    return {json.loads(x)["lane"] for x in path.read_text(encoding="utf-8").splitlines()} if path.exists() else set()


def lanes(family: Family, first: int, count: int) -> list[str]:
    assert 0 <= first and 0 < count and first + count <= 1000
    return [f"{family}-{i:03d}" for i in range(first, first + count)]


def setup(h: Hosted, counts: Mapping[Family, int]) -> None:
    """The workflow on `main`, and the base branches. To be run before the rules are set, so that no rule forbids a branch's birth."""
    main = h.tip("main")
    if ".github" not in h.git("ls-tree", "--name-only", main).splitlines():
        blob = h.git("hash-object", "-w", "--stdin", text=WORKFLOW)
        inner = h.git("mktree", text=f"100644 blob {blob}\tcheck.yml\n")
        outer = h.git("mktree", text=f"040000 tree {inner}\tworkflows\n")
        main = h.git("commit-tree", h.tree_with(main, f"040000 tree {outer}\t.github"), "-p", main, "-m", "The check of the trials")
        h.git("push", "-q", "origin", f"{main}:refs/heads/main")
    names = [x for f, n in counts.items() for x in lanes(f, 0, n)]
    for i in range(0, len(names), 50):
        h.git("push", "-q", "origin", *(f"{main}:refs/heads/{x}" for x in names[i:i + 50]))


@dataclass(frozen=True)
class Pair:
    lane: str
    base: str
    numbers: tuple[int, int]
    heads: tuple[str, str]


def prepare(h: Hosted, lane: str, pause: float) -> Pair:
    base = h.tip(lane)
    a, b = (h.commit(base, f"{lane}-{x}.txt", f"{lane} {x}\n") for x in "ab")
    h.git("push", "-q", "origin", f"{a}:refs/heads/t/{lane}-a", f"{b}:refs/heads/t/{lane}-b")
    numbers = []
    for x in "ab":
        numbers.append(h.open(f"t/{lane}-{x}", lane, f"{lane} {x}"))
        time.sleep(pause)
    return Pair(lane, base, (numbers[0], numbers[1]), (a, b))


def at_once(h: Hosted, p: Pair, shift: float) -> tuple[Answer, Answer]:
    """Both requests, the second one `shift` seconds after the first (before it, if negative)."""
    zero, gate = time.monotonic(), threading.Barrier(2)

    def one(i: int) -> Answer:
        gate.wait()
        time.sleep(max(0.0, shift if i else -shift))
        return h.merge(p.numbers[i], p.heads[i], zero)
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(one, (0, 1))
    return a, b


def in_turn(h: Hosted, p: Pair, _: float) -> tuple[Answer, Answer]:
    zero = time.monotonic()
    return h.merge(p.numbers[0], p.heads[0], zero), h.merge(p.numbers[1], p.heads[1], zero)


def pairs(h: Hosted, names: Sequence[str], ask: Callable[[Hosted, Pair, float], tuple[Answer, Answer]], path: Path, seed: int,
          pause: float, group: int, stop: Callable[[Verdict], bool], spread: float = 0.5, least: float = 0.0) -> int:
    """Prepares and runs the trials, a group at a time. 1 if `stop` ended them."""
    rng, held = random.Random(seed), done(path)
    assert 0 <= least <= spread
    draws = {x: rng.uniform(least - spread, spread - least) for x in names}
    shifts = {x: d + math.copysign(least, d) for x, d in draws.items()}
    todo = [x for x in names if x not in held]
    for i in range(0, len(todo), group):
        ready = [prepare(h, x, pause) for x in todo[i:i + group]]
        for p in ready:
            h.wait_green(p.heads)
            answers = ask(h, p, shifts[p.lane])
            verdict, why = judge(p.base, h.line(p.lane, p.base), p.heads, answers)
            log(path, {"lane": p.lane, "ask": ask.__name__, "shift": round(shifts[p.lane], 3), "verdict": verdict, "why": why, "base": p.base,
                       "heads": p.heads, "prs": p.numbers, "answers": [asdict(a) for a in answers]})
            print(p.lane, verdict, why, *(f"{a.status} {a.message} {a.began}-{a.ended}" for a in answers), flush=True)
            if verdict == "incident" or stop(verdict):
                return 1
    return 0


def batch(h: Hosted, lane: str, path: Path, disturbed: bool, lost: bool, limit: float = 120, keep: bool = False) -> landing.Report:
    """R5: three changes land by one aggregate. R6, `disturbed`: after the last look the first one's branch moves, the second one's is
    deleted (not with `keep`: a session may lack the right) and the third is closed by hand. R7, `lost`: the answer is thrown away, `main` is read, and the request is made again."""
    local, base = landing.Repo(h.clone), h.tip(lane)
    heads = [h.commit(base, f"{lane}-{i}.txt", f"{lane} {i}\n") for i in range(3)]
    h.git("push", "-q", "origin", *(f"{x}:refs/heads/t/{lane}-{i}" for i, x in enumerate(heads)))
    parts = tuple(landing.Part(h.open(f"t/{lane}-{i}", lane, f"{lane} {i}"), x) for i, x in enumerate(heads))
    c = landing.build(local, base, parts)
    h.git("push", "-q", "origin", f"{c.tip}:refs/heads/t/{lane}-all")
    number = h.open(f"t/{lane}-all", lane, f"{lane} batch")
    h.wait_green((*heads, c.tip))
    if disturbed:
        h.git("push", "-q", "origin", f"{h.commit(heads[0], 'late.txt', 'late')}:refs/heads/t/{lane}-0")
        if not keep:
            h.delete(f"t/{lane}-1")
        h.close(parts[2].pr)
    zero = time.monotonic()
    first = h.merge(number, c.tip, zero)
    h.git("update-ref", landing.MAIN, h.tip(lane))
    landed = landing.landing_of(local, c)
    again = h.merge(number, c.tip, zero) if lost else None
    assert len(h.line(lane, base)) == (landed is not None), "one landing, whatever was asked"
    looks: list[tuple[float, dict[int, landing.Shown]]] = []
    while not looks or (landed and not all(s.merged for s in looks[-1][1].values()) and time.monotonic() - zero < limit):
        time.sleep(2 if looks else 0)
        looks.append((round(time.monotonic() - zero, 1), {p.pr: h.shown(p.pr) for p in parts}))
    report = landing.reconcile(local, c, landed, looks[-1][1])
    log(path, {"lane": lane, "ask": "batch", "disturbed": disturbed, "kept": keep, "base": base, "tip": c.tip, "landing": landed, "first": asdict(first),
               "again": asdict(again) if again else None, "report": asdict(report),
               "looks": [(t, {str(k): asdict(v) for k, v in s.items()}) for t, s in looks]})
    return report


def push(h: Hosted, lane: str, path: Path) -> bool:
    """R8: a green commit with an open pull request is pushed to its base as a fast-forward. Whether the host takes it."""
    base = h.tip(lane)
    head = h.commit(base, f"{lane}.txt", lane)
    h.git("push", "-q", "origin", f"{head}:refs/heads/t/{lane}")
    number = h.open(f"t/{lane}", lane, lane)
    h.wait_green((head,))
    said = ""
    try:
        h.git("push", "-q", "origin", f"{head}:refs/heads/{lane}")
    except RuntimeError as e:
        said = str(e)
    taken = h.tip(lane) == head
    assert taken == (not said), said
    log(path, {"lane": lane, "ask": "push", "pr": number, "base": base, "head": head, "taken": taken, "said": said})
    return taken


def summary(path: Path) -> str:
    rows = [d for d in map(json.loads, path.read_text(encoding="utf-8").splitlines()) if "verdict" in d]
    out = ["| Family | Asked | Trials | None landed | One | Both, from one base | Refusals |", "|---|---|---:|---:|---:|---:|---|"]
    for key in sorted({(r["lane"].rsplit("-", 1)[0], r["ask"]) for r in rows}):
        mine = [r for r in rows if (r["lane"].rsplit("-", 1)[0], r["ask"]) == key]
        n = {v: sum(r["verdict"] == v for r in mine) for v in ("none", "one", "both", "incident")}
        assert n["incident"] == 0, "an incident needs a person, not a table"
        said: dict[str, int] = {}
        for r in mine:
            for a in r["answers"]:
                if a["status"] != 200:
                    text = f"{a['status']} {a['message']}"
                    said[text] = said.get(text, 0) + 1
        out.append(f"| {key[0]} | {key[1].replace('_', ' ')} | {len(mine)} | {n['none']} | {n['one']} | {n['both']} | "
                   + "; ".join(f"{k} ({v})" for k, v in sorted(said.items())) + " |")
    return "\n".join(out)


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", required=True, type=disposable)
    ap.add_argument("--clone", required=True, type=Path)
    ap.add_argument("--log", required=True, type=Path)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("setup")
    for f, n in (("loose", 10), ("exempt", 10), ("strict", 230)):
        s.add_argument(f"--{f}", type=int, default=n)
    p = sub.add_parser("pairs")
    p.add_argument("family", choices=("loose", "exempt", "strict"))
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--count", type=int, required=True)
    p.add_argument("--in-turn", action="store_true")
    p.add_argument("--pause", type=float, default=8.0, help="seconds after each new pull request: GitHub limits them by the hour")
    p.add_argument("--group", type=int, default=10)
    p.add_argument("--spread", type=float, default=0.5, help="the second request starts at most this many seconds before or after the first")
    p.add_argument("--least", type=float, default=0.0, help="and at least this many")
    b = sub.add_parser("batch")
    b.add_argument("lane")
    b.add_argument("--disturbed", action="store_true")
    b.add_argument("--keep", action="store_true")
    b.add_argument("--lost", action="store_true")
    q = sub.add_parser("push")
    q.add_argument("lane")
    sub.add_parser("summary")
    a = ap.parse_args(argv)
    if a.cmd == "summary":
        print(summary(a.log))
        return 0
    h = Hosted(a.repo, a.clone)
    if a.cmd == "setup":
        setup(h, {"loose": a.loose, "exempt": a.exempt, "strict": a.strict})
        return 0
    if a.cmd == "batch":
        print(batch(h, a.lane, a.log, a.disturbed, a.lost, keep=a.keep))
        return 0
    if a.cmd == "push":
        print("taken" if push(h, a.lane, a.log) else "refused")
        return 0
    return pairs(h, lanes(a.family, a.first, a.count), in_turn if a.in_turn else at_once, a.log, 35, a.pause, a.group,
                 lambda v: a.family == "strict" and v == "both", a.spread, a.least)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
