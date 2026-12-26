#!/usr/bin/env python3
"""The audit of the Agda study as two jobs and a verdict (step CAF8; doc/reports/REPORT-CAF8.md). An experiment: CI doesn't use it.

    split.py plan PLAN [--base REVISION]                          which job checks which roots
    split.py job N PLAN EVIDENCE                                  the evidence for the roots of job N, which is 1 or 2
    split.py verdict PLAN EVIDENCE EVIDENCE [--base REVISION] [--result FILE]
    split.py whole DIRECTORY [--base REVISION] [--result FILE]    all of that here, the jobs one after the other

Each takes --repo DIRECTORY, a checkout whose files under agda/ are those of its commit; by default the one that this file is
in. The three can run on three machines. The jobs share nothing but the plan, and each has Agda check all that its roots reach.

The verdict is the present gate, ../caf3/gate.py, with all its rules. Only the evidence comes from the two jobs, and not
from one run of the collector. It is believed if
  - the plan is the one that the verdict derives itself from its own checkout: the same commit, tree, base, roots and classes;
  - there is one result of each job, made for this plan, from this tree and with the same toolchain;
  - each is what the gate accepts from the collector, for exactly the roots of that job;
  - the two agree on every module that both describe;
  - no module of one job binds a builtin that the other job never saw together with it (see `apart`).
Exit codes are the gate's: 0 passed, 1 findings, 2 no verdict.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf3"))
sys.dont_write_bytecode = True

import gate                                                     # noqa: E402
from gate import CLASS, INVENTORY, ROOTS, Evidence, NoVerdict   # noqa: E402

JOBS: Final = (1, 2)
Root = tuple[str, str]          # its path and its class
IMPORT: Final = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)


@dataclass(frozen=True)
class Plan:
    """A function of the commit and the base alone."""
    commit: str
    tree: str                           # git's name for the contents of agda/, the toolchain and the collector included
    base: str | None                    # what the inventory is compared with
    shares: tuple[tuple[Root, ...], ...]

    def text(self) -> str:
        return json.dumps({"format": "caf8-plan-1"} | asdict(self), indent=1) + "\n"

    @property
    def digest(self) -> str:
        return hashlib.sha256(self.text().encode()).hexdigest()

    def paths(self, job: int) -> list[str]:
        return [path for path, _ in self.shares[job - 1]]


@dataclass(frozen=True)
class Collected:
    """What a job says. The tree and the toolchain are those that it found itself."""
    plan: str
    job: int
    commit: str
    tree: str
    toolchain: str
    code: int
    out: str
    err: str

    def text(self) -> str:
        return json.dumps({"format": "caf8-evidence-1"} | asdict(self)) + "\n"


# Files that another machine wrote. Whatever isn't exactly of the right form is no verdict.

def fields(path: Path, form: str, types: Mapping[str, type | tuple[type, ...]]) -> dict[str, object]:
    try:
        text = path.read_text(encoding="utf-8")
        found = json.loads(text)
    except OSError as e:
        raise NoVerdict(f"there is no {form.split('-')[1]} {path.name}: {e.strerror}") from e
    except ValueError as e:
        raise NoVerdict(f"{path.name} isn't whole") from e
    if not text.endswith("\n") or not isinstance(found, dict) or found.pop("format", None) != form or found.keys() != types.keys():
        raise NoVerdict(f"{path.name} isn't a file of the form {form}")
    if any(type(found[k]) not in (t if isinstance(t, tuple) else (t,)) for k, t in types.items()):
        raise NoVerdict(f"{path.name} has a field of another type")
    return found


def read_plan(path: Path) -> Plan:
    f = fields(path, "caf8-plan-1", {"commit": str, "tree": str, "base": (str, type(None)), "shares": list})
    shares = f["shares"]
    assert isinstance(shares, list)
    if not all(isinstance(s, list) and all(isinstance(r, list) and [type(c) for c in r] == [str, str] for r in s) for s in shares):
        raise NoVerdict(f"{path.name} has shares that aren't understood")
    base = f["base"]
    return Plan(str(f["commit"]), str(f["tree"]), None if base is None else str(base), tuple(tuple((r[0], r[1]) for r in s) for s in shares))


def read_collected(path: Path) -> Collected:
    f = fields(path, "caf8-evidence-1", {"plan": str, "job": int, "commit": str, "tree": str, "toolchain": str, "code": int, "out": str, "err": str})
    job, code = f["job"], f["code"]
    assert isinstance(job, int) and isinstance(code, int)
    return Collected(str(f["plan"]), job, str(f["commit"]), str(f["tree"]), str(f["toolchain"]), code, str(f["out"]), str(f["err"]))


def write_whole(path: Path, text: str) -> None:
    """All of it or nothing: a job that is killed leaves no file under this name."""
    part = path.with_name(path.name + ".part")
    part.write_text(text, encoding="utf-8")
    part.replace(path)


# The plan.

def source_of(repo: Path) -> tuple[str, str]:
    """The commit and the tree of agda/, if the files are those of the commit."""
    changed = gate.git(repo, "status", "--porcelain", "--untracked-files=all", "--", "agda").splitlines()
    if changed:
        raise NoVerdict(f"the files under agda/ aren't those of the commit: {changed[0].strip()}" + (f" and {len(changed) - 1} more" if changed[1:] else ""))
    return gate.git(repo, "rev-parse", "HEAD").strip(), gate.git(repo, "rev-parse", "HEAD:agda").strip()


def plan_of(repo: Path, base: str | None) -> Plan:
    commit, tree = source_of(repo)
    inventory, _ = gate.read_inventory(gate.tsv_files(repo / "agda" / INVENTORY))
    roots = [(e.path, CLASS[e.kind]) for e in inventory.values() if e.kind in ROOTS]
    resolved = None if base is None else gate.git(repo, "rev-parse", "--verify", "--end-of-options", base + "^{commit}").strip()
    return Plan(commit, tree, resolved, divide(repo / "agda", roots, read_cost(COST)))


def study_of(path: str) -> str:
    """The directory of a client's step; all other roots are one group."""
    parts = path.split("/")
    return parts[1] if parts[0] == "clients" and len(parts) > 2 else ""


def divide(agda: Path, roots: Sequence[Root], cost: Mapping[str, int]) -> tuple[tuple[Root, ...], ...]:
    """Whole studies, so that what the roots of one study share is checked once. The study that reaches the most work comes
    first, and each goes to the job that then has less to do, so that no job is left without a root if there are two. Texts,
    imports and the times in cost.tsv are only read for the balance: a mistake about them costs time, and no root."""
    texts = {p.relative_to(agda / top).with_suffix("").as_posix().replace("/", "."): p.read_text(encoding="utf-8") for top in ("src", "clients") for p in (agda / top).rglob("*.agda")}
    work = work_of(texts, cost)
    studies: dict[str, list[Root]] = {}
    for r in sorted(roots):
        studies.setdefault(study_of(r[0]), []).append(r)
    if len(studies) < len(JOBS):
        studies = {r[0]: [r] for r in sorted(roots)}
    needs = {}
    for name, mine in studies.items():
        needs[name] = below(texts, [path.split("/", 1)[1].removesuffix(".agda").replace("/", ".") for path, _ in mine])
    shares: list[list[Root]] = [[] for _ in JOBS]
    has: list[set[str]] = [set() for _ in JOBS]
    for name in sorted(studies, key=lambda s: (-sum(work[m] for m in needs[s]), s)):
        job = min(range(len(JOBS)), key=lambda j: (sum(work[m] for m in has[j] | needs[name]), len(shares[j]), j))
        shares[job] += studies[name]
        has[job] |= needs[name]
    return tuple(tuple(sorted(s)) for s in shares)


COST: Final = HERE / "cost.tsv"


def read_cost(path: Path) -> dict[str, int]:
    """Hundredths of a second for each module: whole numbers, so that a sum doesn't depend on its order."""
    return {m: round(float(seconds) * 100) for m, seconds in gate.rows(path.name, path.read_text(encoding="utf-8"), (2,))}


def work_of(texts: Mapping[str, str], cost: Mapping[str, int]) -> dict[str, int]:
    """The recorded time of a module. A module without one counts by its length, at the average of the others."""
    known = [m for m in texts if m in cost]
    rate = sum(cost[m] for m in known) / max(1, sum(len(texts[m]) for m in known)) if known else 1
    return {m: cost[m] if m in cost else round(rate * len(t)) for m, t in texts.items()}


def below(texts: Mapping[str, str], start: Sequence[str]) -> set[str]:
    seen: set[str] = set()
    waiting = list(start)
    while waiting:
        m = waiting.pop()
        if m in texts and m not in seen:
            seen.add(m)
            waiting += IMPORT.findall(texts[m])
    return seen


# A job.

def toolchain_of(agda: Path) -> str:
    """Nix's name for the pinned Agda, its library and the collector: a digest of all that they are made from."""
    r = subprocess.run(["nix-instantiate", str(agda / "caf3/toolchain.nix")], stdin=subprocess.DEVNULL, capture_output=True, text=True)
    name = r.stdout.strip()
    if r.returncode or not re.fullmatch(r"/nix/store/[0-9a-z]{32}-\S+\.drv", name):
        raise NoVerdict(f"the toolchain has no name: {(r.stderr.strip().splitlines() or ['Nix said nothing'])[-1]}")
    return name


def collect(repo: Path, plan: Plan, job: int) -> Collected:
    """On a copy of the commit's own files, so nothing that lies in the checkout is there, such as interfaces."""
    commit, tree = source_of(repo)
    if (commit, tree) != (plan.commit, plan.tree):
        raise NoVerdict(f"the plan is for commit {plan.commit}, and this is {commit}")
    with tempfile.TemporaryDirectory(prefix="caf8-") as d:
        packed = subprocess.run(["git", "archive", commit, "agda"], cwd=repo, capture_output=True, check=True).stdout
        with tarfile.open(fileobj=io.BytesIO(packed)) as t:
            t.extractall(d, filter="data")
        agda = Path(d) / "agda"
        name = toolchain_of(agda)
        if not plan.paths(job):
            return Collected(plan.digest, job, commit, tree, name, 0, "", "")       # the study has a single root
        env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_CAF3"}
        r = subprocess.run([str(agda / "caf3/audit.sh"), *plan.paths(job)], env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    return Collected(plan.digest, job, commit, tree, name, r.returncode, r.stdout, "\n".join(r.stderr.splitlines()[-40:]))


# The verdict.

def believed(plan: Plan, results: Sequence[Collected]) -> Evidence | tuple[Evidence, Evidence]:
    """The evidence of each job. It is that of one alone if the other one has no root."""
    if sorted(r.job for r in results) != list(JOBS):
        raise NoVerdict(f"the results are those of the jobs {sorted(r.job for r in results)}, not one of each")
    for r in results:
        if r.plan != plan.digest:
            raise NoVerdict(f"job {r.job} worked on another plan")
        if (r.commit, r.tree) != (plan.commit, plan.tree):
            raise NoVerdict(f"job {r.job} read another commit: {r.commit}")
    if len({r.toolchain for r in results}) != 1:
        raise NoVerdict("the jobs had different toolchains")
    parts, wrong = [], []
    for r in sorted(results, key=lambda r: r.job):
        if not plan.paths(r.job):
            if r.code or r.out:
                wrong.append(f"job {r.job}: it has no root, and says something")
            continue
        try:
            parts.append(gate.read_evidence(r.code, r.out, r.err, plan.paths(r.job)))
        except NoVerdict as e:
            wrong.append(f"job {r.job}: {e}")
    if wrong:
        raise NoVerdict("; ".join(wrong))
    return parts[0] if len(parts) == 1 else (parts[0], parts[1])


def joined(one: Evidence, two: Evidence) -> Evidence:
    """What one run would have found, if the two agree wherever they can be compared."""
    if one.core_builtins != two.core_builtins:
        raise NoVerdict("the jobs have different lists of core's builtins")
    differ = sorted(m for m in one.imports.keys() & two.imports.keys() if facts(one, m) != facts(two, m))
    if differ:
        raise NoVerdict(f"the jobs disagree about {', '.join(differ)}")
    both = Evidence(one.core_builtins, {**one.roots, **two.roots}, {**one.projects, **two.projects}, one.builtins | two.builtins, one.libraries | two.libraries,
                    {**one.imports, **two.imports}, one.breaches | two.breaches)
    if len(set(both.projects.values())) != len(both.projects):
        raise NoVerdict("the jobs have two modules from one file")
    return both


def facts(e: Evidence, m: str) -> tuple[object, ...]:
    """All that the evidence says of a module, but for the roots."""
    return e.projects.get(m), m in e.builtins, m in e.libraries, e.imports[m], frozenset(b for x, b in e.breaches if x == m)


BINDS: Final = re.compile(r"\{-#\s*BUILTIN\b")


def apart(agda: Path, one: Evidence, two: Evidence) -> None:
    """One run of Agda imports all roots together, and so refuses two modules that bind the same builtin. Two runs can't see
    that if each has one of them. No module of the study binds a builtin today. If one does, and is in one job alone, then
    the other job must have no such module alone, and none of Agda's own, where builtins are bound."""
    for mine, other in ((one, two), (two, one)):
        def binding(e: Evidence, f: Evidence) -> list[str]:
            return sorted(m for m in e.projects.keys() - f.projects.keys() if BINDS.search((agda / e.projects[m]).read_text(encoding="utf-8")))
        left, right = binding(mine, other), binding(other, mine) + sorted(other.builtins - mine.builtins)
        if left and right:
            raise NoVerdict(f"{left[0]} binds a builtin in one job, and the other job alone has {right[0]}: nobody has imported the two together")


def judge(repo: Path, base: str | None, plan_file: Path, evidence: Sequence[Path], result: Path | None) -> int:
    """The gate, with the evidence of the jobs in place of its own. It asks for that as late as it does now, so whatever it
    finds in the inventory it says in the same words."""
    agda = repo / "agda"
    if (agda / "caf3/gate.py").read_bytes() != Path(gate.__file__).read_bytes():
        raise NoVerdict("the checkout has another gate than the one that would judge it")

    def collected(_: Path, roots: Sequence[str]) -> Evidence:
        if not roots:
            raise NoVerdict("the inventory has no root")
        plan = read_plan(plan_file)
        if plan != plan_of(repo, base):
            raise NoVerdict("the plan isn't the one that this checkout has")
        if sorted(p for job in JOBS for p in plan.paths(job)) != sorted(roots):
            raise NoVerdict("the plan has other roots than the inventory, or one of them twice")
        found = believed(plan, [read_collected(p) for p in evidence])
        if isinstance(found, Evidence):
            return found
        both = joined(*found)
        apart(agda, *found)
        return both
    with patch.object(gate, "collect", collected):
        return gate.check(agda, base, True, result)


def report(job: Collected) -> int:
    """The exit code of the job itself. What it found is judged later: here it only says whether there is evidence."""
    if job.code:
        print(f"job {job.job}: no evidence, the collector ended with {job.code}", *job.err.splitlines(), sep="\n  ", file=sys.stderr)
        return 2
    print(f"job {job.job}: evidence for the roots of its share")
    return 0


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="split.py")
    ap.add_argument("--repo", type=Path, default=HERE.parent.parent)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("plan")
    p.add_argument("plan", type=Path)
    p.add_argument("--base")
    p = sub.add_parser("job")
    p.add_argument("job", type=int, choices=JOBS)
    p.add_argument("plan", type=Path)
    p.add_argument("evidence", type=Path)
    p = sub.add_parser("verdict")
    p.add_argument("plan", type=Path)
    p.add_argument("evidence", type=Path, nargs="*")
    p.add_argument("--base")
    p.add_argument("--result", type=Path)
    p = sub.add_parser("whole")
    p.add_argument("directory", type=Path)
    p.add_argument("--base")
    p.add_argument("--result", type=Path)
    a = ap.parse_args(argv)
    repo: Path = a.repo.resolve()

    def planned(to: Path) -> int:
        plan = plan_of(repo, a.base)
        write_whole(to, plan.text())
        print("plan: " + " and ".join(f"{len(s)} roots" for s in plan.shares))
        return 0

    def done(job: int, plan: Path, to: Path) -> int:
        result = collect(repo, read_plan(plan), job)
        write_whole(to, result.text())
        return report(result)

    match a.command:
        case "plan":
            return planned(a.plan)
        case "job":
            return done(a.job, a.plan, a.evidence)
        case "verdict":
            return judge(repo, a.base, a.plan, a.evidence, a.result)
        case _:
            # As three kinds of machine would do it: what fails is said, and the verdict is asked for in any case.
            a.directory.mkdir()
            plan, evidence = a.directory / "plan.json", [a.directory / f"evidence-{job}.json" for job in JOBS]
            attempt(lambda: planned(plan))
            for job, to in zip(JOBS, evidence):
                attempt(lambda: done(job, plan, to))
            return judge(repo, a.base, plan, evidence, a.result)


def attempt(act: Callable[[], int]) -> int:
    try:
        return act()
    except NoVerdict as e:
        print(f"NO VERDICT  {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    try:
        sys.exit(attempt(lambda: main(sys.argv[1:])))
    except Exception as e:      # Python would end with 1, which means findings
        print(f"NO VERDICT  the split itself failed: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(2)
