#!/usr/bin/env python3
"""The audit of the Agda study by four jobs and a verdict, as CI runs it (doc/reports/REPORT-CAF8.md).

    shares.py collect SHARE FILE                                       the evidence for the roots of share 1, 2, 3 or 4
    shares.py verdict FILE FILE FILE FILE [--base REVISION] [--result FILE] the gate, with that evidence
    shares.py show                                                     the roots of each share

By hand, `gate.py check` does all of it in one run: CI's five jobs only end sooner. Each command works on the commit of the
checkout that it lies in, and derives for itself which roots are in which share. So the jobs need nothing of each other but the
files, and each has Agda check all that its roots reach.

The verdict is gate.py's, with all its rules. Only the evidence comes from four runs of the collector and not from one. It is believed if
  - there is one file for each share, about the commit and the tree of agda/ that the verdict has itself;
  - each is about exactly the roots that the verdict puts in that share, and was made with the toolchain that the commit pins;
  - each is what the gate accepts from the collector;
  - they agree on every module that two of them describe.
One run of Agda also refuses two modules that bind the same builtin. Separate runs can't see that, and needn't: no audited module may
bind one at all, and each run reports those that do.

Exit codes are the gate's: 0 passed, 1 findings, 2 no verdict.
"""
from __future__ import annotations

import argparse
import functools
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.dont_write_bytecode = True

import gate                                                     # noqa: E402
from gate import INVENTORY, ROOTS, Evidence, NoVerdict          # noqa: E402

REPO: Final = HERE.parent.parent
SHARES: Final = (1, 2, 3, 4)    # CI's job `agda-roots` has one machine for each: scripts/change_routes.py compares the two lists
FORMAT: Final = "agda-roots-1"
Shares = tuple[tuple[str, ...], ...]
IMPORT: Final = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)


@dataclass(frozen=True)
class Collected:
    """What one job says. The commit, the tree and the toolchain are those that it found itself."""
    share: int
    commit: str
    tree: str               # git's name for the contents of agda/, the toolchain and the collector included
    toolchain: str
    roots: tuple[str, ...]
    code: int               # the collector's exit code and output, as the gate would read them
    out: str
    err: str

    def text(self) -> str:
        return json.dumps({"format": FORMAT} | asdict(self)) + "\n"


# Files that another machine wrote. Whatever isn't exactly of the right form is no verdict.

def fields(path: Path, form: str, types: Mapping[str, type]) -> dict[str, object]:
    try:
        text = path.read_text(encoding="utf-8")
        found = json.loads(text)
    except OSError as e:
        raise NoVerdict(f"there is no {path.name}: {e.strerror}") from e
    except ValueError as e:
        raise NoVerdict(f"{path.name} isn't whole") from e
    if not text.endswith("\n") or not isinstance(found, dict) or found.pop("format", None) != form or found.keys() != types.keys():
        raise NoVerdict(f"{path.name} isn't a file of the form {form}")
    if any(type(found[k]) is not t for k, t in types.items()):
        raise NoVerdict(f"{path.name} has a field of another type")
    return found


def read_collected(path: Path) -> Collected:
    f = fields(path, FORMAT, {"share": int, "commit": str, "tree": str, "toolchain": str, "roots": list, "code": int, "out": str, "err": str})
    share, roots, code = f["share"], f["roots"], f["code"]
    assert isinstance(share, int) and isinstance(roots, list) and isinstance(code, int)
    if not all(isinstance(r, str) for r in roots):
        raise NoVerdict(f"{path.name} has a field of another type")
    return Collected(share, str(f["commit"]), str(f["tree"]), str(f["toolchain"]), tuple(roots), code, str(f["out"]), str(f["err"]))


def write_whole(path: Path, text: str) -> None:
    """All of it or nothing: a job that is killed leaves no file under this name."""
    part = path.with_name(path.name + ".part")
    part.write_text(text, encoding="utf-8")
    part.replace(path)


# The division: a function of the commit alone.

def source_of(repo: Path) -> tuple[str, str]:
    """The commit and the tree of agda/, if the files are those of the commit."""
    changed = gate.git(repo, "status", "--porcelain", "--untracked-files=all", "--", "agda").splitlines()
    if changed:
        raise NoVerdict(f"the files under agda/ aren't those of the commit: {changed[0].strip()}" + (f" and {len(changed) - 1} more" if changed[1:] else ""))
    return gate.git(repo, "rev-parse", "HEAD").strip(), gate.git(repo, "rev-parse", "HEAD:agda").strip()


def shares_of(agda: Path) -> Shares:
    inventory, _ = gate.read_inventory(gate.tsv_files(agda / INVENTORY))
    return divide(agda, [e.path for e in inventory.values() if e.kind in ROOTS], read_cost(agda / COST))


def study_of(path: str) -> str:
    """The directory of a client's step; all other roots are one group."""
    parts = path.split("/")
    return parts[1] if parts[0] == "clients" and len(parts) > 2 else ""


def divide(agda: Path, roots: Sequence[str], cost: Mapping[str, int]) -> Shares:
    """Whole studies, so that what the roots of one study share is checked once. The study that reaches the most work comes
    first, and each goes to the job that then has less to do, so that no job is left without a root if there are two. Texts,
    imports and the times in cost.tsv are only read for the balance: a mistake about them costs time, and no root."""
    texts = {p.relative_to(agda / top).with_suffix("").as_posix().replace("/", "."): p.read_text(encoding="utf-8") for top in ("src", "clients") for p in (agda / top).rglob("*.agda")}
    work = work_of(texts, cost)
    studies: dict[str, list[str]] = {}
    for r in sorted(roots):
        studies.setdefault(study_of(r), []).append(r)
    if len(studies) < len(SHARES):
        studies = {r: [r] for r in sorted(roots)}
    needs = {}
    for name, mine in studies.items():
        needs[name] = below(texts, [path.split("/", 1)[1].removesuffix(".agda").replace("/", ".") for path in mine])
    shares: list[list[str]] = [[] for _ in SHARES]
    has: list[set[str]] = [set() for _ in SHARES]
    for name in sorted(studies, key=lambda s: (-sum(work[m] for m in needs[s]), s)):
        job = min(range(len(SHARES)), key=lambda j: (sum(work[m] for m in has[j] | needs[name]), len(shares[j]), j))
        shares[job] += studies[name]
        has[job] |= needs[name]
    return tuple(tuple(sorted(s)) for s in shares)


COST: Final = "caf3/cost.tsv"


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


def busy(top: int) -> str:
    """The two processes below `top` with the most processor time, from /proc: name, seconds and MB. It is only for whoever reads the log."""
    found: dict[int, tuple[int, str, float, int]] = {}
    for p in Path("/proc").iterdir():
        if p.name.isdigit():
            try:
                name, _, rest = (p / "stat").read_text().partition("(")[2].rpartition(")")
            except OSError:         # it has ended meanwhile
                continue
            f = rest.split()
            found[int(p.name)] = int(f[1]), name, (int(f[11]) + int(f[12])) / os.sysconf("SC_CLK_TCK"), int(f[21]) * os.sysconf("SC_PAGE_SIZE") >> 20

    def is_below(pid: int) -> bool:
        while pid in found and pid != top:
            pid = found[pid][0]
        return pid == top
    most = sorted((x for pid, x in found.items() if is_below(pid)), key=lambda x: -x[2])[:2]
    return ", ".join(f"{name} {seconds:.0f} s {mb} MB" for _, name, seconds, mb in most) or "no process"


def watched(command: Sequence[str], env: Mapping[str, str], every: float) -> subprocess.CompletedProcess[str]:
    """Runs it to its end, and says every so many seconds what it is at. Its own output comes whole and at the end, so without this a job
    that is stopped at CI's limit leaves nothing to tell slow work from a download that hangs."""
    begin = time.monotonic()
    with subprocess.Popen(command, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as p:
        while True:
            try:
                out, err = p.communicate(timeout=every)
                return subprocess.CompletedProcess(command, p.returncode, out, err)
            except subprocess.TimeoutExpired:
                print(f"after {time.monotonic() - begin:.0f} s: {busy(p.pid)}", file=sys.stderr, flush=True)
            except BaseException:
                p.kill()
                raise


def collect(share: int) -> Collected:
    """On a copy of the commit's own files, so nothing that lies in the checkout is there, such as interfaces."""
    commit, tree = source_of(REPO)
    with tempfile.TemporaryDirectory(prefix="agda-roots-") as d:
        packed = subprocess.run(["git", "archive", commit, "agda"], cwd=REPO, capture_output=True, check=True).stdout
        with tarfile.open(fileobj=io.BytesIO(packed)) as t:
            t.extractall(d, filter="data")
        agda = Path(d) / "agda"
        name, roots = toolchain_of(agda), shares_of(agda)[share - 1]
        if not roots:
            return Collected(share, commit, tree, name, roots, 0, "", "")       # the study has a single root
        env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_CAF3"}
        r = watched([str(agda / "caf3/audit.sh"), *roots], env, 60)
    return Collected(share, commit, tree, name, roots, r.returncode, r.stdout, "\n".join(r.stderr.splitlines()[-40:]))


# The verdict.

def believed(source: tuple[str, str], shares: Shares, toolchain: Callable[[], str], results: Sequence[Collected]) -> Evidence:
    if sorted(r.share for r in results) != list(SHARES):
        raise NoVerdict(f"the results are those of the shares {sorted(r.share for r in results)}, not one of each")
    results = sorted(results, key=lambda r: r.share)
    for r in results:
        if (r.commit, r.tree) != source:
            raise NoVerdict(f"share {r.share} was collected from another commit: {r.commit}")
        if r.roots != shares[r.share - 1]:
            raise NoVerdict(f"share {r.share} was collected for other roots than this commit gives it")
    expected = toolchain()
    for r in results:
        if r.toolchain != expected:
            raise NoVerdict(f"share {r.share} was collected with another toolchain than this commit's: {r.toolchain}")
    parts, wrong = [], []
    for r in results:
        if not r.roots:
            if r.code or r.out:
                wrong.append(f"share {r.share}: it has no root, and says something")
            continue
        try:
            parts.append(gate.read_evidence(r.code, r.out, r.err, r.roots))
        except NoVerdict as e:
            wrong.append(f"share {r.share}: {e}")
    if wrong:
        raise NoVerdict("; ".join(wrong))
    return functools.reduce(joined, parts)


def joined(one: Evidence, two: Evidence) -> Evidence:
    """What one run would have found, if the two agree wherever they can be compared."""
    if one.core_builtins != two.core_builtins:
        raise NoVerdict("the shares have different lists of core's builtins")
    differ = sorted(m for m in one.imports.keys() & two.imports.keys() if facts(one, m) != facts(two, m))
    if differ:
        raise NoVerdict(f"the shares disagree about {', '.join(differ)}")
    both = Evidence(one.core_builtins, {**one.roots, **two.roots}, {**one.projects, **two.projects}, one.builtins | two.builtins, one.libraries | two.libraries,
                    {**one.imports, **two.imports}, one.breaches | two.breaches)
    if len(set(both.projects.values())) != len(both.projects):
        raise NoVerdict("the shares have two modules from one file")
    return both


def facts(e: Evidence, m: str) -> tuple[object, ...]:
    """All that the evidence says of a module, but for the roots."""
    return e.projects.get(m), m in e.builtins, m in e.libraries, e.imports[m], frozenset(b for x, b in e.breaches if x == m)


def verdict(base: str | None, files: Sequence[Path], result: Path | None) -> int:
    """The gate asks for the evidence as late as it ever does, so whatever it finds in the inventory it says in the same words."""
    def evidence(agda: Path, roots: Sequence[str]) -> Evidence:
        if not roots:
            raise NoVerdict("the inventory has no root")
        source, shares = source_of(REPO), shares_of(agda)
        if sorted(r for s in shares for r in s) != sorted(roots):
            raise NoVerdict("the shares have other roots than the inventory, or one of them twice")
        return believed(source, shares, lambda: toolchain_of(agda), [read_collected(f) for f in files])
    return gate.check(REPO / "agda", base, True, result, evidence)


def main(argv: Sequence[str]) -> int:
    ap = argparse.ArgumentParser(prog="shares.py")
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("collect")
    p.add_argument("share", type=int, choices=SHARES)
    p.add_argument("file", type=Path)
    p = sub.add_parser("verdict")
    p.add_argument("files", type=Path, nargs="*")
    p.add_argument("--base")
    p.add_argument("--result", type=Path)
    sub.add_parser("show")
    a = ap.parse_args(argv)
    match a.command:
        case "collect":
            c = collect(a.share)
            write_whole(a.file, c.text())
            if c.code:      # what it found is judged later: here it only matters whether there is evidence
                print(f"share {c.share}: no evidence, the collector ended with {c.code}", *c.err.splitlines(), sep="\n  ", file=sys.stderr)
                return 2
            print(f"share {c.share}: evidence for {len(c.roots)} roots")
            return 0
        case "verdict":
            return verdict(a.base, a.files, a.result)
        case _:
            for n, roots in zip(SHARES, shares_of(REPO / "agda")):
                print(*(f"{n}\t{r}" for r in roots), sep="\n")
            return 0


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
        print(f"NO VERDICT  the audit itself failed: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(2)
