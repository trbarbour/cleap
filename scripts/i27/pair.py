#!/usr/bin/env python3
"""Step I27: a model of one Lean and one Agda change tested once and landed together. **It lands nothing.**

An offline study (doc/TASK-LEAN-AFTER-476.md, I27; doc/reports/REPORT-I27.md). Nothing here talks to GitHub, and no
script of the integration queue reads it. `Hub` is what the model asks of a host; its one implementation is a disposable
local repository in test_pair.py.

    eligible   two reviewed changes and one base: may they share a run, and if not, every reason
    bind       the candidate: base, both heads, both reviews, the tree that holds both, and every check that must pass
    decide     the next step for a candidate, from one observation (pure)
    advance    one step with its effects; the journal makes a restart safe

What is decided elsewhere is read from there: which suites a path needs (change_routes.py), the excluded classes, the
near-root threshold, the memo comparison's paths and git's merge as GitHub makes it (integrate.py).
"""
from __future__ import annotations

import fnmatch
import functools
import re
import subprocess
import sys
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, Literal, Protocol

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import change_routes   # noqa: E402
import integrate       # noqa: E402

Stream = Literal["lean", "agda"]
STREAM: Final = {change_routes.LEAN: "lean", change_routes.AGDA: "agda"}
CI: Final = ".github/workflows/ci.yml"


# ---------------------------------------------------------------------------------------------------------------
# Eligibility.

@dataclass(frozen=True)
class Review:
    commit: str        # the commit that the receipt names
    clean: bool
    url: str


@dataclass(frozen=True)
class Change:
    pr: int
    head: str
    files: frozenset[str]              # every path of its diff from the base, a move by both
    review: Review | None              # the newest verdict on this head's change
    own_checks_green: bool             # its own run on its own head: readiness, never evidence for the pair
    draft: bool = False
    blocked: str | None = None         # the integrator's `--blocked`, or a conflict
    authorised: bool = True            # Tim's standing word covers it, and no hold is on it
    rebuilds: frozenset[str] | None = frozenset()   # modules that Lake rebuilds for it, on the graph of the pair's tree
    same_change: frozenset[str] = frozenset()       # earlier commits that differ from the head by clean refreshes alone
                                                    # (integrate.frozen_and_after): their review is the head's

    def reviewed(self) -> bool:
        return self.review is not None and self.review.clean and self.review.commit in self.same_change | {self.head}


@dataclass(frozen=True)
class Rules:
    """`own_scripts`: a directory `scripts/<name>/` that no check can reach is a study's own and excludes nothing. Otherwise every
    program under scripts/ excludes, as in B2."""
    own_scripts: bool


TODAY: Final = Rules(own_scripts=False)       # B2 of step I8 as it stands, but for its refusal of every Agda change
PROPOSED: Final = Rules(own_scripts=True)     # adopted: step I35 for a new directory, step I50 for an older one

# What decides how the Agda check judges: its scripts, pin and accepted answers, files at the root of agda/, and whatever isn't an
# Agda module in a directory that it copies (library files; the clients' accepted answers, clients/expected.txt and search.txt).
# A study's own files, beside its own runs in agda/<code>/, are none of these.
AGDA_CHECK: Final = re.compile(r"^agda/(scripts/|expected/|newer/|[^/]*$|(src|clients|test|driver)/(.*/)?[^/]*(?<!\.agda)$)")
OWN_DIRECTORY: Final = re.compile(r"^(scripts/[^/]+/)")
ANY_DIRECTORY: Final = re.compile(r"""scripts/[^/\s"'`]*\*[^/\s"'`]*/[^\s"'`]+""")     # such as every study's build file


def excluded(path: str, own: frozenset[str], rules: Rules) -> str | None:
    """Why a path keeps its change out of any pair, or None. `own`: the directories that `own_directories` found."""
    kind = change_routes.kind_of(path)
    if kind in ("shared", "unknown"):
        return f"{kind} path"
    if AGDA_CHECK.match(path):
        return "Agda check, pin, library file or accepted answers"
    m = OWN_DIRECTORY.match(path)
    if rules.own_scripts and m is not None and m.group(1) in own:
        return None
    what = integrate.excluded_kind(path)
    if what is None and path.startswith("scripts/") and not path.endswith(".txt"):
        return "data of the checks"     # B2 lets every such file pass; its reason, that a plain list is data, covers .txt
    return what


@dataclass(frozen=True)
class Refused:
    why: tuple[str, ...]


@dataclass(frozen=True)
class Eligible:
    lean: Change
    agda: Change


def eligible(a: Change, b: Change, *, base_red: str | None, front: int, overtaken: frozenset[int] = frozenset(),
             conflicted: frozenset[str] = frozenset(), own: frozenset[str] = frozenset(), rules: Rules = TODAY,
             tried: Iterable["Binding"] = ()) -> Eligible | Refused:
    """Every reason that applies. `front`: the change whose turn it is. `overtaken`: the changes that the other one would
    pass and that were passed once already. `conflicted`: paths that git can't merge in the pair's tree. `tried`: the
    candidates that were dropped; a head that was in one is tested alone (B7), with any partner refused."""
    why: list[str] = []
    dropped = tuple(tried)
    streams = {change_routes.suites(c.files) for c in (a, b)}
    if streams != {change_routes.LEAN, change_routes.AGDA}:
        why.append("not one Lean and one Agda change")
    if base_red is not None:
        why.append(f"main is red: {base_red}")
    if front not in (a.pr, b.pr):
        why.append(f"it is the turn of #{front}")
    if overtaken:
        why.append(f"a second overtake of {', '.join(f'#{n}' for n in sorted(overtaken))}")
    for c in (a, b):
        if not c.reviewed():
            why.append(f"#{c.pr}: no clean review of its head")
        if any(c.head in (t.lean.head, t.agda.head) for t in dropped):
            why.append(f"#{c.pr}: was in a pair that was dropped, so it is tested alone")
        if not c.own_checks_green:
            why.append(f"#{c.pr}: its own checks aren't green")
        if c.draft or not c.authorised:
            why.append(f"#{c.pr}: a draft, on hold, or not authorised")
        if c.blocked is not None:
            why.append(f"#{c.pr}: blocked by {c.blocked}")
        for what in sorted({w for w in (excluded(p, own, rules) for p in c.files) if w is not None}):
            why.append(f"#{c.pr}: {what}")
        if integrate.memo_touched(sorted(c.files), integrate.memo_paths()):
            why.append(f"#{c.pr}: the memo comparison's paths")
        if c.rebuilds is None:
            why.append(f"#{c.pr}: its dependencies are unknown")
        elif len(c.rebuilds) >= integrate.NEAR_ROOT:
            why.append(f"#{c.pr}: near the root, {len(c.rebuilds)} modules")
    if a.files & b.files:
        why.append(f"both touch {sorted(a.files & b.files)[0]}")
    for c, d in ((a, b), (b, a)):
        if c.rebuilds is not None and (hit := c.rebuilds & {integrate.module_of(p) for p in d.files}):
            why.append(f"#{d.pr} touches {sorted(str(m) for m in hit)[0]}, which depends on #{c.pr}")
    if conflicted:
        why.append(f"a conflict in {sorted(conflicted)[0]}")
    if why:
        return Refused(tuple(why))
    lean, agda = (a, b) if change_routes.suites(a.files) == change_routes.LEAN else (b, a)
    return Eligible(lean, agda)


def own_directories(base: str, tip: str, files: Iterable[str], cwd: str | None = None) -> frozenset[str]:
    """The directories scripts/<name>/ among `files` that no check can reach on `tip`: a study's own, new in this change or there
    before it (step I50; Tim, 1 January 2027). One that was there stays out if a check reads one of `files` in it by a pattern."""
    touched: dict[str, list[str]] = {}
    for p in files:
        if (m := OWN_DIRECTORY.match(p)) is not None:
            touched.setdefault(m.group(1), []).append(p)
    if not touched:
        return frozenset()
    reach = reached(tip, cwd)
    read = {d for d, inside in touched.items() if any(fnmatch.fnmatchcase(p, pattern) for p in inside for pattern in reach.patterns)}
    return frozenset(d for d in touched if d not in reach.directories
                     and (d not in read or not integrate.git("ls-tree", base, d, cwd=cwd)))


@dataclass(frozen=True)
class Reach:
    """What a check may run or read in the directories scripts/<name>/. `patterns`: paths with a `*` for the name."""
    directories: frozenset[str]
    patterns: frozenset[str]


@functools.cache
def reached(tip: str, cwd: str | None = None) -> Reach:
    """The directories scripts/<name>/ of `tip` that a check may run or read, and the patterns by which one reads files of all.
    Every program outside them is taken to run in a check: the workflows, the build file, the scripts beside them, the Agda
    programs. A directory is reached when such a program has its name as a word, in a comment too, or a program of a directory that
    is reached already. A Lean module outside scripts/ is compiled and no more, and it cites studies in its comments: there only a
    name after `scripts/` in a string counts."""
    paths = integrate.git("ls-tree", "-r", "-z", "--name-only", tip, cwd=cwd).rstrip("\0").split("\0")
    inside: dict[str, list[str]] = {}
    todo: list[str] = []
    for p in filter(is_program, paths):
        m = OWN_DIRECTORY.match(p)
        (todo if m is None else inside.setdefault(m.group(1), [])).append(p)
    every = {m.group(1): m.group(1).split("/")[1] for m in map(OWN_DIRECTORY.match, paths) if m is not None}
    out: set[str] = set()
    patterns: set[str] = set()
    while todo:
        named: set[str] = set()
        for path, text in contents(tip, todo, cwd).items():
            if path.endswith(".lean") and not path.startswith("scripts/"):
                quoted = {n for string in re.findall(r'(?<=")[^"`\n]*', text) for n in re.findall(r"scripts/([^/\s]+)", string)}
                named |= {d for d, n in every.items() if n in quoted}
            else:
                words = set(re.findall(r"[\w-]+", text))
                patterns |= set(ANY_DIRECTORY.findall(text))
                named |= {d for d, n in every.items() if n in words or (not re.fullmatch(r"[\w-]+", n) and n in text)}
        todo = [p for d in sorted(named - out) for p in inside.get(d, [])]
        out |= named
    return Reach(frozenset(out), frozenset(patterns))


def contents(tip: str, paths: list[str], cwd: str | None) -> dict[str, str]:
    """The text of each path in `tip`, in one call of git."""
    r = subprocess.run(["git", "cat-file", "--batch", "-z"], input="".join(f"{tip}:{p}\0" for p in paths).encode(), cwd=cwd,
                       capture_output=True, check=False)
    if r.returncode != 0:
        raise integrate.ApiError(f"git cat-file: {r.stderr.decode().strip()}")
    out, at = {}, 0
    for p in paths:
        end = r.stdout.index(b"\n", at)
        _, kind, size = r.stdout[at:end].decode().rsplit(" ", 2)
        assert kind == "blob", p
        out[p], at = r.stdout[end + 1:end + 1 + int(size)].decode(errors="replace"), end + 2 + int(size)
    assert at == len(r.stdout), "git gave more than was asked for"
    return out


def is_program(path: str) -> bool:
    return path.endswith((".yml", ".yaml", ".toml", ".nix", ".sh", ".py", ".lean", ".rs")) or "." not in path.rsplit("/", 1)[-1]


# ---------------------------------------------------------------------------------------------------------------
# The candidate.

def required_checks(workflow: str) -> frozenset[str]:
    """The name of every check of a run in which both suites run: each job of ci.yml, one for each part of a matrix. The
    one form of matrix that ci.yml uses is read; another raises."""
    out: set[str] = set()
    for job in change_routes.job_names(workflow):
        text = change_routes.job_text(workflow, job)
        if job == "all-green":
            out.add(integrate.REQUIRED_CHECK)
        elif "matrix:" not in text:
            out.add(job)
        else:
            parts = re.findall(r"matrix:\n        part: \[([\w, -]+)\]\n(?!        )", text + "\n")
            if len(parts) != 1:
                raise ValueError(f"{CI}: the matrix of {job} has a form that isn't read")
            out |= {f"{job} ({p.strip()})" for p in parts[0].split(",")}
    known = frozenset(change_routes.ALWAYS + change_routes.LEAN_JOBS + change_routes.AGDA_JOBS)
    if {n.split(" (")[0] for n in out} != known | {integrate.REQUIRED_CHECK}:
        raise ValueError(f"{CI}: jobs {sorted(out)}, which the routing policy doesn't know")
    return frozenset(out)


@dataclass(frozen=True)
class Part:
    pr: int
    head: str
    review: Review


@dataclass(frozen=True)
class Binding:
    """All that a verdict is about. A verdict on it says nothing of another binding, nor of either part alone."""
    base: str
    lean: Part
    agda: Part
    tip: str                     # base + lean, then + agda, by two merge commits
    tree: str
    required: frozenset[str]


IDENTITY: Final = {k: v for r in ("AUTHOR", "COMMITTER") for k, v in ((f"GIT_{r}_NAME", "Claude"), (f"GIT_{r}_EMAIL", "noreply@anthropic.com"))}


def merge_commit(first: str, second: str, message: str, cwd: str | None) -> str | frozenset[str]:
    """Git's merge of the two as GitHub makes it, as a commit and without a checkout; or the conflicted paths. The same
    parents always give the same commit."""
    m = integrate.text_merge([first, second], cwd=cwd)
    if m.conflicted:
        return m.conflicted
    date = integrate.git("show", "-s", "--format=%cI", first, cwd=cwd)
    return integrate.git("commit-tree", m.tree, "-p", first, "-p", second, "-m", message, cwd=cwd,
                         env={**IDENTITY, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date})


def build(base: str, lean: Change, agda: Change, cwd: str | None = None) -> str | frozenset[str]:
    tip: str | frozenset[str] = base
    for c in (lean, agda):
        assert isinstance(tip, str)
        tip = merge_commit(tip, c.head, f"Merge pull request #{c.pr}", cwd)
        if not isinstance(tip, str):
            return tip
    return tip


def bind(base: str, pair: Eligible, tip: str, cwd: str | None = None) -> Binding:
    """Refuses, by an assertion, a tip that isn't exactly git's own merge of the base and the two heads, or a tree whose run
    would leave a suite out. `build` gives one commit for the same inputs, so making it again compares every content,
    parent and message, those of the merge in between included."""
    assert tip == build(base, pair.lean, pair.agda, cwd=cwd), "the tip isn't the merge of the base and the two heads"
    changed = integrate.tree_diff(base, tip, cwd=cwd)
    assert changed == pair.lean.files | pair.agda.files, "the tip changes other paths than the two changes"
    assert change_routes.suites_for("pull_request", changed) == change_routes.EVERYTHING, "a suite would be left out"
    parts = [Part(c.pr, c.head, c.review) for c in (pair.lean, pair.agda) if c.review is not None and c.reviewed()]
    assert len(parts) == 2, "a change without a clean review of its head"
    return Binding(base, parts[0], parts[1], tip, integrate.git("rev-parse", f"{tip}^{{tree}}", cwd=cwd),
                   required_checks(integrate.git("show", f"{tip}:{CI}", cwd=cwd)))


# ---------------------------------------------------------------------------------------------------------------
# The decision.

@dataclass(frozen=True)
class Check:
    name: str
    conclusion: str | None    # None: not completed
    run: int
    attempt: int
    head: str
    tree: str                 # the tree that the run checked out


@dataclass(frozen=True)
class Now:
    """One look at the host."""
    main: str
    main_red: str | None
    heads: tuple[str, str]                        # Lean's, Agda's
    reviews: tuple[Review | None, Review | None]
    willing: tuple[bool, bool]                    # open, not a draft, authorised, not on hold
    tip: str | None                               # the candidate branch's head
    finding: bool                                 # a review finding on the candidate itself
    checks: tuple[Check, ...]
    run_over: bool                                # every run on the tip has ended


@dataclass(frozen=True)
class Wait:
    why: str


@dataclass(frozen=True)
class Land:
    binding: Binding


@dataclass(frozen=True)
class Apart:
    """The candidate is dropped. Each change goes back to the ordinary queue as it was, with no verdict from here."""
    why: str


@dataclass(frozen=True)
class Stop:
    """Nothing lands until a person has looked."""
    why: str


Action = Wait | Land | Apart | Stop


def verdict(b: Binding, checks: Iterable[Check], run_over: bool) -> Wait | Apart | None:
    """None: every required check has run on the bound tip and tree, and passed. A check that is missing, skipped,
    neutral or cancelled is no evidence. Of a check that was run again in one run the last attempt counts; two runs must
    agree. A check that isn't required must not have failed."""
    last: dict[tuple[str, int], Check] = {}
    for c in checks:
        if c.head == b.tip and c.tree == b.tree and ((c.name, c.run) not in last or last[c.name, c.run].attempt <= c.attempt):
            last[c.name, c.run] = c
    ended = [c for c in last.values() if c.conclusion is not None]
    bad = sorted(f"{c.name}: {c.conclusion}" for c in ended
                 if c.conclusion != "success" and (c.name in b.required or c.conclusion not in ("skipped", "neutral")))
    if bad:
        return Apart(bad[0])
    missing = sorted(b.required - {c.name for c in ended})
    if missing and run_over:
        return Apart(f"no evidence for {missing[0]}")
    if missing or len(ended) < len(last) or not run_over:
        return Wait(f"checks: {', '.join(missing) or 'one still runs'}")
    return None


def decide(b: Binding, o: Now) -> Action:
    if o.main_red is not None:
        return Stop(f"main is red: {o.main_red}")
    if o.main != b.base:
        return Apart("main moved")
    for part, head, review, willing in zip((b.lean, b.agda), o.heads, o.reviews, o.willing):
        if head != part.head:
            return Apart(f"#{part.pr}: its head moved")
        if review != part.review:
            return Apart(f"#{part.pr}: its review changed")
        if not willing:
            return Apart(f"#{part.pr}: closed, a draft, or on hold")
    if o.tip is not None and o.tip != b.tip:
        return Stop("the candidate branch isn't what was built")
    if o.tip is None:
        return Wait("the candidate has no branch")
    if o.finding:
        return Apart("a review finding on the candidate")
    return verdict(b, o.checks, o.run_over) or Land(b)


# ---------------------------------------------------------------------------------------------------------------
# The effects, and a restart.

class Hub(Protocol):
    """What the model needs of a host. `merge` is GitHub's: the head is pinned, `main` is not."""
    def look(self, b: Binding) -> Now: ...
    def publish(self, b: Binding) -> None: ...            # the candidate's branch and pull request; again: nothing
    def merge(self, b: Binding) -> None: ...              # merges the candidate's pull request; merged already: nothing
    def landing_of(self, tip: str) -> tuple[str, tuple[str, ...], str] | None: ...   # (commit, parents, tree) on main
    def merged(self, pr: int) -> bool: ...
    def withdraw(self, b: Binding) -> None: ...           # the branch, and the pull request if it is open; again: nothing


Outcome = Literal["landed", "apart", "stopped"]


@dataclass
class Journal:
    """Written before an effect, and read at a restart. `end` is final: an ended candidate is never taken up again.
    `cleared`: its branch is gone too, or is left for a person to see. Until then a restart withdraws it again."""
    binding: Binding | None = None
    end: tuple[Outcome, str] | None = None
    cleared: bool = True
    ended: list[Binding] = field(default_factory=list)

    def begin(self, b: Binding) -> None:
        assert self.binding is None or (self.end is not None and self.cleared), "one candidate at a time"
        assert b not in self.ended, "an ended candidate"
        self.binding, self.end, self.cleared = b, None, False

    def close(self, outcome: Outcome, why: str, *, cleared: bool = False) -> None:
        """The final decision, before the withdrawal: a crash between the two must not lose it."""
        assert self.binding is not None and self.end is None
        self.ended.append(self.binding)
        self.end, self.cleared = (outcome, why), cleared


def advance(hub: Hub, j: Journal) -> tuple[Outcome, str] | None:
    """One step; None: call again later. The end is decided and written down in one step, and given by the next, which
    withdraws the candidate; so only what the journal holds is ever carried out. Any prefix of it may have happened before: whether the candidate has landed is
    read from `main` itself, first, so a lost answer or a second delivery does nothing twice."""
    b = j.binding
    assert b is not None, "no candidate"
    if j.end is not None:
        if not j.cleared:
            hub.withdraw(b)
            j.cleared = True
        return j.end
    done = hub.landing_of(b.tip)
    if done is not None:
        commit, parents, tree = done
        if parents != (b.base, b.tip) or tree != b.tree:
            j.close("stopped", f"incident: landed as {commit[:10]} on a main that wasn't tested", cleared=True)
        elif not (hub.merged(b.lean.pr) and hub.merged(b.agda.pr)):
            return None     # the host hasn't marked both yet
        else:
            j.close("landed", commit)
        return None
    act = decide(b, hub.look(b))
    if isinstance(act, Land):
        assert act.binding == b
        hub.merge(b)
    elif isinstance(act, Wait):
        hub.publish(b)
    else:
        j.close("apart" if isinstance(act, Apart) else "stopped", act.why)
    return None
