#!/usr/bin/env python3
"""The Agda check's groups and jobs, replayed offline (step CAF6; doc/reports/REPORT-CAF6.md). Everything works on copies.

    replay.py manifest [--from REV]     each root with its group and its job under both rules
    replay.py verify [--from REV]       the model against the real script, with a stand-in for Agda: under a minute
    replay.py insert [--from REV]       a new group at the beginning, in the middle and at the end, the same way; then, by the
                                        model and recorded/cost.tsv, at every place, and the study's own growth
    replay.py cases                     faults on a small study, with the pinned Agda: some minutes
    replay.py time LOG [--from REV] [--rule RULE] [--insert PLACE] [--apart] PART...
                                        the real script on the whole study, with a clock on each call of Agda. --apart
                                        checks what a group needs of other groups first, so that its cost can be told apart
    replay.py cost PLAIN APART          cost.tsv from the logs of a plain run and of one with --apart, each of both study jobs
    replay.py needs PLAIN [--from REV]  what the groups check of each other: the model against Agda's own account in a log

REV is HEAD unless given. The model has two study jobs. The check has had three since 26 December, so replay with an earlier
commit, such as b2da52df. `verify` gives no verdict on a later one, and `manifest` shows two jobs even there. Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import os
import random
import statistics
import subprocess
import sys
import tarfile
import tempfile
import time
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from typing import Final, Literal, get_args

import assign
from assign import BESIDE, PARTS, RULES, STUDIES, Dealing, Part, Root

HERE: Final = Path(__file__).resolve().parent
REPO: Final = HERE.parent.parent
CHECK: Final = "agda/scripts/check.sh"
WORKERS: Final = 4              # of GitHub's machine for a public repository, and of this one
Place = Literal["beginning", "middle", "end"]
PLACES: Final[tuple[Place, ...]] = get_args(Place)
PATTERN: Final = "CA11E"        # the study whose copy is the private new group: its cost is near the median


class NoVerdict(Exception):
    pass


# Copies of the study, with changes to the script that are listed here.

def replace_once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise NoVerdict(f"expected once in the script, found {text.count(old)} times: {old!r}")
    return text.replace(old, new)


FAIL: Final = 'fail() { echo "agda check: $*" >&2; exit 1; }\n'
DEAL: Final = "part_of[$g]=studies$((i % 2 + 1)); i=$((i + 1));"
DEALS: Final[Mapping[str, str]] = {
    "alternate": DEAL,
    "by-name": 'part_of[$g]=studies$((0x$(printf %s "$g" | sha256sum | cut -c1-8) % 2 + 1));',
    "three": "part_of[$g]=studies$((i % 3 + 1)); i=$((i + 1));",       # a fault: there is no third job
}
SORTED: Final = 'group_of "$f"; done | LC_ALL=C sort -u)'
GROUP_LOOP: Final = '  while IFS= read -r f; do\n    [ "$(group_of "$f")" = "$1" ] || continue\n'

# Each call: exit code, seconds (wall, user, system), directory, arguments, the modules that Agda says it checks.
CLOCK: Final = r"""agda() {
  local o=@LOG@/$BASHPID.$EPOCHREALTIME rc=0 TIMEFORMAT='%R %U %S'
  { time command agda "$@" > "$o.out" 2> "$o.err"; } 2> "$o.time" || rc=$?
  printf '%s\t%s\t%s\t%s\t%s\n' "$rc" "$(cat "$o.time")" "${PWD##*/}" "$*" "$(sed -n 's/^ *Checking \([^ ]*\) .*/\1/p' "$o.out" | tr '\n' ' ')" >> @LOG@/calls.tsv
  cat "$o.out"; cat "$o.err" >&2; rm "$o.out" "$o.err" "$o.time"; return "$rc"
}
export -f agda
"""
# In place of Agda: it accepts what isn't under test/refused, and refuses the rest with the words that the file asks for.
STAND_IN: Final = r"""agda() {
  mkdir -p _build; printf '0\t0 0 0\t%s\t%s\t\n' "${PWD##*/}" "$*" >> @LOG@/calls.tsv
  case $1 in test/refused/*) ;; *) return 0;; esac
  echo "[$(sed -n 's/^-- expect: //p' "$1")]"; sed -n 's/^-- because: //p' "$1"; return 42
}
export -f agda
"""


def tree_at(revision: str, to: Path) -> Path:
    r = subprocess.run(["git", "-C", str(REPO), "archive", revision, "agda"], capture_output=True)
    if r.returncode:
        raise NoVerdict(r.stderr.decode().strip())
    with tarfile.open(fileobj=BytesIO(r.stdout)) as t:
        t.extractall(to, filter="data")
    return to


def paths_in(tree: Path) -> list[str]:
    agda = tree / "agda"
    return sorted(str(p.relative_to(agda)) for d in ("clients", "test/refused") for p in (agda / d).rglob("*") if p.is_file())


def roots_in(tree: Path) -> tuple[Root, ...]:
    return assign.discover(paths_in(tree))


def texts_in(tree: Path, roots: Iterable[Root]) -> dict[str, str]:
    return {r.path: (tree / "agda" / r.path).read_text(encoding="utf-8") for r in roots}


def groups_in(tree: Path) -> list[str]:
    return assign.in_order(r.group for r in roots_in(tree))


def name_at(groups: Sequence[str], place: Place) -> str:
    """After the first directory, after the middle one, or after the last: its name with a Q behind it."""
    directories = [g for g in groups if g != BESIDE]
    return directories[{"beginning": 0, "middle": len(directories) // 2, "end": -1}[place]] + "Q"


def insert(tree: Path, place: Place) -> str:
    """A private group: a copy of the study PATTERN under a new name."""
    name = name_at(groups_in(tree), place)
    for top in ("clients", "test/refused"):
        old, new = tree / "agda" / top / PATTERN, tree / "agda" / top / name
        new.mkdir()
        for f in old.iterdir():
            (new / f.name).write_text(f.read_text(encoding="utf-8").replace(PATTERN, name), encoding="utf-8")
    return name


@dataclass(frozen=True)
class Call:
    code: int
    wall: float
    cpu: float
    where: str
    what: str
    checked: tuple[str, ...]

    @property
    def group(self) -> str | None:
        return self.where.removeprefix("group-") if self.where.startswith("group-") else None


def seconds_of(text: str) -> float:
    """A time as bash prints it. Its rounding can leave the digit ten, written `:`, without a carry: `3.:00` is four seconds."""
    whole, _, rest = text.partition(".")
    return int(whole) + sum((ord(c) - ord("0")) * 0.1 ** (i + 1) for i, c in enumerate(rest))


def read_calls(log: Path) -> list[Call]:
    calls = []
    for line in log.read_text(encoding="utf-8").splitlines():
        code, seconds, where, what, checked = line.split("\t")
        wall, user, system = map(seconds_of, seconds.split())
        calls.append(Call(int(code), wall, user + system, where, what, tuple(checked.split())))
    return calls


@dataclass(frozen=True)
class Ran:
    code: int
    out: str
    wall: float
    calls: tuple[Call, ...]

    def groups(self, part: Part) -> list[str]:
        """The groups of a part, in the order in which the script starts them, from its own last line."""
        for line in self.out.splitlines():
            if line.startswith(f"{part}: "):
                return line.split("; groups ")[1].split(": ")[0].split()
        raise NoVerdict(f"the script doesn't name the groups of {part}: {self.out[-500:]}")

    def files(self) -> list[str]:
        return [c.what for c in self.calls if c.group is not None and assign.root_of(c.what) is not None]


def run(tree: Path, parts: Sequence[str], rule: str = "alternate", stand_in: bool = False, edit: Callable[[str], str] = lambda s: s,
        apart: bool = False) -> Ran:
    """The script of the tree, on a copy of itself with a clock or a stand-in, and with the rule."""
    script = tree / CHECK
    original = script.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="caf6-log-") as d:
        log = Path(d)
        s = replace_once(original, FAIL, FAIL + (STAND_IN if stand_in else CLOCK).replace("@LOG@", d))
        s = edit(replace_once(s, DEAL, DEALS[rule]))
        if stand_in:        # part modules then deals and checks its groups, and asks Agda for no list of imports
            s = replace_once(s, "\nmodules() {\n", "\nmeaning_apart() { :; }; core_apart() { :; }; interface_apart() { :; }\nmodules() {\n")
        if apart:
            roots = roots_in(tree)
            texts = texts_in(tree, roots)
            clients = {assign.module_name(r.path): (r.path, assign.imports_of(texts[r.path])) for r in roots if r.kind == "accepted"}
            for g, needs in assign.again(roots, texts).items():
                (log / f"needs-{g}").write_text("".join(clients[m][0] + "\n" for m in below_first(needs, {m: i for m, (_, i) in clients.items()})))
            s = replace_once(s, GROUP_LOOP, f'  while IFS= read -r f; do agda "$f"; done < {d}/needs-"$1"\n' + GROUP_LOOP)
        script.write_text(s, encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_TOOLCHAIN"} | ({"CLEAP_AGDA_TOOLCHAIN": "stand-in"} if stand_in else {})
        start = time.monotonic()
        try:
            r = subprocess.run([str(script), *parts], env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        finally:
            script.write_text(original, encoding="utf-8")
        wall = time.monotonic() - start
        calls = log / "calls.tsv"
        return Ran(r.returncode, r.stdout, wall, tuple(read_calls(calls)) if calls.exists() else ())


def below_first(modules: Iterable[str], imports: Mapping[str, frozenset[str]]) -> list[str]:
    done: list[str] = []

    def visit(m: str) -> None:
        if m not in done:
            for i in sorted(imports[m]):
                if i in imports:
                    visit(i)
            if m not in done:
                done.append(m)
    for m in sorted(modules):
        visit(m)
    return done


def started(dealing: Dealing) -> list[str]:
    """All groups, in the order in which bash lists the keys of an array that was filled in the order of their names. The
    script starts them in that order, which is neither the order of the names nor one of cost."""
    r = subprocess.run(["bash", "-c", 'declare -A p; for g; do p[$g]=1; done; printf "%s\\n" "${!p[@]}"', "_", *assign.in_order(dealing)], capture_output=True, text=True, check=True)
    return r.stdout.split()


# Reports. Each check says what was expected and what came.

class Tally:
    def __init__(self) -> None:
        self.passed = self.failed = 0

    def expect(self, what: str, ok: bool, detail: str = "") -> None:
        self.passed += ok
        self.failed += not ok
        print(("ok      " if ok else "WRONG   ") + what + (f": {detail}" if detail else ""), flush=True)

    def end(self) -> int:
        print(f"{self.passed} of {self.passed + self.failed} as expected")
        return 1 if self.failed else 0


def against_script(tally: Tally, tree: Path, rule: str, label: str) -> Dealing:
    roots = roots_in(tree)
    dealing = RULES[rule](r.group for r in roots)
    order = started(dealing)
    done: dict[Part, list[str]] = {}
    for part in PARTS:
        r = run(tree, [part], rule, stand_in=True)
        if r.code:
            raise NoVerdict(r.out[-800:])
        done[part] = r.files()
        tally.expect(f"{label}, {rule}, {part}: the script takes the model's groups, in its order", r.groups(part) == [g for g in order if dealing[g] == part], f"{len(r.groups(part))} groups, {len(done[part])} files")
    findings = assign.uncovered(roots, done)
    tally.expect(f"{label}, {rule}: each of the {len(roots)} roots is checked once over the three jobs", not findings, "; ".join(findings[:3]))
    return dealing


def manifest(revision: str) -> int:
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at(revision, Path(d))
        roots = roots_in(tree)
        rules = {n: rule(r.group for r in roots) for n, rule in RULES.items()}
        texts = texts_in(tree, roots)
        print("\t".join(["path", "group", "kind", *rules, "expected error"]))
        for r in roots:
            error = [l.removeprefix("-- expect: ") for l in texts[r.path].splitlines() if l.startswith("-- expect: ")] if r.kind == "refused" else []
            if r.kind == "refused" and len(error) != 1:
                raise NoVerdict(f"{r.path} has no line, or several, that name an error")
            print("\t".join([r.path, r.group, r.kind, *(x[r.group] for x in rules.values()), *error]))
    return 0


def verify(revision: str) -> int:
    tally = Tally()
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at(revision, Path(d))
        for rule in RULES:
            against_script(tally, tree, rule, "as it is")
    return tally.end()


@dataclass(frozen=True)
class Cost:
    own: float
    again: float

    @property
    def all(self) -> float:
        return self.own + self.again


def costs() -> dict[str, Cost]:
    lines = [l.split("\t") for l in (HERE / "recorded/cost.tsv").read_text().splitlines()[1:]]
    return {g: Cost(float(own), float(more)) for g, own, more, *_ in lines}


def percent(x: float) -> str:
    return f"{100 * x:.0f}%"


def insertions(revision: str) -> int:
    tally = Tally()
    known = costs()
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at(revision, Path(d) / "as-is")
        before = {n: rule(groups_in(tree)) for n, rule in RULES.items()}
        for place in PLACES:
            copy = tree_at(revision, Path(d) / place)
            name = insert(copy, place)
            for n in RULES:
                after = against_script(tally, copy, n, f"{name} at the {place}")
                gone = assign.moved(before[n], after)
                later = [g for g in assign.in_order(before[n]) if g != BESIDE and g.encode() > name.encode()]
                tally.expect(f"{name} at the {place}, {n}: what moves", gone == (later if n == "alternate" else []), f"{len(gone)} of {len(before[n]) - 1} directories")
        groups = groups_in(tree)
        missing = [g for g in groups if g not in known and g != BESIDE]
        if missing:
            raise NoVerdict(f"no cost is recorded for {' '.join(missing)}")
        model(groups, known)
    return tally.end()


def model(groups: Sequence[str], known: Mapping[str, Cost]) -> None:
    """Estimates from recorded seconds, not measurements."""
    cost = {g: known[g].all for g in groups if g != BESIDE}
    new = known[PATTERN].all
    directories = [g for g in groups if g != BESIDE]
    total, more = sum(cost.values()), sum(known[g].again for g in directories)
    print(f"\nestimated from recorded/cost.tsv: {total:.0f} s of work in {len(directories)} groups, {more:.0f} s of it ({percent(more / total)}) on modules of other groups")
    print(f"one group: median {statistics.median(cost.values()):.0f} s, mean {total / len(cost):.0f} s, most {max(cost.values()):.0f} s; the new one {new:.0f} s")
    print("with the best possible balance and order, each job's groups need " f"{max(total / 2 / WORKERS, max(cost.values())):.0f} s with {WORKERS} workers\n")

    def line(what: str, l: assign.Loads, gone: str) -> None:
        print(f"{what:32}{l.seconds[0]:8.0f}{l.seconds[1]:8.0f}{percent(l.excess):>8}{l.ends[0]:8.0f}{l.ends[1]:8.0f}{gone:>8}")
    print(f"{'rule and place':32}{'work 1':>8}{'work 2':>8}{'excess':>8}{'ends 1':>8}{'ends 2':>8}{'moved':>8}")
    for n, rule in RULES.items():
        old = rule(directories)
        line(f"{n}, as it is", assign.loads(old, [g for g in started(old) if g != BESIDE], cost, WORKERS), "")
        for place in PLACES:
            name = name_at(groups, place)
            after = rule([*directories, name])
            line(f"{n}, {place} ({name})", assign.loads(after, [g for g in started(after) if g != BESIDE], cost | {name: new}, WORKERS), str(len(assign.moved(old, after))))
    print("\na new group after each of the directories in turn: the longer job's end, and how many move")
    for n, rule in RULES.items():
        old = rule(directories)
        ends, gone = [], []
        for g in directories:
            after = rule([*directories, g + "Q"])
            ends.append(assign.loads(after, [x for x in started(after) if x != BESIDE], cost | {g + "Q": new}, WORKERS).longer)
            gone.append(len(assign.moved(old, after)))
        now = assign.loads(old, [x for x in started(old) if x != BESIDE], cost, WORKERS).longer
        print(f"  {n:10} now {now:.0f} s; then median {statistics.median(ends):.0f} s, from {min(ends):.0f} to {max(ends):.0f} s; {statistics.mean(gone):.0f} move on average, at most {max(gone)}")
    grown = [g for g in (HERE / "recorded/landed.txt").read_text().split() if g in cost]
    if set(grown) != set(directories):
        raise NoVerdict(f"recorded/landed.txt lacks {set(directories) - set(grown)}")
    print("\nthe study's own growth, in the order of landing, from the 10th directory on")
    for n, rule in RULES.items():
        excess, moves = [], 0
        for k in range(10, len(grown) + 1):
            now_d = rule(grown[:k])
            moves += len(assign.moved(rule(grown[: k - 1]), now_d))
            excess.append(assign.loads(now_d, grown[:k], cost, WORKERS).excess)
        print(f"  {n:10} the fuller job has {percent(statistics.median(excess))} more than half of the work (median), at most {percent(max(excess))}; {moves} moves")
    rng = random.Random(6)
    shares = []
    for _ in range(10_000):
        one = sum(c for c in cost.values() if rng.random() < 0.5)
        shares.append(max(one, total - one) / (total / 2) - 1)
    shares.sort()
    print(f"\n10,000 random dealings of these costs: median excess {percent(shares[5000])}, one in twenty over {percent(shares[9500])}")


# Faults, on a small study with the pinned Agda.

BASIS: Final = "{-# OPTIONS --safe --cubical-compatible #-}\nmodule Basis where\nopen import Agda.Builtin.Nat public\nopen import Agda.Builtin.Equality public\n"
SMALL: Final = ("A1", "B1", "C1", "D1", "E1")


def good(group: str, needs: str = "") -> str:
    more = f"import {needs}.Good\n" if needs else ""
    return f"{{-# OPTIONS --safe --cubical-compatible #-}}\nmodule {group}.Good where\nopen import Basis\n{more}\nfour : 2 + 2 ≡ 4\nfour = refl\n"


def bad(group: str, five: str = "5", expect: str = "-- expect: UnequalTerms\n", because: str = "-- because: 4 != 5\n") -> str:
    return f"{{-# OPTIONS --safe --cubical-compatible #-}}\n{expect}{because}module {group}.Bad where\nopen import Basis\n\nfour : 2 + 2 ≡ {five}\nfour = refl\n"


def small(to: Path) -> Path:
    tree = tree_at("HEAD", to)
    agda = tree / "agda"
    for d in ("src", "clients", "test"):
        subprocess.run(["rm", "-r", str(agda / d)], check=True)
    files = {"src/Basis.agda": BASIS, "clients/Beside.agda": good("X").replace("X.Good", "Beside"), "test/refused/Lone.agda": bad("X").replace("X.Bad", "Lone")}
    for g in SMALL:
        files |= {f"clients/{g}/Good.agda": good(g, "A1" if g == "C1" else ""), f"test/refused/{g}/Bad.agda": bad(g)}
    for path, text in files.items():
        (agda / path).parent.mkdir(parents=True, exist_ok=True)
        (agda / path).write_text(text, encoding="utf-8")
    return tree


@dataclass(frozen=True)
class Case:
    name: str
    change: Callable[[Path], None]
    fails: str | None                       # what the script must say when it fails; None if it must pass
    covered: bool = True                    # whether the two jobs together check every root once, if both pass
    rules: tuple[str, str] | None = None    # one for each job, where they differ or are faulty
    edit: Callable[[str], str] = lambda s: s


def put(path: str, text: str) -> Callable[[Path], None]:
    def act(agda: Path) -> None:
        (agda / path).parent.mkdir(parents=True, exist_ok=True)
        (agda / path).write_text(text, encoding="utf-8")
    return act


def nothing(_: Path) -> None:
    pass


def delete(path: str) -> Callable[[Path], None]:
    return lambda agda: (agda / path).unlink()


def not_unique(script: str) -> str:
    return replace_once(script, SORTED, SORTED.replace("sort -u", "sort"))


CASES: Final = (
    Case("the small study as it is; every directory name stands under both clients and refused", nothing, None),
    Case("a refused file is accepted by Agda", put("test/refused/B1/Bad.agda", bad("B1", "4")), "test/refused/B1/Bad.agda is accepted; expected UnequalTerms"),
    Case("a refused file fails with another error", put("test/refused/B1/Bad.agda", bad("B1", "six")), "is refused, but not with UnequalTerms"),
    Case("a refused file fails with that error for another reason", put("test/refused/B1/Bad.agda", bad("B1", "6")), "is refused, but not because '4 != 5'"),
    Case("a refused file doesn't name its error", put("test/refused/B1/Bad.agda", bad("B1", expect="")), "has no line '-- expect: <error>'"),
    Case("a refused file is deleted", delete("test/refused/B1/Bad.agda"), None),
    Case("a client isn't accepted", put("clients/B1/Good.agda", good("B1").replace("≡ 4", "≡ 5")), "clients/B1/Good.agda is not accepted"),
    Case("a directory without an Agda file", put("clients/B2/README.md", "nothing\n"), None),
    Case("a directory with refusals only", put("test/refused/B2/Bad.agda", bad("B2")), None),
    Case("two files with one module name, one accepted and one refused", put("test/refused/B1/Good.agda", bad("B1").replace("B1.Bad", "B1.Good")), "clients/B1/Good.agda is not accepted"),
    # Each directory has two files here, so each second place is its own, and all go to one job. The other one refuses to be empty.
    Case("the list names a group once for each of its files", nothing, "part 'studies1' has no group", rules=("alternate", "alternate"), edit=not_unique),
    Case("the list names a group once for each of its files", nothing, None, rules=("by-name", "by-name"), edit=not_unique),
    Case("a rule that deals to a third job, which nobody runs", nothing, None, covered=False, rules=("three", "three")),
    Case("the two jobs follow different rules", nothing, None, covered=False, rules=("alternate", "by-name")),
)


def cases() -> int:
    tally = Tally()
    for case in CASES:
        for rules in [case.rules] if case.rules else [(n, n) for n in RULES]:
            with tempfile.TemporaryDirectory() as d:
                tree = small(Path(d))
                case.change(tree / "agda")
                ran = {p: run(tree, [p], rule, edit=case.edit) for p, rule in zip(STUDIES, rules)}
                roots = [r for r in roots_in(tree) if r.group != BESIDE]
                label = f"{case.name} ({rules[0] if rules[0] == rules[1] else ' and '.join(rules)})"
                codes = [ran[p].code for p in STUDIES]
                if case.fails is None:
                    findings = assign.uncovered(roots, {p: r.files() for p, r in ran.items()})
                    tally.expect(label, codes == [0, 0] and (not findings) == case.covered, f"exit {codes[0]} and {codes[1]}; " + ("each root once" if not findings else "; ".join(findings)))
                else:
                    said = [case.fails in ran[p].out for p in STUDIES]
                    tally.expect(label, sorted(codes) == [0, 1] and said == [c == 1 for c in codes], f"exit {codes[0]} and {codes[1]}; {case.fails}")
    with tempfile.TemporaryDirectory() as d:        # what the script can't see, the inventory of step CAF3 does
        tree = tree_at("HEAD", Path(d))
        victim = next(r.path for r in roots_in(tree) if r.kind == "refused" and r.group == PATTERN)
        (tree / "agda" / victim).unlink()
        r = subprocess.run([sys.executable, str(tree / "agda/caf3/gate.py"), "inventory"], capture_output=True, text=True)
        tally.expect("a refused file of the whole study is deleted: the inventory's gate", r.returncode == 1 and victim in r.stderr, f"exit {r.returncode}; {r.stderr.splitlines()[0] if r.stderr else ''}")
    return tally.end()


# Clocks.

def timed(log: Path, revision: str, rule: str, place: Place | None, apart: bool, parts: Sequence[Part]) -> int:
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at(revision, Path(d))
        name = insert(tree, place) if place else None
        for part in parts:
            r = run(tree, [part], rule, apart=apart)
            grouped = [c for c in r.calls if c.group is not None]
            before = sum(c.wall for c in r.calls if c.group is None and c.where.startswith("tmp."))
            order: Mapping[str, float] = {g: sum(c.wall for c in grouped if c.group == g) for g in (r.groups(part) if r.code == 0 else [])}
            print(f"{revision} {rule} {'with ' + name if name else 'as it is'}{' apart' if apart else ''} {part}: exit {r.code}, {r.wall:.0f} s; sources one after another {before:.0f} s; "
                  f"groups {sum(order.values()):.0f} s of work, {finish_text(order)}; processor {sum(c.cpu for c in r.calls):.0f} s", flush=True)
            if r.code:
                print(r.out[-2000:])
                return 1
            with log.open("a", encoding="utf-8") as f:
                f.writelines("\t".join([str(c.code), f"{c.wall:.3f}", f"{c.cpu:.3f}", c.where if c.group is not None else "sources", c.what, " ".join(c.checked)]) + "\n" for c in r.calls)
    return 0


def finish_text(order: Mapping[str, float]) -> str:
    return f"{assign.finish(order.values(), WORKERS):.0f} s with {WORKERS} workers by the model"


def logged(log: Path) -> Iterable[tuple[str, Root, float, frozenset[str]]]:
    """(group, file, seconds, modules checked) for each file that a group checked."""
    for line in log.read_text(encoding="utf-8").splitlines():
        _, wall, _, where, what, checked = line.split("\t")
        root = assign.root_of(what)
        if where.startswith("group-") and root is not None:
            yield where.removeprefix("group-"), root, float(wall), frozenset(checked.split())


def cost(plain: Path, apart: Path) -> int:
    """A group's seconds are those of the plain run. Its own part is what its files needed in the run that had checked the
    modules of other groups before them; the rest is for those modules. (Their own calls in that run say too much, since each
    call reads all that it imports again.)"""
    every: dict[str, float] = {}
    own: dict[str, float] = {}
    files: dict[str, int] = {}
    more: dict[str, set[str]] = {}
    for g, _, seconds, checked in logged(plain):
        every[g] = every.get(g, 0.0) + seconds
        files[g] = files.get(g, 0) + 1
        more.setdefault(g, set()).update(m for m in checked if m.split(".")[0] != g and g != BESIDE)
    for g, root, seconds, checked in logged(apart):
        if root.group == g:
            own[g] = own.get(g, 0.0) + seconds
            late = [m for m in checked if m.split(".")[0] != g and g != BESIDE]
            if late:
                raise NoVerdict(f"{root.path} checked {late} of another group, which should have been checked before it")
    if every.keys() != own.keys():
        raise NoVerdict(f"the logs differ in {sorted(every.keys() ^ own.keys())}")
    print("group\town seconds\tseconds on other groups' modules\troots\tmodules of other groups")
    for g in assign.in_order(every):
        others = max(0.0, every[g] - own[g]) if more[g] else 0.0       # without such modules the difference is noise
        print(f"{g}\t{every[g] - others:.1f}\t{others:.1f}\t{files[g]}\t{len(more[g])}")
    return 0


def needs(revision: str, plain: Path) -> int:
    """The modules of other groups that each group needs by its imports, against those that Agda said it checks there."""
    tally = Tally()
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at(revision, Path(d))
        roots = roots_in(tree)
        model_says = assign.again(roots, texts_in(tree, roots))
    said: dict[str, set[str]] = {}
    for g, _, _, checked in logged(plain):
        said.setdefault(g, set()).update(m for m in checked if m.split(".")[0] != g)
    for g in assign.in_order(said):
        tally.expect(f"{g}: modules of other groups", said[g] == model_says[g], f"{len(said[g])}" + ("" if said[g] == model_says[g] else f"; differ in {sorted(said[g] ^ model_says[g])[:5]}"))
    return tally.end()


def main() -> int:
    p = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    sub = p.add_subparsers(dest="command", required=True)
    for n in ("manifest", "verify", "insert"):
        sub.add_parser(n).add_argument("--from", dest="revision", default="HEAD")
    sub.add_parser("cases")
    t = sub.add_parser("time")
    t.add_argument("log", type=Path)
    t.add_argument("--from", dest="revision", default="HEAD")
    t.add_argument("--rule", choices=sorted(RULES), default="alternate")
    t.add_argument("--insert", dest="place", choices=PLACES)
    t.add_argument("--apart", action="store_true")
    t.add_argument("parts", nargs="+", choices=PARTS)
    c = sub.add_parser("cost")
    c.add_argument("plain", type=Path)
    c.add_argument("apart", type=Path)
    c = sub.add_parser("needs")
    c.add_argument("plain", type=Path)
    c.add_argument("--from", dest="revision", default="HEAD")
    a = p.parse_args()
    try:
        match a.command:
            case "manifest":
                return manifest(a.revision)
            case "verify":
                return verify(a.revision)
            case "insert":
                return insertions(a.revision)
            case "cases":
                return cases()
            case "time":
                return timed(a.log, a.revision, a.rule, a.place, a.apart, a.parts)
            case "needs":
                return needs(a.revision, a.plain)
            case _:
                return cost(a.plain, a.apart)
    except NoVerdict as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
