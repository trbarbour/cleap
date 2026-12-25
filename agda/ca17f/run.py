#!/usr/bin/env python3
"""Step CA17F: how often a compiled client makes the search of ONE request (doc/reports/REPORT-CA17F.md). Run by hand; the
study's check covers agda/clients/CA17F and agda/test/refused/CA17F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca17f/run.py check <directory>'   every client in four builds; writes counts.csv,
                                                                                       sessions.csv and bytes.csv there; about 1 minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17f/run.py fault'               three faults that change no result; 4 minutes

Four builds of one program:

    written    -O0, for profiling. GHC leaves the emitted code as it is, so this is how often Agda's output says the search is made
    profiled   Agda's usual -O, for profiling, as agda/ca11j/engines.py uses it
    ticky      Agda's usual -O, with GHC's ticky counters, which leave the optimiser alone: how often the search is really made
    plain      Agda's usual -O and nothing else, for bytes allocated and for the nodes of the tree that are forced

What is counted is how often CA14G's transition `advance` is entered. What it should be comes from an account below that
shares no code with the search. Nothing is timed. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
BUILDS: Final = {"written": ["-O0", "-prof", "-fprof-auto-top"], "profiled": ["-prof", "-fprof-auto-top"], "ticky": ["-ticky"], "plain": []}
PLENTY: Final = 10 ** 12


def fail(message: str) -> NoReturn:
    sys.exit(f"ca17f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The clients, and how often each should make the search. The rules say what the emitted code does; CLASS explains them.

@dataclass(frozen=True)
class Client:
    form: str
    way: str
    part: str

    def code(self) -> str:
        return LETTER[self.form] + LETTER[self.way] + self.part[0]

    def __str__(self) -> str:
        return f"{self.form}.{self.way}-{self.part}"


LETTER: Final = {"Plain": "p", "Fixed": "f", "Boxed": "d", "Sealed": "s", "Handed": "h", "Twice": "t",
                 "Session": "q", "listed": "w", "passed": "n",
                 "match": "m", "named": "n", "local": "l", "inner": "i", "apart": "a"}
PARTS: Final = ("got", "rest", "both", "none")
CLIENTS: Final = [*(Client(f, w, p) for f in ("Plain", "Fixed", "Sealed") for w in ("match", "named", "local", "inner") for p in PARTS),
                  *(Client(f, "match", p) for f in ("Boxed", "Handed") for p in PARTS), Client("Handed", "local", "both"),
                  *(Client(f, "apart", "both") for f in ("Plain", "Fixed", "Boxed", "Sealed", "Handed")),
                  *(Client("Twice", "named", p) for p in PARTS)]


def searches(c: Client) -> dict[str, int]:
    """In each build, as seen with the study's pin. Another number in `written` means that Agda emits something else, and in the
    others that GHC merges something else."""
    if c.way == "match" and c.form in ("Plain", "Fixed", "Boxed"):
        # Agda unfolds the request until it sees the constructor, and copies it into each part: one search for the answers, and one each
        # for what is pending and what waits, if they are used.
        n = {"got": 1, "rest": 2, "both": 3, "none": 0}[c.part]
        return dict.fromkeys(("written", "profiled", "ticky"), n)
    if c.way in ("match", "named") and c.form != "Twice":
        return dict.fromkeys(("written", "profiled", "ticky"), 1)          # one value, one owner; made even if no part is used
    # The rest name the result and take its fields, so the request stands once for each part that is used.
    n = {"got": 1, "rest": 1, "both": 2, "none": 0}[c.part]
    merged = c.part == "both" and c.way in ("local", "inner")              # GHC sees both copies side by side and makes one of them
    return {"written": n, "profiled": 1 if merged and c.way == "local" and c.form != "Handed" else n, "ticky": 1 if merged else n}


# ---------------------------------------------------------------------------------------------------------------------
# The account of one request: rounds of a recursive walk over trees that are described here again

@dataclass(frozen=True)
class Choice:
    name: tuple[object, ...]
    left: Callable[[], "Tree"]
    right: Callable[[], "Tree"]


Tree = Choice | int | None           # a choice, an answer, a failure


def draw(m: int, i: tuple[object, ...], then: Callable[[int], Tree]) -> Tree:
    """A number up to m: m itself at the left, a smaller one at the right."""
    return then(0) if m == 0 else Choice(i, lambda: then(m), lambda: draw(m - 1, ("less", *i), then))


def member(kind: str, p: int, h: int) -> Tree:
    def bushy(h: int, i: tuple[object, ...]) -> Tree:
        return None if h == 0 else Choice(i, lambda: bushy(h - 1, (0, *i)), lambda: bushy(h - 1, (1, *i)))

    def hidden(p: int, i: tuple[object, ...]) -> Tree:
        return 0 if p == 0 else Choice(i, lambda: bushy(h, (0, *i)), lambda: hidden(p - 1, (1, *i)))

    def flood(p: int, i: tuple[object, ...]) -> Tree:
        return 1 if p == 0 else Choice(i, lambda: flood(p - 1, (0, *i)), lambda: flood(p - 1, (1, *i)))

    match kind:
        case "h":
            return hidden(p, ())
        case "f":
            return flood(p, ())
        case "t":
            # the generated program observes the shared bound twice, so its choices are met again and are then decided
            return draw(p, ("bound",), lambda _: draw(p, ("bound",), lambda bound: draw(bound, ("other",), lambda _: 1)))
    fail(f"no member {kind}")


@dataclass(frozen=True)
class Request:
    kind: str
    p: int
    h: int
    n: int
    k: int
    q: int

    def text(self, c: Client, bell: bool = False) -> str:
        return f"{c.code()}{self.kind.upper() if bell else self.kind} {self.p} {self.h} {self.n} {self.k} {self.q}"

    def __str__(self) -> str:
        return f"{self.kind} {self.p} {self.h} {self.n} {self.k} {self.q}"


@dataclass(frozen=True)
class Expected:
    transitions: int
    answers: int
    pending: int
    waiting: int

    def printed(self, part: str) -> str:
        return "".join(f"{n} " for n in {"got": [self.answers], "rest": [self.pending, self.waiting],
                                         "both": [self.answers, self.pending, self.waiting], "none": []}[part]) + "\n"


def account(r: Request) -> Expected:
    """In round 0 a choice below n others waits. Each later round goes one choice further below what waited. A choice that is
    decided already is a transition and costs nothing. A new round takes one unit of the quota and is no transition."""
    Past = dict[tuple[object, ...], bool]
    transitions = answers = spent = 0
    limit = r.n
    front: list[tuple[Past, Tree]] = [({}, member(r.kind, r.p, r.h))]        # the next one is the last
    waits: list[tuple[Past, Choice]] = []

    def sides(past: Past, node: Choice) -> list[tuple[Past, Tree]]:
        return [(past | {node.name: True}, node.right()), (past | {node.name: False}, node.left())]

    while answers < r.k and spent < r.q and (front or waits):
        spent += 1
        if not front:
            limit += 1
            front = [side for past, node in reversed(waits) for side in sides(past, node)]
            waits = []
            continue
        transitions += 1
        past, node = front.pop()
        if isinstance(node, Choice):
            if node.name in past:
                front.append((past, node.right() if past[node.name] else node.left()))
            elif len(past) == limit:
                waits.append((past, node))
            else:
                front += sides(past, node)
        elif node is not None:
            answers += 1
    return Expected(transitions, answers, len(front), len(waits))


# ---------------------------------------------------------------------------------------------------------------------
# Building and running

def build(root: Path, name: str) -> Path:
    out = root / name
    command = ["agda", "--compile", f"--compile-dir={out}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in BUILDS[name]), "Main.agda"]
    done = subprocess.run(command, cwd=root / name / "agda" / "ca17f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{name} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return out / "Main"


def build_all(copy: Path, names: list[str]) -> dict[str, Path]:
    """Each build has a copy of the sources, since they would share interface files. `copy` holds the sources."""
    root = copy.parent
    for name in names:
        shutil.copytree(copy, root / name / "agda")
    with ThreadPoolExecutor(4) as pool:
        return dict(zip(names, pool.map(lambda name: build(root, name), names)))


def sources(root: Path) -> Path:
    copy = root / "sources"
    for part in ("src", "clients", "ca17f"):
        shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "*.agdai", "recorded"))
    return copy


def run(program: Path, request: str, *options: str) -> subprocess.CompletedProcess[str]:
    done = subprocess.run([str(program), *(["+RTS", *options, "-RTS"] if options else [])], input=request, capture_output=True, text=True, timeout=60)
    if done.returncode != 0:
        fail(f"'{request}' failed: {done.stderr[-300:]}")
    return done


def entered(name: str, program: Path, request: str) -> tuple[str, int]:
    """What is printed, and how often `advance` is entered."""
    with tempfile.TemporaryDirectory() as scratch:
        if name == "ticky":
            printed = run(program, request, f"-r{scratch}/t").stdout
            table = Path(scratch, "t").read_text()
            found = [int(line.split()[0]) for line in table.splitlines() if re.search(r"advance_\d+", line)]
        else:
            printed = run(program, request, "-p", f"-po{scratch}/t").stdout
            table = Path(scratch, "t.prof").read_text()
            # Name, module, source, number, entries: one line for each place in the call tree.
            row = re.compile(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA14G\.Machine\s.*?\s\d+\s+(\d+)(?:\s+[\d.]+){4}\s*$")
            found = [int(m[1]) for line in table.split("COST CENTRE")[-1].splitlines() if (m := row.match(line))]
        return printed, sum(found)


def allocated(program: Path, request: str) -> int:
    found = re.search(r'"bytes allocated", "(\d+)"', run(program, request, "-t", "--machine-readable").stderr)
    return int(found[1]) if found else fail("no count of bytes")


def forced(program: Path, r: Request, c: Client) -> int:
    return int(run(program, r.text(c, bell=True)).stderr.split()[1])


def in_text(code: Path) -> dict[str, int]:
    """How often the search stands in the emitted Haskell of each client. Its requests and local names are followed."""
    bodies: dict[str, str] = {}
    for module in ("Requests", "Clients"):
        text = "\n".join(line for line in (code / "CA17F" / f"{module}.hs").read_text().splitlines() if not line.startswith("--"))
        for name, body in re.findall(r"^(du_\S+)(?: v\d+)*\s*\n?\s*= (.*?)(?=^\S)", text + "\nend", re.M | re.S):
            bodies[name] = body

    def count(name: str) -> int:
        if re.match(r"du_ask_\d+$", name):
            return 1
        return sum(map(count, re.findall(r"\b(du_(?:ask|plain|fixed|boxed|sealed|handed|twice|r)_\d+)", bodies[name])))

    found: dict[str, int] = {}
    # Agda writes the client's full name in a comment above its function.
    for name, function in re.findall(r"^-- CA17F\.Clients\.(\w+\.(?:match|named|local|inner|apart)-\w+)\n.*?^(du_\S+) ::", (code / "CA17F" / "Clients.hs").read_text(), re.M | re.S):
        found[name] = count(function)
    return found


# ---------------------------------------------------------------------------------------------------------------------
# The check

R = Request
WORK: Final = [
    (R("h", 8, 8, 9, 1, PLENTY), "the first answer, after 1,021 transitions among failing trees"),
    (R("h", 3, 40, 0, 1, 1000), "a cheap first answer beside trees of 2^40 leaves"),
    (R("t", 12, 0, 5, 9, PLENTY), "nine answers of the generated triangle"),
    (R("h", 2, 1, 0, 9, 4), "a stop at the boundary of a round"),
    (R("h", 2, 1, 0, 9, 5), "one transition later, which only opens the round"),
    (R("t", 12, 0, 5, 1, 0), "no transition allowed"),
    (R("t", 12, 0, 5, 0, 100), "no answer wanted")]
# Written by hand: transitions, answers, pending, waiting. The nodes of `hidden 2 1` are in CA17F.Controls.
BY_HAND: Final = {"h 2 1 0 9 4": Expected(3, 0, 0, 2), "h 2 1 0 9 5": Expected(3, 0, 4, 0), "h 2 1 0 1 9": Expected(7, 1, 0, 1),
                  "h 2 1 0 9 12": Expected(9, 1, 0, 0), "t 12 0 5 1 0": Expected(0, 0, 1, 0), "t 12 0 5 0 100": Expected(0, 0, 1, 0)}
# For bytes: correct in both forms, one search against two. All have hundreds of transitions, so that reading the request counts for little.
BYTES: Final = [R("h", 8, 8, 9, 1, 100000), R("h", 1, 12, 13, 1, 100000), R("h", 200, 0, 200, 1, 100000), R("h", 200, 0, 0, 1, 100000), R("f", 10, 0, 10, 2000, 100000),
                R("t", 40, 0, 41, 900, 100000), R("t", 96, 0, 97, 9000, 100000)]
ONCE: Final = Client("Plain", "named", "both")
TWICE: Final = Client("Plain", "apart", "both")


def counted(programs: dict[str, Path], c: Client, r: Request) -> tuple[str, dict[str, int]]:
    """What the client prints, and its counts in each build that is there."""
    prints: set[str] = set()
    counts: dict[str, int] = {}
    for name, program in programs.items():
        if name == "plain":
            prints.add(run(program, r.text(c)).stdout)
            counts["nodes"] = forced(program, r, c)
        else:
            printed, counts[name] = entered(name, program, r.text(c))
            prints.add(printed)
    if len(prints) != 1:
        fail(f"{c} on {r}: the builds print different results: {prints}")
    return prints.pop(), counts


def sessions(programs: dict[str, Path], file: Path) -> None:
    """m requests, each of 20 transitions and for more answers than there are. They stay in one round. With names in a `where`, as in
    CA14G.Demand.requests, each is searched for its answers, for the later answers and for the state that is left. After the last one
    there are no later answers."""
    rows = []
    for m in range(1, 9):
        r = R("h", 8, 8, 9, m, 20)
        done = [account(R("h", 8, 8, 9, PLENTY, 20 * i)) for i in range(m + 1)]
        want = {"listed": 3 * done[m].transitions - (done[m].transitions - done[m - 1].transitions), "passed": done[m].transitions}
        row: list[object] = [m, done[m].transitions]
        for way in ("passed", "listed"):
            for name in ("written", "ticky"):
                printed, count = entered(name, programs[name], r.text(Client("Session", way, "both")))
                if (printed, count) != (done[m].printed("both"), want[way]):
                    fail(f"{m} requests, {way}, {name}: {printed!r} and {count} transitions; expected {want[way]}")
                row.append(count)
        rows.append(row)
    with file.open("w", newline="") as out:
        table = csv.writer(out, lineterminator="\n")
        table.writerow(["requests", "transitions of one search each", *(f"{way}, {name}" for way in ("passed", "listed") for name in ("written", "ticky"))])
        table.writerows(rows)
    print(f"sessions: up to {len(rows)} requests; passed on, each is searched once; named in a `where`, {rows[-1][4]} transitions instead of {rows[-1][1]}")


def check(directory: Path) -> None:
    for by_hand, want in BY_HAND.items():
        kind, *numbers = by_hand.split()
        if (found := account(R(kind, *map(int, numbers)))) != want:
            fail(f"the account of {by_hand} is {found}, and by hand it is {want}")
    with tempfile.TemporaryDirectory() as scratch:
        programs = build_all(sources(Path(scratch)), list(BUILDS))
        text = in_text(programs["written"].parent / "MAlonzo" / "Code")
        rows = []
        jobs = [(c, r) for r, _ in WORK for c in CLIENTS]
        with ThreadPoolExecutor(4) as pool:
            for (c, r), (printed, counts) in zip(jobs, pool.map(lambda job: counted(programs, *job), jobs)):
                e = account(r)
                if printed != e.printed(c.part):
                    fail(f"{c} on {r} prints {printed!r}; expected {e.printed(c.part)!r}")
                for name, times in searches(c).items():
                    if counts[name] != times * e.transitions:
                        fail(f"{c} on {r}, {name}: {counts[name]} transitions; expected {times} times {e.transitions}")
                if not counts["written"] >= counts["profiled"] >= counts["ticky"]:
                    fail(f"{c} on {r}: the optimiser added work: {counts}")
                if counts["nodes"] != (e.transitions if searches(c)["ticky"] else 0):
                    fail(f"{c} on {r}: {counts['nodes']} nodes are forced; expected those of one search, {e.transitions}")
                rows.append([str(c), str(r), e.transitions, text[str(c)], *(counts[n] for n in ("written", "profiled", "ticky", "nodes"))])
        for c in CLIENTS:
            if text[str(c)] < searches(c)["written"]:
                fail(f"{c}: the search stands {text[str(c)]} times in the text and is made {searches(c)['written']} times")
        directory.mkdir(parents=True, exist_ok=True)
        with (directory / "counts.csv").open("w", newline="") as file:
            table = csv.writer(file, lineterminator="\n")
            table.writerow(["client", "request", "transitions of one search", "times in the text", *("written", "profiled", "ticky"), "nodes forced"])
            table.writerows(rows)
        print(f"counted: {len(CLIENTS)} clients on {len(WORK)} requests in 4 builds; every result, count and number of nodes is as expected")
        sessions(programs, directory / "sessions.csv")
        sizes(programs["plain"], directory / "bytes.csv")


def sizes(program: Path, file: Path) -> None:
    """Bytes for each transition of ONE search. What the program allocates when no transition is allowed is taken off."""
    rows = []
    for r in BYTES:
        rest = allocated(program, R(r.kind, r.p, r.h, r.n, r.k, 0).text(ONCE))
        n = account(r).transitions
        assert n > 0, "a request without work has no cost for each transition"
        rows.append((str(r), n, *(round((allocated(program, r.text(c)) - rest) / n) for c in (ONCE, TWICE))))
    with file.open("w", newline="") as out:
        table = csv.writer(out, lineterminator="\n")
        table.writerow(["request", "transitions of one search", "bytes for each, searched once", "bytes for each, searched twice"])
        table.writerows(rows)
    most, least = max(rows, key=lambda row: row[2]), min(rows, key=lambda row: row[3])
    if most[2] <= least[3]:
        fail(f"a limit between {most[2]} and {least[3]} bytes would tell them apart; the report says that none does")
    print(f"bytes: one search of '{most[0]}' costs {most[2]} for each transition, two of '{least[0]}' cost {least[3]}; so no limit tells one from two")


# ---------------------------------------------------------------------------------------------------------------------
# Faults

SEALED: Final = "  sealed : {A : Set} → (k q : Nat) → Search A → Reply A\n  sealed k q s = paused (ask by-one k q s)\n"
PER_PART: Final = "(onto (latest (now′ (ask by-one k q s))) []) (rest (paused (ask by-one k q s)))"
FAULTS: Final = [
    ("`sealed` isn't opaque", Client("Sealed", "match", "both"),
     lambda t: t.replace(SEALED, "").replace("\nopaque\n", "\n" + SEALED.replace("\n  ", "\n")[2:] + "\nopaque\n")),
    ("`handed` searches for each part", Client("Handed", "match", "both"),
     lambda t: re.sub(r"  handed \{A\} \{B\} k q s use.*?\n\n", lambda _: f"  handed k q s use = use {PER_PART}\n\n", t, flags=re.S)),
    ("a client of `handed` asks again for the second part", Client("Handed", "match", "both"),
     lambda t: t.replace("match-both k q s = handed k q s of-both", "match-both k q s = handed k q s λ vs _ → handed k q s λ _ r → of-both vs r"))]


def fault() -> None:
    """Each fault leaves every result as it was, so only a count can see it. The proofs of CA17F.Same don't."""
    r = WORK[0][0]
    n = account(r).transitions
    for name, c, change in FAULTS:
        with tempfile.TemporaryDirectory() as scratch:
            copy = sources(Path(scratch))
            changed = 0
            for file in (copy / "clients" / "CA17F" / module for module in ("Requests.agda", "Clients.agda")):
                old = file.read_text()
                if (new := change(old)) != old:
                    file.write_text(new)
                    changed += 1
            if changed != 1:
                fail(f"the fault was not put in: {name}")
            if c.form != "Sealed":
                shutil.copy(HERE / "cleap-agda.agda-lib", copy)
                proofs = subprocess.run(["agda", "clients/CA17F/Same.agda"], cwd=copy, capture_output=True, text=True)
                if proofs.returncode != 0:
                    fail(f"{name}: the proofs were expected to hold: {proofs.stdout[-600:]}")
            programs = build_all(copy, ["written", "ticky", "plain"])
            printed, counts = counted(programs, c, r)
            if printed != account(r).printed(c.part) or counts["nodes"] != n:
                fail(f"{name}: the result or the nodes changed, so this is another fault")
            if not counts["written"] > n:
                fail(f"not noticed: {name}: {counts}")
            print(f"{name}: {c} prints the same and forces the same {n} nodes{', and the proofs hold' if c.form != 'Sealed' else ''}; "
                  f"it makes {counts['written']} transitions as written, which is noticed, and {counts['ticky']} optimised", flush=True)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["check", directory]:
            check(Path(directory).resolve())
        case ["fault"]:
            fault()
        case _:
            sys.exit(__doc__)
