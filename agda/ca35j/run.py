#!/usr/bin/env python3
"""Step CA35J: CA34J's owner with one kept answer, compiled. Commands that are repeated at once or later, changed, too early, for another desk
or with another code are compared with a journal in Python. That journal is CA34J's: it knows which acts were accepted, keeps no answer, and
works out again what the last act was told. What the kept answer costs is counted, timed and weighed (doc/reports/REPORT-CA35J.md). Run by hand;
the study's check covers agda/clients/CA35J and agda/test/refused/CA35J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35j/run.py record'    the same, but write agda/ca35j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35j/run.py time'      write agda/ca35j/times.txt and raw.csv; needs an idle machine

The questions and their accounts are those of agda/ca34j/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca35j"
ROUNDS: Final = 7


# What this account uses of the earlier ones, and its types. They load each other by their paths, so mypy can't see them there.

class Question(Protocol):
    def code(self) -> list[int]: ...


class Pair(Protocol):
    one: Question
    other: Question


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Command(Protocol):
    desk: int
    turn: int
    act: object


class Journal(Protocol):
    ask: Question
    desk: int
    accepted: list[object]

    def total(self) -> int: ...
    def is_open(self) -> bool: ...
    def why_not(self, command: Command) -> str | None: ...
    def serve(self, command: Command) -> str: ...
    def end(self) -> str: ...


_spec = importlib.util.spec_from_file_location("ca34j_run", HERE / "ca34j" / "run.py")
assert _spec and _spec.loader
owners = importlib.util.module_from_spec(_spec)
sys.modules["ca34j_run"] = owners
_spec.loader.exec_module(owners)

pairs: Callable[[], list[Pair]] = owners.pairs
sums_of: Callable[[Question, list[int]], str] = owners.sums_of
listed: Callable[[Sequence[Command]], list[int]] = owners.listed
request: Callable[[str, Sequence[int], Sequence[int]], str] = owners.request
journal_of: Callable[[Question, int, list[object]], Journal] = owners.Journal
command_of: Callable[[int, int, object], Command] = owners.Command
opening: Callable[[tuple[int, ...]], object] = owners.Open
units: Callable[[int], object] = owners.Units
pause: Final[object] = owners.Pause()
close: Final[object] = owners.Close()


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What a command is told, read off the accepted acts. No answer is kept here: the last one is worked out again from the acts before it.

def told_by(journal: Journal, command: Command) -> str:
    before = len(journal.accepted) - 1
    if before >= 0 and (command.desk, command.turn, command.act) == (journal.desk, before, journal.accepted[-1]):
        return "again " + journal_of(journal.ask, journal.desk, journal.accepted[:-1]).serve(command)
    return journal.serve(command)


def answers(journal: Journal, commands: Sequence[Command]) -> tuple[list[str], str]:
    told = [told_by(journal, command) for command in commands]
    return told, " ".join([*(f"{t} ;" for t in told), "|", journal.end()])


def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca35j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca35j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = owners.sessions.pieces.earlier.Program(root / "out" / "Main", root / "ca35j" / ".hpc")
    return made


def some_deliveries(rng: random.Random, desk: int, ask: Question, other: Question, most: int, begun: Sequence[object] = ()) -> list[Command]:
    """Mostly the next right command. Then some again, at once or later, some with the old handle and another act, too early, or for another desk."""
    own, foreign = tuple(ask.code()), tuple(other.code())
    sent: list[Command] = []
    journal = journal_of(ask, desk, [*begun])
    for _ in range(rng.randrange(most)):
        turn = len(journal.accepted)
        acts = [units(rng.choice((0, 1, 1, 2, 3))), pause, close, opening(own), opening(foreign)]
        roll = rng.random()
        if roll < .3 and turn:
            command = command_of(desk, turn - 1, journal.accepted[-1])
        elif roll < .4 and turn:
            command = command_of(desk, turn - 1, rng.choice(acts))
        elif roll < .5 and turn > 1:
            old = rng.randrange(turn - 1)
            command = command_of(desk, old, journal.accepted[old])
        elif roll < .55:
            command = command_of(desk + rng.randrange(1, 3), turn - rng.randrange(2) if turn else 0, journal.accepted[-1] if turn else units(1))
        elif roll < .6:
            command = command_of(desk, turn + rng.randrange(1, 3), units(1))
        else:
            command = command_of(desk, turn, rng.choices(acts, (10, 3, .5, .5, .5) if journal.is_open() else (1, .5, .5, 8, 3))[0])
        sent.append(command)
        told_by(journal, command)
    return sent


KINDS: Final = {"Open": "an opening", "Units": "a demand", "Pause": "a pause", "Close": "a closing"}


def compared(program: Program) -> list[str]:
    rng = random.Random(35)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: list[str]) -> None:
        got = program.ask(requests, every)
        if len(got) != len(want):
            fail(f"{len(got)} lines for {len(want)}")
        for g, w in zip(got, want, strict=True):
            if g.strip() != w:
                fail(f"the program prints {g}; expected {w}")

    lines: list[str] = []
    wants: list[str] = []
    every_pair = pairs()
    deliveries = 0
    for p in every_pair:
        for _ in range(3):
            desk = rng.randrange(3)
            commands = some_deliveries(rng, desk, p.one, p.other, 14)
            told, text = answers(journal := journal_of(p.one, desk, []), commands)
            lines.append(request("r", [desk, *listed(commands)], p.one.code()))
            wants.append(text)
            deliveries += len(commands)
            taken: list[Command] = []
            refused_since = False
            for command, t in zip(commands, told, strict=True):
                last = taken[-1] if taken else None
                if t.startswith("refused"):
                    seen["refused"] += 1
                    seen["the old handle with another act, refused"] += bool(last) and command.turn == len(taken) - 1 and command.desk == desk
                    seen["an older command again, refused"] += command in taken[:-1]
                    if command == last:
                        fail(f"the last command isn't recovered: {command}")
                    refused_since = True
                elif t.startswith("again"):
                    seen[f"the answer again: {KINDS[type(command.act).__name__]}"] += 1
                    seen["the answer again after a refusal in between"] += refused_since
                    if command != last:
                        fail(f"an answer again for {command} after {last}")
                else:
                    seen["accepted"] += 1
                    taken.append(command)
                    refused_since = False
            # The accepted commands alone: the same answers, and the same end
            lines.append(request("r", [desk, *listed(taken)], p.one.code()))
            wants.append(" ".join([*(f"{t} ;" for t in told if not t.startswith(("refused", "again"))), "|", journal.end()]))
    runs = len(lines)
    same(lines, wants)
    # An earlier keeper that is used again: two journals from there on
    lines, wants, forks = [], [], 0
    for p in every_pair:
        first = [command_of(5, 0, opening(tuple(p.one.code()))), *(command_of(5, 1 + n, units(rng.randrange(3))) for n in range(rng.randrange(3)))]
        start = journal_of(p.one, 5, [])
        answers(start, first)
        left, right = (some_deliveries(rng, 5, p.one, p.other, 5, start.accepted) for _ in range(2))
        # What one side was accepted for comes to the other side too
        right = [*right, *left[:1]]
        texts = [answers(journal_of(p.one, 5, [*start.accepted]), side) for side in (left, right)]
        lines.append(request("f", [5, *listed(first), *listed(left), *listed(right)], p.one.code()))
        wants += [text for _, text in texts]
        forks += 1
    # Two lines for each request
    done = subprocess.run([str(program.path)], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True, cwd=program.path.parent)
    if [line.strip() for line in done.stdout.split("\n")[:-1]] != wants:
        fail("a fork goes otherwise than its two journals")
    if not all(seen.values()) or len(seen) != 9:
        fail(f"the cases are too weak: {seen}")
    code = every_pair[0].one.code()
    malformed = ["r", "r 0", "r 0 1", *(request("r", [0, len(ms), *ms], code) for ms in ([0], [0, 0], [0, 0, 1], [0, 0, 4], [0, 0, 0, 5, 1], [0, 0, 2, 0])),
                 request("K", [3, 1], code), request("Z", [1, 1], code), request("f", [0, 0, 0], []), request("M", [1, 4, 1], code)]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {runs} runs, half of them only the accepted commands of the other half, and {forks} earlier keepers that are used twice. Each answer, how many commands were accepted, the end and the ticket's last reply",
            f"  in the first half: {deliveries} commands", *(f"  {what}: {seen[what]}" for what in sorted(seen)), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Thousands of demands, CA33J's question with a code of 2,316 numbers

WAYS: Final = ("E", "K", "R", "A")
MANY: Final = (1024, 4096, 16384)
LAST: Final = ("the opening", "a demand", "a pause", "a closing")
DESKS: Final = (16, 64)


def big() -> Question:
    ask: Question = owners.sessions.pieces.Question(owners.sessions.pieces.looking.full(8), 128, False)
    return ask


def cases() -> Iterator[tuple[str, str, str, str]]:
    ask = big()
    for many in MANY:
        replies, last = sums_of(ask, [1] * many).split(" | ")
        for way in WAYS:
            yield f"{many} demands of 1", way, request(way, [1, many], ask.code()), (f"{many + 1} answers kept | " if way == "A" else "") + f"{replies} | 0 refused | still open {last}"


def desks() -> Iterator[tuple[int, int, bool, str, str]]:
    """Many desks at once, whose last accepted command is a certain one, with its answer and without"""
    code = big().code()
    for many in DESKS:
        for act in range(len(LAST)):
            for keep in (False, True):
                turns = 1 if act == 0 else 2
                serials = many * {0: 1, 1: 3, 2: 3, 3: 2}[act]
                every = 32 * sum(turns + d for d in range(many))
                yield many, act, keep, request("M", [many, act, int(keep)], code), f"{serials} {every} {many if keep else 0} kept"


COUNTED: Final = (("CA30J.Tied", "same'45'code"), ("CA35J.Recovery", "recover"), ("CA34J.Owner", "serve"), ("CA35J.Recovery", "same'45'act"), ("CA31J.Batch", "short"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "bounds'45'in"))
EXPLAINED: Final = ("Ways: E CA34J's owner, K the owner with one kept answer, R the same and each first answer gets lost, so that each command comes twice, A as K and a list of all answers besides.",
                    "In all of them the step works out the units granted so far.")


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps over two codes (CA30J.Tied.same-code), commands to the keeper (CA35J.Recovery.recover) and to the owner in it (CA34J.Owner.serve), acts compared (CA35J.Recovery.same-act), demands met (CA31J.Batch.short), starts of the solver (CA15A.Solve.store), bounds of a piece that are added (CA28F.Inspect.bounds-in).",
             *EXPLAINED, "demands | way | same-code | recover | serve | same-act | short | starts | bounds-in"]
    for what, way, line, want in cases():
        if not what.startswith(str(MANY[-1])):
            answer, counts = program.work(line)
            if answer.strip() != want:
                fail(f"{what}, {way}: {answer}; expected {want}")
            lines.append(f"{what} | {way} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


HEADER: Final = ("case", "way", "round", "milliseconds")


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(line: str, want: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=line, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.strip() != want:
            fail(f"{line[:200]}: {done.stdout[:2000]}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for what, way, line, want in random.Random(number).sample(every, len(every)):
            taken = once(line, want)
            if number >= 0:
                raw.append((what, way, number, taken))
    lines = [f"milliseconds for one request in a new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up, the order mixed in each round; no run took longer than 600 s.",
             "Then bytes allocated, and the most live data that a collection saw in a separate run where every collection is a complete one, after each 64 kB (+RTS -A64k -G1).", *EXPLAINED, "demands | way | time | allocated | live"]
    for what, way, line, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, way)]
        done = subprocess.run([str(program.path), "+RTS", "-A64k", "-G1", "-t", "--machine-readable", "-RTS"], input=line, capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{what} | {way} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
    lines += ["", "Bytes for one kept answer: many desks are held at once, each with its own copy of the code. Most live data as above, with the last answer of each desk forgotten and kept,",
              "and the difference for one desk. The list of desks is gone through 32 times at the end, so there are complete collections while all of it is there.", "desks | last command | forgotten | kept | bytes for one"]
    found: dict[tuple[int, int, bool], int] = {}
    for many, act, keep, line, want in desks():
        done = subprocess.run([str(program.path), "+RTS", "-A64k", "-G1", "-t", "--machine-readable", "-RTS"], input=line, capture_output=True, text=True, check=True)
        if done.stdout.strip() != want:
            fail(f"{many} desks: {done.stdout}; expected {want}")
        found[many, act, keep] = int(dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))["max_bytes_used"])
    for many in DESKS:
        for act, name in enumerate(LAST):
            without, kept = found[many, act, False], found[many, act, True]
            lines.append(f"{many} | {name} | {without} | {kept} | {(kept - without) / many:.0f}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            shown, raw = timed(program)
            shown = f"processors {os.cpu_count()}, load before {load:.2f}\n{shown}"
            (STUDY / "times.txt").write_text(shown)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([HEADER, *raw])
            print(shown, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
