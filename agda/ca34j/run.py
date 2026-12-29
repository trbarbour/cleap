#!/usr/bin/env python3
"""Step CA34J: an owner of one session, whose commands name the handle of the answer before, compiled. Commands that are repeated, late, too
early, for another desk or with another code are compared with a journal in Python, which knows which acts were accepted and takes each
reply from CA31J's account. What the owner costs on top of CA33J's session is counted and timed (doc/reports/REPORT-CA34J.md). Run by hand; the
study's check covers agda/clients/CA34J and agda/test/refused/CA34J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34j/run.py record'    the same, but write agda/ca34j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34j/run.py time'      write agda/ca34j/times.txt and raw.csv; needs an idle machine

The questions and their accounts are those of agda/ca33j/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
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
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca34j"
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


_spec = importlib.util.spec_from_file_location("ca33j_run", HERE / "ca33j" / "run.py")
assert _spec and _spec.loader
sessions = importlib.util.module_from_spec(_spec)
sys.modules["ca33j_run"] = sessions
_spec.loader.exec_module(sessions)

reply: Callable[[Question, int], str] = sessions.reply          # after so many units in all
short: Callable[[str], str] = sessions.short                    # the verdict or the bounds, and the units left
sums_of: Callable[[Question, list[int]], str] = sessions.sums_of
pairs: Callable[[], list[Pair]] = sessions.pairs


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Commands, and the journal of a desk

@dataclass(frozen=True)
class Open:
    code: tuple[int, ...]


@dataclass(frozen=True)
class Units:
    amount: int


@dataclass(frozen=True)
class Pause:
    pass


@dataclass(frozen=True)
class Close:
    pass


type Act = Open | Units | Pause | Close


@dataclass(frozen=True)
class Command:
    desk: int
    turn: int
    act: Act

    def numbers(self) -> list[int]:
        match self.act:
            case Open(code):
                rest = [0, len(code), *code]
            case Units(amount):
                rest = [1, amount]
            case Pause():
                rest = [2]
            case Close():
                rest = [3]
        return [self.desk, self.turn, *rest]


@dataclass
class Journal:
    """What a desk has accepted, and nothing else. Whether it is open or closed, and each reply, is read off that."""
    ask: Question
    desk: int
    accepted: list[Act] = field(default_factory=list)

    def total(self) -> int:
        return sum(act.amount for act in self.accepted if isinstance(act, Units))

    def closed(self) -> bool:
        return Close() in self.accepted

    def is_open(self) -> bool:
        return sum(isinstance(act, Open) for act in self.accepted) > self.accepted.count(Pause())

    def why_not(self, command: Command) -> str | None:
        if self.closed():
            return "over"
        if (command.desk, command.turn) != (self.desk, len(self.accepted)):
            return "not-current"
        match command.act:
            case Open(code):
                return "open-already" if self.is_open() else None if list(code) == self.ask.code() else "another-question"
            case Close():
                return None
            case Units() | Pause():
                return None if self.is_open() else "not-open"

    def serve(self, command: Command) -> str:
        if why := self.why_not(command):
            return f"refused {why}"
        self.accepted.append(command.act)
        turn = len(self.accepted)
        match command.act:
            case Open():
                return f"open {turn}"
            case Units():
                return f"{short(reply(self.ask, self.total()))} then {turn}"
            case Pause():
                return f"paused {turn}"
            case Close():
                return "closed"

    def end(self) -> str:
        return f"{len(self.accepted)} " + ("closed" if self.closed() else f"{'still open' if self.is_open() else 'waiting'} {reply(self.ask, self.total())}")

    def copy(self) -> "Journal":
        return Journal(self.ask, self.desk, [*self.accepted])


def answers(journal: Journal, commands: Sequence[Command]) -> tuple[list[str], str]:
    told = [journal.serve(command) for command in commands]
    return told, " ".join([*(f"{t} ;" for t in told), "|", journal.end()])


def listed(commands: Sequence[Command]) -> list[int]:
    numbers = [n for command in commands for n in command.numbers()]
    return [len(numbers), *numbers]


def request(engine: str, numbers: Sequence[int], code: Sequence[int]) -> str:
    return " ".join(map(str, [engine, *numbers, *code]))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca34j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca34j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = sessions.pieces.earlier.Program(root / "out" / "Main", root / "ca34j" / ".hpc")
    return made


def some_deliveries(rng: random.Random, desk: int, ask: Question, other: Question, most: int, begun: Sequence[Act] = ()) -> list[Command]:
    """Mostly the next right command. Then some are delivered again, at once or much later, or come too early or to the wrong desk."""
    own, foreign = tuple(ask.code()), tuple(other.code())
    sent: list[Command] = []
    journal = Journal(ask, desk, [*begun])
    for _ in range(rng.randrange(most)):
        turn = len(journal.accepted)
        roll = rng.random()
        if roll < .2 and sent:
            command = rng.choice(sent) if rng.random() < .5 else sent[-1]
        elif roll < .25:
            command = Command(desk + rng.randrange(1, 3), turn, Units(1))
        elif roll < .3:
            command = Command(desk, turn + rng.randrange(1, 3), Units(1))
        else:
            acts: list[Act] = [Units(rng.choice((0, 1, 1, 2, 3))), Pause(), Close(), Open(own), Open(foreign)]
            [act] = rng.choices(acts, (10, 3, .5, .5, .5) if journal.is_open() else (1, .5, .5, 8, 3))
            command = Command(desk, turn, act)
        sent.append(command)
        journal.serve(command)
    return sent


def compared(program: Program) -> list[str]:
    rng = random.Random(34)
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
            told, text = answers(journal := Journal(p.one, desk), commands)
            lines.append(request("r", [desk, *listed(commands)], p.one.code()))
            wants.append(text)
            deliveries += len(commands)
            used: set[Command] = set()
            failed: set[int] = set()
            for command, t in zip(commands, told, strict=True):
                seen["accepted"] += not t.startswith("refused")
                seen[t if t.startswith("refused") else ""] += 1
                seen["delivered again after it was accepted, all refused"] += command in used
                if command in used and not t.startswith("refused"):
                    fail(f"accepted twice: {command}")
                if t == "refused another-question":
                    failed.add(command.turn)
                elif t.startswith("open") and command.turn in failed:
                    seen["a wrong code, and then the right one with the same handle"] += 1
                if not t.startswith("refused"):
                    used.add(command)
            # Without the refused commands: the same answers to the others, and the same end
            left = [c for c, t in zip(commands, told, strict=True) if not t.startswith("refused")]
            lines.append(request("r", [desk, *listed(left)], p.one.code()))
            wants.append(" ".join([*(f"{t} ;" for t in told if not t.startswith("refused")), "|", journal.end()]))
    del seen[""]
    runs = len(lines)
    same(lines, wants)
    # An earlier owner that is used again: two journals from there on
    lines, wants, forks = [], [], 0
    for p in every_pair:
        first = [Command(5, 0, Open(tuple(p.one.code()))), *(Command(5, 1 + n, Units(rng.randrange(3))) for n in range(rng.randrange(3)))]
        start = Journal(p.one, 5)
        answers(start, first)
        left_side, right_side = (some_deliveries(rng, 5, p.one, p.other, 5, start.accepted) for _ in range(2))
        texts = [answers(start.copy(), side) for side in (left_side, right_side)]
        lines.append(request("f", [5, *listed(first), *listed(left_side), *listed(right_side)], p.one.code()))
        wants += [text for _, text in texts]
        forks += 1
        both = [{c.turn for c, t in zip(side, told, strict=True) if " then " in t} for side, (told, _) in zip((left_side, right_side), texts, strict=True)]
        seen["both sides of a fork accept a demand with the same handle"] += bool(both[0] & both[1])
    # Two lines for each request
    done = subprocess.run([str(program.path)], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True, cwd=program.path.parent)
    if [line.strip() for line in done.stdout.split("\n")[:-1]] != wants:
        fail("a fork goes otherwise than its two journals")
    if not all(seen.values()) or len(seen) != 9:
        fail(f"the cases are too weak: {seen}")
    code = every_pair[0].one.code()
    malformed = ["r", "r 0", "r 0 1", *(request("r", [0, len(ms), *ms], code) for ms in ([0], [0, 0], [0, 0, 1], [0, 0, 4], [0, 0, 0, 5, 1], [0, 0, 2, 0])), request("O", [3, 1], code), request("Z", [1, 1], code), request("f", [0, 0, 0], [])]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {runs} runs, half of them the other half without its refused commands, and {forks} earlier owners that are used twice. Each answer, how many commands were accepted, the end and the ticket's last reply",
            f"  in the first half: {deliveries} commands", *(f"  {what}: {seen[what]}" for what in sorted(seen)), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Thousands of demands, CA33J's question with a code of 2,316 numbers

WAYS: Final = ("G", "O", "D", "L", "E")
MANY: Final = (1024, 4096, 16384)


def cases() -> Iterator[tuple[str, str, str, str]]:
    ask: Question = sessions.pieces.Question(sessions.pieces.looking.full(8), 128, False)
    for many in MANY:
        replies, last = sums_of(ask, [1] * many).split(" | ")
        for way in WAYS:
            want = f"{replies} | still open {last}" if way == "G" else f"{replies} | {many if way == 'D' else 0} refused | still open {last}"
            yield f"{many} demands of 1", way, request(way, [1, many], ask.code()), want


COUNTED: Final = (("CA30J.Tied", "same'45'code"), ("CA34J.Owner", "serve"), ("CA31J.Batch", "short"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "bounds'45'in"))
EXPLAINED: Final = ("Ways: G CA33J's session without an owner, O the owner and each demand with the handle of the answer before it, D the same and each demand delivered twice, L the owner and all demands in a list first,",
                    "E as O, with a step that works out the units granted so far")


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps over two codes (CA30J.Tied.same-code), commands (CA34J.Owner.serve), demands met (CA31J.Batch.short), starts of the solver (CA15A.Solve.store), bounds of a piece that are added (CA28F.Inspect.bounds-in).",
             *EXPLAINED, "demands | way | same-code | serve | short | starts | bounds-in"]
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
        if [got.strip() for got in done.stdout.split("\n")[:-1]] != ([want] if line else []):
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
