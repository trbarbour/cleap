#!/usr/bin/env python3
"""Step CA33J: demands made one at a time in a session that was opened with one comparison of codes, compiled. Each reply, the way a history
ends and the ticket's last reply are compared with CA31J's account, which opens the splits of a table one by one and has no state.
What thousands of demands cost, and how much is alive if they are made one by one or listed before, is counted and timed
(doc/reports/REPORT-CA33J.md). Run by hand; the study's check covers agda/clients/CA33J and agda/test/refused/CA33J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33j/run.py record'    the same, but write agda/ca33j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33j/run.py time'      write agda/ca33j/times.txt and raw.csv; needs an idle machine

The questions and their accounts are those of agda/ca32j/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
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
from dataclasses import dataclass
from itertools import accumulate, count
from pathlib import Path
from typing import Final, Literal, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca33j"
ROUNDS: Final = 7
REFUSED: Final = "another question"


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


_spec = importlib.util.spec_from_file_location("ca32j_run", HERE / "ca32j" / "run.py")
assert _spec and _spec.loader
pieces = importlib.util.module_from_spec(_spec)
sys.modules["ca32j_run"] = pieces
_spec.loader.exec_module(pieces)

reply: Callable[[Question, int], str] = pieces.batch.reply      # after so many units in all
short: Callable[[str], str] = pieces.batch.short                # the verdict or the bounds, and the units left
sums_of: Callable[[Question, list[int]], str] = pieces.large
pairs: Callable[[], list[Pair]] = pieces.tied.pairs


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Histories, and the account of what they print

@dataclass(frozen=True)
class Units:
    amount: int


@dataclass(frozen=True)
class PauseFor:
    code: tuple[int, ...]


type Move = Units | PauseFor
type Last = Literal["still open", "waiting", "closed"]


@dataclass(frozen=True)
class History:
    moves: tuple[Move, ...]
    last: Last

    def numbers(self) -> list[int]:
        found: list[int] = []
        for move in self.moves:
            match move:
                case Units(amount):
                    found += [0, amount]
                case PauseFor(code):
                    found += [2, len(code), *code]
        return found + {"still open": [], "waiting": [1], "closed": [3]}[self.last]

    def prefix(self, n: int) -> "History":
        return History(self.moves[:n], "still open") if n <= len(self.moves) else self


def replayed(ask: Question, h: History) -> tuple[list[str], str]:
    """The replies, and the end with the last reply of the ticket. `ask` is what the ticket was made for."""
    total, replies = 0, []
    for move in h.moves:
        match move:
            case Units(amount):
                total += amount
                replies.append(short(reply(ask, total)))
            case PauseFor(code):
                if list(code) != ask.code():
                    return replies, f"unopened {reply(ask, total)}"
    return replies, "closed" if h.last == "closed" else f"{h.last} {reply(ask, total)}"


def printed(replies: Sequence[str], end: str) -> str:
    return " ".join([*replies, "|", end])


def request(numbers: Sequence[int], engine: str, one: Question, other: Question) -> str:
    code = one.code()
    return " ".join(map(str, [engine, *numbers, len(code), *code, *other.code()]))


def of_history(h: History, one: Question, other: Question) -> str:
    return request([len(h.numbers()), *h.numbers()], "h", one, other)


def steadily(ask: Question, amount: int, most: int) -> tuple[list[str], str]:
    """A caller who closes when the reply is known"""
    replies: list[str] = []
    for n in range(1, most + 1):
        replies.append(short(reply(ask, amount * n)))
        if replies[-1].split()[0] in ("yes", "no"):
            return replies, "closed"
    return replies, f"still open {reply(ask, amount * most)}"


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca33j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca33j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = pieces.earlier.Program(root / "out" / "Main", root / "ca33j" / ".hpc")
    return made


def some_history(rng: random.Random, p: Pair, others: Sequence[Pair]) -> History:
    """Mostly the ticket's own code behind a pause, now and then that of any other question"""
    moves: list[Move] = []
    for _ in range(rng.randrange(9)):
        if rng.random() < .75:
            moves.append(Units(rng.choice((0, 0, 1, 1, 2, 3))))
        else:
            moves.append(PauseFor(tuple((p.one if rng.random() < .7 else rng.choice(others).other).code())))
    lasts: tuple[Last, ...] = ("still open", "waiting", "closed")
    return History(tuple(moves), rng.choice(lasts))


def compared(program: Program) -> list[str]:
    rng = random.Random(33)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: list[str]) -> None:
        for line, w, got in zip(requests, want, program.ask(requests, every), strict=True):
            if got.strip() != w:
                fail(f"{line}: the program prints {got}; expected {w}")

    every_pair = pairs()
    asked = [(p, some_history(rng, p, every_pair)) for p in every_pair for _ in range(3)]
    lines, wants = [], []
    for p, h in asked:
        opens = p.one.code() == p.other.code()
        whole, _ = replayed(p.one, h)
        for n in range(len(h.moves) + 2):                       # each prefix on its own, and at last the whole history
            part = h.prefix(n)
            replies, end = replayed(p.one, part)
            if whole[:len(replies)] != replies:
                fail(f"the account changes an earlier reply: {h}")
            lines.append(of_history(part, p.one, p.other))
            wants.append(printed(replies, end) if opens else REFUSED)
        units = [m.amount for m in h.moves if isinstance(m, Units)]
        replies, end = replayed(p.one, h)
        seen["histories that open"] += opens
        seen["refused at once"] += not opens
        seen["  without a demand"] += not opens and not units
        seen["  closed before the first demand"] += not opens and not h.moves and h.last == "closed"
        seen["opened and closed before the first demand"] += opens and not h.moves and h.last == "closed"
        seen["a pause, and then the same question"] += opens and any(isinstance(m, PauseFor) for m in h.moves) and not end.startswith("unopened")
        seen["a pause, and then another question, refused"] += opens and end.startswith("unopened")
        seen["  with demands behind it, which aren't granted"] += opens and end.startswith("unopened") and len(replies) < len(units)
        seen["demands behind a decisive reply"] += opens and sum(r.split()[0] in ("yes", "no") for r in replies) > 1
    same(lines, wants)
    steady = [(p, rng.choice((0, 1, 1, 2)), rng.randrange(9)) for p in pairs()]
    known = [steadily(p.one, k, n) for p, k, n in steady]
    same([request([k, n], "a", p.one, p.other) for p, k, n in steady], [printed(*w) if p.one.code() == p.other.code() else REFUSED for (p, *_), w in zip(steady, known, strict=True)])
    seen["callers who close when the reply is known"] = sum(end == "closed" for _, end in known)
    seen["  before their last demand"] = sum(end == "closed" and len(replies) < n for (_, _, n), (replies, end) in zip(steady, known, strict=True))
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    one = next(p.one for p in pairs())
    code = [len(one.code()), *one.code(), *one.code()]
    malformed = ["h", "h 0", "h 1 0", *(" ".join(map(str, ["h", len(ms), *ms, *code])) for ms in ([0], [3, 0, 1], [1, 3], [1, 0, 1], [2], [2, 5, 1], [4], [0, 1, 7])), " ".join(map(str, ["G", 3, 1, 0, *code])), " ".join(map(str, ["Z", 1, 1, 0, *code]))]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(asked)} histories of up to 8 demands of 0 to 3 units and pauses, and each prefix of them, {len(lines)} in all; {len(steady)} callers who look at each reply. Each reply, the end, and the ticket's last reply",
            *(f"  {what}: {n}" for what, n in seen.items()), f"refused: {len(malformed)} malformed requests, among them histories that go on behind a closing or a pause without an opening"]


# ---------------------------------------------------------------------------------------------------------------------
# Thousands of demands, for a full plan with 255 splits. Its code has 2,316 numbers.

PATTERNS: Final[dict[str, tuple[int, Callable[[int], int]]]] = {"one unit in each sixteenth": (2, lambda x: int(x % 16 == 15)), "of 1": (1, lambda x: 1), "of 0": (0, lambda x: 0)}
WAYS: Final = (("G", 1), ("L", 1), ("P", 16), ("B", 1), ("R", 1), ("S", 1))
MANY: Final = (1024, 4096, 16384)


def cases() -> Iterator[tuple[str, str, str, str]]:
    ask: Question = pieces.Question(pieces.looking.full(8), 128, False)
    known = next(k for k in count() if short(reply(ask, k)).split()[0] in ("yes", "no"))
    for name, (pattern, amount) in PATTERNS.items():
        for many in MANY:
            units = [amount(x) for x in range(many)]
            whole = sums_of(ask, units)
            replies, last = whole.split(" | ")
            decided = next((n + 1 for n, total in enumerate(accumulate(units)) if total >= known), None)
            for way, length in (*WAYS, *([("I", 1)] if many == 1024 else [])):
                if way == "S":
                    want = f"{sums_of(ask, units[:decided]).split(' | ')[0]} | closed" if decided else f"{replies} | still open {last}"
                elif way in "GLI":
                    want = f"{replies} | still open {last}"
                else:
                    want = whole
                yield f"{many} demands {name}", f"{way} {length}" if way == "P" else way, request([pattern, many, length - 1], way, ask, ask), want


COUNTED: Final = (("CA30J.Tied", "same'45'code"), ("CA31J.Batch", "short"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "bounds'45'in"))
EXPLAINED: Final = ("Ways: G each demand is made when the reply before it was used, L all demands are in a list first and are then demanded one at a time, P 16 this list in CA32J's pieces of 16,",
                    "B this list as CA31J's batch and its replies used as they come, R the same and all replies kept before the first one is used, S as G but closed when the reply is known, I as G with a pause and a new opening before each demand")


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps over two codes (CA30J.Tied.same-code), demands met (CA31J.Batch.short), starts of the solver (CA15A.Solve.store), steps to the split that is opened (CA28F.Inspect.open-at), bounds of a piece that are added (its bounds-in).",
             *EXPLAINED, "demands | way | same-code | short | starts | open-at | bounds-in"]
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
            fail(f"{line}: {done.stdout[:2000]}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for what, way, line, want in random.Random(number).sample(every, len(every)):
            taken = once(line, want)
            if number >= 0:
                raw.append((what, way, number, taken))
    lines = [f"milliseconds for one request in a new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up, the order mixed in each round; no run took longer than 600 s.",
             "Then bytes allocated, and the most live data that a collection saw in a separate run with a nursery of 64 kB (+RTS -A64k).", *EXPLAINED, "demands | way | time | allocated | live"]
    for what, way, line, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, way)]
        done = subprocess.run([str(program.path), "+RTS", "-A64k", "-t", "--machine-readable", "-RTS"], input=line, capture_output=True, text=True, check=True)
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
