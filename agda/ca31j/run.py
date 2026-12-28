#!/usr/bin/env python3
"""Step CA31J: many demands for units on one ticket of CA30J in a batch, with one comparison of the code, compiled. The reply
to each demand and the last one are compared with CA29J's account, which tries every row. What the program does is counted
and timed (doc/reports/REPORT-CA31J.md). Run by hand; the study's check covers agda/clients/CA31J and
agda/test/refused/CA31J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31j/run.py record'    the same, but write agda/ca31j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31j/run.py time'      write agda/ca31j/times.txt and raw.csv; needs an idle machine

The questions and their codes are those of agda/ca30j/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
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
from collections.abc import Iterator
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca31j"
ROUNDS: Final = 7
REPEATED: Final = 5
REFUSED: Final = "another question"

_spec = importlib.util.spec_from_file_location("ca30j_run", HERE / "ca30j" / "run.py")
assert _spec and _spec.loader
tied = importlib.util.module_from_spec(_spec)
sys.modules["ca30j_run"] = tied
_spec.loader.exec_module(tied)
asking, looking, earlier = tied.asking, tied.looking, tied.earlier
Question = tied.Question


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@lru_cache(maxsize=None)
def seen(ask: Question, units: int) -> tuple[str, object]:
    looked = looking.looked(ask.query, units, ask.wide)
    return asking.says(ask.target, looked), looked


def reply(ask: Question, units: int) -> str:
    """As agda/ca29j/run.py has it: the units are spent one by one until the verdict is known."""
    for used in range(units + 1):
        verdict, looked = seen(ask, used)
        if verdict in ("yes", "no") or used == units:
            return asking.Reply(verdict, units - used, looked).line()
    raise AssertionError


def short(line: str) -> str:
    """The verdict or the bounds, and the units left"""
    return " ".join(line.split()[:-3])


def run(ask: Question, units: list[int]) -> str:
    lines = [reply(ask, total) for total in accumulate(units)]
    return " ".join([*map(short, lines), "|", lines[-1] if lines else reply(ask, 0)])


def text(engine: str, units: list[int], one: Question, other: Question) -> str:
    code = one.code()
    return " ".join(map(str, [engine, len(units), *units, len(code), *code, *other.code()]))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca31j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca31j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca31j" / ".hpc")


def compared(program) -> list[str]:
    rng = random.Random(31)
    asked = [(p, [rng.choice((0, 0, 1, 1, 2, 3)) for _ in range(rng.randrange(7))]) for p in tied.pairs()]
    every = program.path.parent / "all.tix"
    same = [p.one.code() == p.other.code() for p, _ in asked]
    own = [run(p.other, units) for p, units in asked]
    from_first = [run(p.one, units) for p, units in asked]
    wants = {"q": [w if s else REFUSED for w, s in zip(own, same)], "c": [w if s else REFUSED for w, s in zip(own, same)], "u": own,
             "e": [w if s else f if not units else REFUSED for w, f, s, (_, units) in zip(own, from_first, same, asked)],
             "o": [run(p.other, [sum(units)]) if s else REFUSED for (p, units), s in zip(asked, same)]}
    for engine, want in wants.items():
        for (p, units), w, got in zip(asked, want, program.ask([text(engine, units, p.one, p.other) for p, units in asked], every), strict=True):
            if got != w:
                fail(f"{text(engine, units, p.one, p.other)}: the program prints {got}; expected {w}")
    crossed = sum(got != w for w, got, s in zip(own, program.ask([text("w", units, p.one, p.other) for p, units in asked], every), same) if not s)
    zeros = "0 0 0 0 0 0 0 0"
    if refused := [line for line in program.ask(["q", "q 0", "q 2 1", "q 1 1 9 0 0", f"q 1 1 8 2 {zeros[2:]} {zeros}", f"z 1 1 8 {zeros} {zeros}"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    decided = lambda line: [w in ("yes", "no") for w in line.split(" |")[0].split() if w in ("yes", "no")]
    counts = {"about one question": sum(same), "about two": sum(not s for s in same), "without a demand": sum(not units for _, units in asked), "with a demand of no unit": sum(0 in units for _, units in asked),
              "with two of them in a row": sum(any(a == b == 0 for a, b in zip(units, units[1:])) for _, units in asked), "one question, not decided at the end": sum(s and bool(units) and not decided(w) for s, w, (_, units) in zip(same, own, asked)),
              "one question, with demands after the end": sum(s and len(decided(w)) > 1 for s, w in zip(same, own)), "another code without a demand, refused by a batch only": sum(not s and not units for s, (_, units) in zip(same, asked))}
    if not (crossed and all(counts.values())):
        fail(f"the cases are too weak: {counts}, {crossed}")
    return [f"compared: {len(asked)} lists of up to 6 demands of 0 to 3 units: each reply and the last one, in a batch with short steps and with CA30J's, one by one with the code and without, and as one demand",
            *(f"  {what}: {n}" for what, n in counts.items()), f"noticed: the first question's reply goes on as the second question, other replies in {crossed} lists", "refused: 6 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

LISTS: Final[dict[str, list[int]]] = {"255 demands of 1": [1] * 255, "2 demands": [127, 128], "255 demands of 0, then 255": [0] * 255 + [255]}
ENGINES: Final = "qceuo"


def cases() -> Iterator[tuple[str, str, str, str, str]]:
    full = looking.full(8)
    for what, target in (("early, 1 row", 1), ("half way, 128 of 256", 128), ("late, 257 of 256", 257)):
        ask = Question(full, target, False)
        for units_are, units in LISTS.items():
            for engine in ENGINES:
                yield what, units_are, engine, text(engine, units, ask, ask), run(ask, [sum(units)] if engine == "o" else units)
    one, other = Question(full, 257, False), Question(full, 256, False)
    for engine in "qce":
        yield "another target in the code", "255 demands of 1", engine, text(engine, LISTS["255 demands of 1"], one, other), REFUSED


COUNTED: Final = (("CA30J.Tied", "same'45'code"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "bounds'45'in"), ("CA28F.Inspect", "widths"))


def counted(program) -> list[str]:
    lines = ["what one request enters for a full plan with 255 splits, whose code has 2,316 numbers: steps over two codes (CA30J.Tied.same-code), starts of the solver (CA15A.Solve.store), steps to the split that is opened",
             "(CA28F.Inspect.open-at), bounds of a piece that are added (its bounds-in), steps over the pieces for their rows (its widths). Engines: q batch with short steps, c batch with CA30J's steps, e one by one with the code,",
             "u one by one by CA29J without a ticket, o all in one demand", "target; demands; engine | same-code | starts | open-at | bounds-in | widths"]
    for target, units, engine, request, want in cases():
        answer, counts = program.work(request)
        if answer != want:
            fail(f"{target}, {units}, {engine}: {answer}; expected {want}")
        lines.append(f"{target}; {units}; {engine} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


HEADER: Final = ("target", "demands", "engine", "round", "milliseconds")


def saved(path: Path, raw: list[tuple[str, str, str, int, float]]) -> None:
    """Write the samples and read them again. Targets have commas, so the reader must see the quotes."""
    rows = [HEADER, *raw]
    with path.open("w", newline="") as file:
        csv.writer(file).writerows(rows)
    with path.open(newline="") as file:
        if (again := list(csv.reader(file))) != [[str(field) for field in row] for row in rows] or any(len(row) != len(HEADER) for row in again):
            fail(f"{path.name} has other samples than were written")


def timed(program) -> tuple[str, list[tuple[str, str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "-", "", "")]
    raw: list[tuple[str, str, str, int, float]] = []

    def once(request: str, want: str) -> float:
        requests = "\n".join([request] * REPEATED) if request else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if set(done.stdout.split("\n")[:-1]) != ({want} if request else set()):
            fail(f"{request}: {done.stdout[:2000]}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for target, units, engine, request, want in random.Random(number).sample(every, len(every)):
            taken = once(request, want)
            if number >= 0:
                raw.append((target, units, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "target; demands; engine | time | allocated | live"]
    for target, units, engine, request, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (target, units, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([request] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{target}; {units}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
            saved(STUDY / "raw.csv", raw)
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
