#!/usr/bin/env python3
"""Step CA32J: CA31J's batch of demands in pieces, whose replies are used and let go, compiled. Each reply, the units
left and the last ticket's reply are compared with CA30J's account, which opens the splits of a table one by one and has no
state. What the program does with thousands of demands is counted and timed (doc/reports/REPORT-CA32J.md). Run by hand;
the study's check covers agda/clients/CA32J and agda/test/refused/CA32J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32j/run.py record'    the same, but write agda/ca32j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32j/run.py time'      write agda/ca32j/times.txt and raw.csv; needs an idle machine

The questions and their accounts are those of agda/ca31j/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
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
from itertools import accumulate
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca32j"
ROUNDS: Final = 7
REFUSED: Final = "another question"

_spec = importlib.util.spec_from_file_location("ca31j_run", HERE / "ca31j" / "run.py")
assert _spec and _spec.loader
batch = importlib.util.module_from_spec(_spec)
sys.modules["ca31j_run"] = batch
_spec.loader.exec_module(batch)
tied, looking, earlier, Question = batch.tied, batch.looking, batch.earlier, batch.Question


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

def small(ask: Question, units: list[int]) -> str:
    """Each reply and the last one, as CA31J's account has them"""
    return batch.run(ask, units)


def large(ask: Question, units: list[int]) -> str:
    """The sums over all replies. After the first decisive total nothing changes but the units left."""
    end, line = None, ""
    yes = no = lower = upper = left = 0
    for total in accumulate(units):
        if end is None:
            line = batch.reply(ask, total)
            verdict = batch.short(line).split()
            if verdict[0] in ("yes", "no"):
                end, state = total - int(verdict[-1]), line.split()[-3:]
        if end is not None:
            line = " ".join([verdict[0], str(total - end), *state])
            yes, no, left = yes + (verdict[0] == "yes"), no + (verdict[0] == "no"), left + total - end
        else:
            a, b = map(int, re.findall(r"\d+", " ".join(verdict[:-1])))
            lower, upper, left = lower + a, upper + b, left + int(verdict[-1])
    return f"{yes} {no} {lower} {upper} {left} | {line or batch.reply(ask, 0)}"


def text(engine: str, length: int, stop: int, units: list[int], one: Question, other: Question) -> str:
    """Pieces of at most `length` demands; `stop` of them are taken by the engines that stop."""
    code = one.code()
    return " ".join(map(str, [engine, length - 1, stop, len(units), *units, len(code), *code, *other.code()]))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca32j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca32j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca32j" / ".hpc")


def compared(program) -> list[str]:
    rng = random.Random(32)
    asked = [(p, [rng.choice((0, 0, 1, 1, 2, 3)) for _ in range(rng.randrange(9))], rng.choice((1, 2, 3)), rng.randrange(4)) for p in tied.pairs()]
    every = program.path.parent / "all.tix"
    same = [p.one.code() == p.other.code() for p, *_ in asked]
    whole = [small(p.other, units) for p, units, *_ in asked]
    front = [small(p.other, units[:length * stop]) for p, units, length, stop in asked]
    wants = {**dict.fromkeys("prbg", [w if s else REFUSED for w, s in zip(whole, same)]), "s": [w if s else REFUSED for w, s in zip(front, same)],
             "i": [w if s else small(p.one, []) if not units else REFUSED for w, s, (p, units, *_) in zip(whole, same, asked)],
             **dict.fromkeys("PRBG", [large(p.other, units) if s else REFUSED for s, (p, units, *_) in zip(same, asked)])}
    for engine, want in wants.items():
        requests = [text(engine, length, stop, units, p.one, p.other) for p, units, length, stop in asked]
        for request, w, got in zip(requests, want, program.ask(requests, every), strict=True):
            if got != w:
                fail(f"{request}: the program prints {got}; expected {w}")
    lost = sum(got != w for w, got, s in zip(whole, program.ask([text("w", length, stop, units, p.one, p.other) for p, units, length, stop in asked], every), same) if s)
    zeros = "0 0 0 0 0 0 0 0"
    if refused := [line for line in program.ask(["p", "p 0", "p 0 0 2 1", "p 0 0 1 1 9 0 0", f"p 0 0 1 1 8 2 {zeros[2:]} {zeros}", f"z 0 0 1 1 8 {zeros} {zeros}"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    decided = lambda line: [w in ("yes", "no") for w in line.split(" |")[0].split()].count(True)
    counts = {"about one question": sum(same), "about two": sum(not s for s in same), "without a demand": sum(not units for _, units, *_ in asked), "another code without a demand, refused before the first piece, and let through if each piece is checked": sum(not s and not a[1] for s, a in zip(same, asked)),
              "one question, more than one piece": sum(s and len(units) > length for s, (_, units, length, _) in zip(same, asked)), "one question, a piece with no unit at all": sum(s and any(not any(units[x:x + length]) for x in range(0, len(units), length)) for s, (_, units, length, _) in zip(same, asked)),
              "one question, stopped before the last demand": sum(s and length * stop < len(units) for s, (_, units, length, stop) in zip(same, asked)), "one question, stopped behind a decisive reply with demands to come": sum(s and length * stop < len(units) and decided(f) > 0 for s, f, (_, units, length, stop) in zip(same, front, asked)),
              "one question, decided on the way": sum(s and decided(w) > 1 for s, w in zip(same, whole))}
    if not (lost and all(counts.values())):
        fail(f"the cases are too weak: {counts}, {lost}")
    return [f"compared: {len(asked)} lists of up to 8 demands of 0 to 3 units, in pieces of 1 to 3: each reply and the last one, or sums over the replies; in pieces, in one batch, kept and then used, a code check for each piece, stopped, and stopped and gone on",
            *(f"  {what}: {n}" for what, n in counts.items()), f"noticed: after a stop, gone on from the ticket of the start, other replies in {lost} lists", "refused: 6 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Thousands of demands, for a full plan with 255 splits. Its code has 2,316 numbers.

MANY: Final = 4096
LISTS: Final[dict[str, list[int]]] = {f"{MANY} demands, one unit in each sixteenth": [int(x % 16 == 15) for x in range(MANY)], f"{MANY} demands of 1": [1] * MANY, f"{MANY} demands of 0": [0] * MANY}
WAYS: Final = (("P", 16), ("P", 256), ("G", 256), ("I", 16), ("I", 256), ("B", MANY), ("R", MANY), ("S", 16), ("S", 256))


def cases() -> Iterator[tuple[str, str, str, str]]:
    full = looking.full(8)
    for what, target in (("half way, 128 of 256", 128), ("late, 257 of 256", 257)):
        ask = Question(full, target, False)
        for units_are, units in LISTS.items():
            want = large(ask, units)
            for engine, length in WAYS:
                if engine == "S":
                    yield f"{what}; {units_are}", f"{engine} {length}", text(engine, length, 1, units, ask, ask), large(ask, units[:length])
                else:
                    yield f"{what}; {units_are}", f"{engine} {length}", text(engine, length, MANY // length // 2, units, ask, ask), want


COUNTED: Final = (("CA32J.Pieces", "fill"), ("CA30J.Tied", "same'45'code"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "bounds'45'in"))


def counted(program) -> list[str]:
    lines = ["what one request enters: demands put into pieces (CA32J.Pieces.fill), steps over two codes (CA30J.Tied.same-code), starts of the solver (CA15A.Solve.store), steps to the split that is opened (CA28F.Inspect.open-at), bounds of a piece that are added (its bounds-in).",
             "Ways, with the length of a piece: P in pieces, G in pieces with a stop half way, I each piece with a code check, B one batch used as it comes, R one batch kept and then used, S in pieces, stopped after the first one", "target; demands | way | fill | same-code | starts | open-at | bounds-in"]
    for what, way, request, want in cases():
        answer, counts = program.work(request)
        if answer != want:
            fail(f"{what}, {way}: {answer}; expected {want}")
        lines.append(f"{what} | {way} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


HEADER: Final = ("case", "way", "round", "milliseconds")


def saved(path: Path, raw: list[tuple[str, str, int, float]]) -> None:
    """Write the samples and read them again. Targets have commas, so the reader must see the quotes."""
    rows = [HEADER, *raw]
    with path.open("w", newline="") as file:
        csv.writer(file).writerows(rows)
    with path.open(newline="") as file:
        if (again := list(csv.reader(file))) != [[str(field) for field in row] for row in rows] or any(len(row) != len(HEADER) for row in again):
            fail(f"{path.name} has other samples than were written")


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(request: str, want: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=request, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.split("\n")[:-1] != ([want] if request else []):
            fail(f"{request}: {done.stdout[:2000]}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for what, way, request, want in random.Random(number).sample(every, len(every)):
            taken = once(request, want)
            if number >= 0:
                raw.append((what, way, number, taken))
    lines = [f"milliseconds for one request in a new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw in a separate run with a nursery of 64 kB (+RTS -A64k). Ways as in recorded.txt", "target; demands | way | time | allocated | live"]
    for what, way, request, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, way)]
        done = subprocess.run([str(program.path), "+RTS", "-A64k", "-t", "--machine-readable", "-RTS"], input=request, capture_output=True, text=True, check=True)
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
