#!/usr/bin/env python3
"""Step CA29J: does a stopped search have at least t winners, compiled. What is printed is compared with an account that tries
every row and shares no code with the program, and what the program does is counted and timed (doc/reports/REPORT-CA29J.md).
Run by hand; the study's check covers agda/clients/CA29J and agda/test/refused/CA29J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29j/run.py record'    the same, but write agda/ca29j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29j/run.py time'      write agda/ca29j/times.txt and raw.csv; needs an idle machine

The requests, the plans and the reader of GHC's counts are those of agda/ca23f/run.py, and the account of the pieces that of
agda/ca28f/run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca29j"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca28f_run", HERE / "ca28f" / "run.py")
assert _spec and _spec.loader
looking = importlib.util.module_from_spec(_spec)
sys.modules["ca28f_run"] = looking
_spec.loader.exec_module(looking)
earlier = looking.earlier
Query = earlier.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account: the bounds after 0, 1, 2 ... units, each found from the plan anew, and the first of them that decide.

@dataclass(frozen=True)
class Reply:
    verdict: str
    left: int
    seen: "looking.Seen"

    def line(self) -> str:
        blocks = sum(isinstance(x, looking.Counted) for x in self.seen.pieces)
        return f"{self.verdict} {self.left} {'cut' if self.seen.cut else 'exhausted'} {blocks} {len(self.seen.pieces) - blocks}"


def says(target: int, seen: "looking.Seen") -> str:
    least, most = seen.bounds()
    return "yes" if least >= target else "no" if most < target else f"{least} {most}"


def reply(q: Query, target: int, units: int, wide: bool) -> Reply:
    for used in range(units + 1):
        seen = looking.looked(q, used, wide)
        if (verdict := says(target, seen)) in ("yes", "no") or used == units:
            return Reply(verdict, units - used, seen)
    raise AssertionError


def every_unit(q: Query, target: int, units: int) -> str:
    seen = looking.looked(q, units, False)
    return Reply(says(target, seen), seen.unused, seen).line()


@dataclass(frozen=True)
class Question:
    query: Query
    target: int
    first: int
    then: int

    def text(self, engine: str) -> str:
        letter, numbers = self.query.text(engine).split(" ", 1)
        return f"{letter} {self.target} {self.first} {self.then} {numbers}"


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca29j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca29j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca29j" / ".hpc")


def questions() -> list[Question]:
    rng = random.Random(29)
    plans = [*islice(earlier.small(random.Random(29)), 0, None, 7), *islice(looking.larger(random.Random(29)), 0, None, 2)]
    asked = []
    for n, q in enumerate(plans):
        true, rows = earlier.final(q), 2 ** len(set(q.keys) - {k for k, _ in q.given})
        target = (0, true, true + 1, rows, rng.randrange(rows + 2), rng.randrange(rows + 2))[n % 6]
        asked.append(Question(q, target, rng.randrange(4), rng.randrange(5)))
    return asked


def compared(program) -> list[str]:
    asked = questions()
    every = program.path.parent / "all.tix"
    left, wide = ([reply(a.query, a.target, a.first + a.then, w) for a in asked] for w in (False, True))
    halves = [reply(a.query, a.target, a.first, False) for a in asked]
    ones, wides = [r.line() for r in left], [r.line() for r in wide]
    wants = {"o": ones, "p": ones, "w": wides, "q": wides, "b": [every_unit(a.query, a.target, a.first + a.then) for a in asked],
             "x": [reply(a.query, a.target, h.left + a.then, False).line() for a, h in zip(asked, halves)]}
    for engine, want in wants.items():
        for a, w, got in zip(asked, want, program.ask([a.text(engine) for a in asked], every), strict=True):
            if got != w:
                fail(f"{a.text(engine)}: the program prints {got}; expected {w}")
    finals = [earlier.final(a.query) for a in asked]
    for a, true, *both in zip(asked, finals, left, wide, strict=True):
        for r in both:
            if r.verdict == "yes" and true < a.target or r.verdict == "no" and true >= a.target or r.verdict not in ("yes", "no") and r.left:
                fail(f"a wrong verdict: {a.text('o')}")
    if refused := [line for line in program.ask(["o", "o 0", "o 1 0 0", "w 0 0 0 0 1 5 0", "z 0 0 0 0 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"yes": sum(r.verdict == "yes" for r in left), "no": sum(r.verdict == "no" for r in left), "not decided": sum(r.verdict not in ("yes", "no") for r in left),
            "decided and the search is cut": sum(r.verdict in ("yes", "no") and r.seen.cut for r in left), "decided with a split still closed": sum(r.verdict in ("yes", "no") and r.line()[-2:] != " 0" for r in left),
            "decided only after the first part": sum(h.verdict not in ("yes", "no") and r.verdict in ("yes", "no") for h, r in zip(halves, left)), "units handed back": sum(r.left > 0 for r in left),
            "no row wanted": sum(a.target == 0 for a in asked), "the target is the upper bound and nothing is decided": sum(r.verdict.endswith(f" {a.target}") for a, r in zip(asked, left)),
            "leftmost first needs fewer units": sum(r.left > w.left for r, w in zip(left, wide)), "widest first needs fewer": sum(r.left < w.left for r, w in zip(left, wide)),
            "more work with all units": sum(b != o for b, o in zip(wants["b"], ones))}
    wrong = sum(x.split()[:-4] != o.split()[:-4] for x, o in zip(wants["x"], ones))
    if not (wrong and all(seen.values())):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} questions with 0 to 7 units, in one part and in two, in both orders: verdict or bounds, units left, status, counted blocks, closed splits; and CA28F with all units",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: a second part that begins again, another verdict or other bounds at {wrong} questions", "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def cases() -> Iterator[tuple[str, str, str, str, str]]:
    """Plan, target in words, engine, request, answer. The answers of the wide plans are written by hand."""
    # 256 blocks with one winner of two rows each. After u units from the left there are bounds that the account gives.
    full = looking.full(8)
    for what, target in (("0", 0), ("1", 1), ("128 of 256", 128), ("256 of 256", 256), ("257, one more than win", 257), ("512, all rows", 512)):
        question = Question(full, target, 255, 0)
        yield "a full plan of 255 splits", what, "o", question.text("o"), reply(full, target, 255, False).line()
        yield "a full plan of 255 splits", what, "b", question.text("b"), every_unit(full, target, 255)
        yield "a full plan of 255 splits", what, "p", Question(full, target, 100, 155).text("p"), reply(full, target, 255, False).line()
    # 64 splits, one below the other: after u units 2^65 - 2^(65 - u) rows are counted, and half of them win; 2^64 + 1 at the end.
    deep = looking.deep(64)
    for what, target, used, verdict in (("a quarter of the rows", 2 ** 63, 1, "yes"), ("2^64", 2 ** 64, 64, "yes"), ("2^64 + 2, one more than win", 2 ** 64 + 2, 64, "no"), ("all rows", 2 ** 65, 1, "no")):
        question = Question(deep, target, 64, 0)
        yield "a deep plan of 64 splits", what, "o", question.text("o"), f"{verdict} {64 - used} cut {used + (used == 64)} {int(used < 64)}"
        yield "a deep plan of 64 splits", what, "b", question.text("b"), f"{verdict} 0 cut 65 0"


COUNTED: Final = (("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "bounds'45'in"), ("CA28F.Inspect", "widths"), ("CA18D.Word", "need"))


def counted(program) -> list[str]:
    lines = ["what one question enters: starts of the solver (CA15A.Solve.store), steps to the split that is opened (CA28F.Inspect.open-at), bounds of a piece that are added (its bounds-in), steps over the",
             "pieces for their rows (its widths), numbers of rows (CA18D.Word.need). o: stops at the first decision. p: the same in two parts, 100 units and then 155. b: all units first, and the verdict afterwards",
             "plan, target, engine | answer | starts | open-at | bounds-in | widths | need"]
    for plan, target, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{plan}, {target}, {engine}: {answer}; expected {want}")
        lines.append(f"{plan}, {target}, {engine} | {answer} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "-", "", "")]
    raw: list[tuple[str, str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if set(done.stdout.split("\n")[:-1]) != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for plan, target, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((plan, target, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "plan, target, engine | time | allocated | live"]
    for plan, target, engine, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (plan, target, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{plan}, {target}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
            text, raw = timed(program)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("plan", "target", "engine", "round", "milliseconds"), *raw])
            print(text, end="")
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
