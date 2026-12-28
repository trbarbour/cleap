#!/usr/bin/env python3
"""Step CA30J: a stopped question that goes on only as itself, compiled. The replies are compared with the account of
agda/ca29j/run.py, which tries every row and shares no code with the program. What the program does is counted and timed
(doc/reports/REPORT-CA30J.md). Run by hand; the study's check covers agda/clients/CA30J and agda/test/refused/CA30J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30j/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30j/run.py record'    the same, but write agda/ca30j/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30j/run.py time'      write agda/ca30j/times.txt and raw.csv; needs an idle machine

Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from dataclasses import dataclass, replace
from itertools import islice
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca30j"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca29j_run", HERE / "ca29j" / "run.py")
assert _spec and _spec.loader
asking = importlib.util.module_from_spec(_spec)
sys.modules["ca29j_run"] = asking
_spec.loader.exec_module(asking)
looking, earlier = asking.looking, asking.earlier
Query = earlier.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30j: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Questions, with their codes and the replies by the account

@dataclass(frozen=True)
class Question:
    query: Query
    target: int
    wide: bool

    def code(self) -> list[int]:
        return [int(self.wide), self.target, *map(int, self.query.text("o").split()[1:])]

    def reply(self, units: int) -> "asking.Reply":
        return asking.reply(self.query, self.target, units, self.wide)


def request(engine: str, first: int, then: int, one: Question, other: Question) -> str:
    code = one.code()
    return " ".join(map(str, [engine, first, then, len(code), *code, *other.code()]))


@dataclass(frozen=True)
class Pair:
    part: str
    one: Question
    other: Question
    first: int
    then: int

    def text(self, engine: str) -> str:
        return request(engine, self.first, self.then, self.one, self.other)


def pairs() -> list[Pair]:
    """Two questions that are the same, or differ in one part"""
    rng = random.Random(30)
    plans = [*islice(earlier.small(random.Random(30)), 0, None, 7), *islice(looking.larger(random.Random(30)), 0, None, 2)]
    made = []
    for n, q in enumerate(plans):
        rows, given = 2 ** len(set(q.keys) - {k for k, _ in q.given}), q.given
        ask = Question(q, (earlier.final(q), rng.randrange(rows + 2), rng.randrange(rows + 2))[n % 3], rng.random() < .5)
        open_keys = [k for k in q.keys if k not in {k for k, _ in given}]
        others = {"nothing": ask, "the target": replace(ask, target=ask.target + rng.choice([1, 2])), "the order": replace(ask, wide=not ask.wide), "the fuel": replace(ask, query=replace(q, fuel=q.fuel + 1)),
                  "the plan": replace(ask, query=replace(q, plan=other_side(q.plan)))}
        if given:
            others["the decisions"] = replace(ask, query=replace(q, given=((given[0][0], 1 - given[0][1]), *given[1:])))
        elif open_keys:
            others["the decisions"] = replace(ask, query=replace(q, given=((open_keys[0], 1),)))
        part = list(others)[n // 3 % len(others)]
        made.append(Pair(part, ask, others[part], rng.randrange(4), rng.randrange(5)))
    # CA30J.Controls.lopsided: both orders stand at 2 to 8 after three units, with different splits closed. Random plans hardly show that.
    split, wins, loses = earlier.Split, earlier.Block((), ()), earlier.Block((), (earlier.Guard(False, 0, 1),))
    for last in (wins, loses):
        q = Query(0, (0, 1, 2), (), split(0, split(1, split(2, wins, wins), split(2, wins, loses)), split(1, wins, split(2, wins, last))))
        made += [Pair("the order", Question(q, target, wide), Question(q, target, not wide), 3, then) for target in range(1, 9) for wide in (False, True) for then in (1, 2)]
    return made


def other_side(plan):
    """The sides of the first split change places. A block gets a guard that can't hold."""
    return earlier.Split(plan.key, plan.right, plan.left) if isinstance(plan, earlier.Split) else earlier.Block(plan.keys, (*plan.guards, earlier.Guard(False, 0, 1)))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca30j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca30j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca30j" / ".hpc")


REFUSED: Final = "another question"


def compared(program) -> list[str]:
    asked = pairs()
    every = program.path.parent / "all.tix"
    same = [p.one.code() == p.other.code() for p in asked]
    whole = [p.other.reply(p.first + p.then).line() for p in asked]
    at_first = [(p.one.reply(p.first).seen.bounds(), p.other.reply(p.first).seen.bounds()) for p in asked]
    wants = {"o": whole, "e": whole, "u": whole, "p": [w if s else REFUSED for w, s in zip(whole, same)]}
    for engine, want in wants.items():
        for p, w, got in zip(asked, want, program.ask([p.text(engine) for p in asked], every), strict=True):
            if got != w:
                fail(f"{p.text(engine)}: the program prints {got}; expected {w}")
    finals = [earlier.final(p.other.query) for p in asked]
    for p, true, line in zip(asked, finals, whole, strict=True):
        if line.startswith("yes") and true < p.other.target or line.startswith("no") and true >= p.other.target:
            fail(f"a wrong verdict: {p.text('o')}")
    checked, unchecked = (program.ask([p.text(engine) for p in asked], every) for engine in "vw")
    for p, (a, b), v, w in zip(asked, at_first, checked, unchecked, strict=True):
        if v != (w if a == b else REFUSED):
            fail(f"the bounds are compared wrongly: {p.text('v')}")
    zeros = "0 0 0 0 0 0 0 0"
    if refused := [line for line in program.ask(["p", "p 0", "p 1 1 9 0 0", f"p 0 0 8 2 {zeros[2:]} {zeros}", f"p 0 0 8 {zeros} 2 {zeros[2:]}", f"z 0 0 8 {zeros} {zeros}"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    kinds = ("nothing", "the plan", "the decisions", "the fuel", "the target", "the order")
    lines = [f"compared: {len(asked)} demands of 0 to 7 units after an earlier one: from a ticket, in one demand, one unit at a time from a ticket and without one: verdict or bounds, units left, status, counted blocks, closed splits",
             "what differs between the two questions | pairs | refused | at equal bounds | then a wrong reply, if equal bounds were enough | and a wrong verdict or other bounds"]
    for kind in kinds:
        rows = [(s, a == b, v, w) for p, s, (a, b), v, w in zip(asked, same, at_first, checked, whole) if p.part == kind]
        wrong = [(v, w) for _, e, v, w in rows if e and v != w]
        lines.append(f"{kind} | {len(rows)} | {sum(not s for s, *_ in rows)} | {sum(e for _, e, *_ in rows)} | {len(wrong)} | {sum(v.split()[:-4] != w.split()[:-4] for v, w in wrong)}")
        # Two targets alone do no harm at equal bounds. The units are wrong if the first question has gone further.
        if (kind in ("nothing", "the target")) == bool(wrong) or any(s != (kind == "nothing") for s, *_ in rows):
            fail(f"the cases are too weak: {lines[-1]}")
    return [*lines, "refused: 6 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def cases() -> Iterator[tuple[str, str, str, str, str]]:
    """Plan, target in words, engine, request, reply. The replies of the deep plan are written by hand."""
    full, deep, power = looking.full(8), looking.deep(64), 2 ** 64
    # Plan, its splits, target in words and as a number, the reply after enough units, and after all of them
    asked = [("a full plan, 255 splits", 255, full, what, target, asking.reply(full, target, 255, False).line(), asking.every_unit(full, target, 255))
             for what, target in (("early, 1 row", 1), ("half way, 128 of 256", 128), ("late, 256 of 256", 256), ("late, 257 of 256", 257), ("early, all 512 rows", 512))]
    asked += [("a deep plan, 64 splits", 64, deep, what, target, f"{verdict} {64 - used} cut {used + (used == 64)} {int(used < 64)}", f"{verdict} 0 cut 65 0")
              for what, target, used, verdict in (("early, a quarter of the rows", power // 2, 1, "yes"), ("late, one more than win", power + 2, 64, "no"))]
    for plan, units, query, what, target, stopped, exact in asked:
        ask = Question(query, target, False)
        for engine in "opeub":
            yield plan, what, engine, request(engine, units // 2, units - units // 2, ask, ask), exact if engine == "b" else stopped


COUNTED: Final = (("CA30J.Tied", "same'45'code"), ("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "bounds'45'in"), ("CA28F.Inspect", "widths"), ("CA18D.Word", "need"))


def counted(program) -> list[str]:
    lines = ["what one request enters: steps over two codes (CA30J.Tied.same-code), starts of the solver (CA15A.Solve.store), steps to the split that is opened (CA28F.Inspect.open-at),",
             "bounds of a piece that are added (its bounds-in), steps over the pieces for their rows (its widths), numbers of rows (CA18D.Word.need). o: one demand. p: a ticket and one",
             "more demand. e: a ticket, and each unit in a demand of its own. u: as e, by CA29J without a ticket. b: all units first, and the verdict afterwards",
             "plan; target; engine | reply | same-code | starts | open-at | bounds-in | widths | need"]
    for plan, target, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{plan}, {target}, {engine}: {answer}; expected {want}")
        lines.append(f"{plan}; {target}; {engine} | {answer} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


HEADER: Final = ("plan", "target", "engine", "round", "milliseconds")


def saved(path: Path, raw: list[tuple[str, str, str, int, float]]) -> None:
    """Write the samples and read them again. Plans and targets have commas, so the reader must see the quotes."""
    rows = [HEADER, *raw]
    with path.open("w", newline="") as file:
        csv.writer(file).writerows(rows)
    with path.open(newline="") as file:
        again = list(csv.reader(file))
    if wrong := [n for n, row in enumerate(again, 1) if len(row) != len(HEADER)]:
        fail(f"{path.name}: other than {len(HEADER)} fields in the lines {wrong}")
    if again != [[str(field) for field in row] for row in rows]:
        fail(f"{path.name} has other samples than were written")
    if not any("," in field for row in again for field in row):
        fail(f"{path.name}: no field has a comma, so the quotes are not tested")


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
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "plan; target; engine | time | allocated | live"]
    for plan, target, engine, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (plan, target, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{plan}; {target}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
            saved(STUDY / "raw.csv", raw)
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
