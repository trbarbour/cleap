#!/usr/bin/env python3
"""Step CA37P: an amount that answers settle, compiled (doc/reports/REPORT-CA37P.md). Run by hand; the study's check covers agda/clients/CA37P
and agda/test/refused/CA37P.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37p/run.py check'                 the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37p/run.py record'                the same, but write agda/ca37p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37p/run.py live'                  the most live data of one run each
    python3 agda/ca37p/run.py table <raw.csv>                                            the summary, from the raw samples

The ways, letters at the start of a request, are explained in agda/clients/CA37P/Program.agda. What each should print comes from `Order` below, which
walks the rows of the order in Python and shares nothing with the Agda programs.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37p" / "recorded.txt"
BIG: Final = 10**9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
kept: Final = landed("ca34p")                            # how to run one process, and to read its counts
timing: Final = landed("ca36p")                          # how to time one, with its limits

WAYS: Final = {"t": "the price, typed in", "T": "the sum, typed in", "s": "price and fee, with the number", "S": "price and fee, as computed", "l": "no fee, the new route", "L": "the fee, the new route",
               "c": "no fee, as computed", "C": "the fee, as computed", "e": "no fee, applied first", "E": "the fee, applied first", "q": "the fee still open",
               "o": "price and fee, ordinary search", "w": "no fee, ordinary search", "W": "the fee, ordinary search", "p": "the fee still open, ordinary search"}


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Order:
    """x is at most b, y at most x, z at most c, and a row (x + y, z) pays x + 2y + 1 + 3z. `answers` has the newest first."""
    price: int
    fee: int
    b: int
    c: int
    answers: str = ""

    def __post_init__(self) -> None:
        assert re.fullmatch(r"([xyz]\d[+-])*", self.answers)

    def asked(self, way: str, budget: int, fuel: int) -> str:
        return f"{way}{self.answers}/ {self.price} {self.fee} {self.b} {self.c} {budget} {fuel}"

    def say(self, draw: str, k: int) -> str | None:
        return next((a for d, n, a in re.findall(r"([xyz])(\d)([+-])", self.answers) if (d, int(n)) == (draw, k)), None)

    def reply(self, dues: Sequence[int], fuel: int) -> str:
        """Each question that no answer settles takes a unit of fuel, on both of its sides. With two dues, which it is is asked at the test."""
        cut, rows = False, list[tuple[int, int]]()

        def walk(draw: str, top: int, fuel: int, then: Callable[[int, int], None]) -> None:
            nonlocal cut
            for v in range(top, 0, -1):
                match self.say(draw, top - v if draw == "y" else v):
                    case "+":
                        return then(v, fuel)
                    case "-":
                        continue
                if not fuel:
                    cut = True
                    return
                fuel -= 1
                then(v, fuel)
            then(0, fuel)

        def test(x: int, y: int, z: int, fuel: int) -> None:
            nonlocal cut
            if len(dues) > 1 and not fuel:
                cut = True
                return
            rows.extend((x + y, z) for t in dues if x + 2 * y + 1 + 3 * z == t)
        walk("x", self.b, fuel, lambda x, f: walk("y", x, f, lambda y, f: walk("z", self.c, f, lambda z, f: test(x, y, z, f))))
        return " ".join(["c" if cut else "e", *(f"({x},{z})" for x, z in rows)])

    def due(self, way: str) -> tuple[int, ...]:
        both = self.price, self.price + self.fee
        return both if way in "qp" else both[:1] if way in "tlcew" else both[1:]


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def in_parts(program: Path, lines: Sequence[str]) -> list[str]:
    parts = [lines[i:i + 6000] for i in range(0, len(lines), 6000)]
    with ThreadPoolExecutor(4) as pool:
        return [reply for some in pool.map(lambda n: kept.run(program, parts[n], counts=program.parent / f"part-{n}.tix"), range(len(parts))) for reply in some]


SAID: Final = ("", "y0-", "x2+", "x2-", "x1+", "x1-", "y0+", "y1+", "y1-", "z1+", "z1-", "x2+y0-", "y1-y0-", "x2-y0+", "x2+x2-", "y0-y0+", "z1-x1+y0-")


def compared(program: Path) -> Iterator[str]:
    orders = [Order(p, e, b, c, said) for b in range(3) for c in range(2) for p in range(0, 3 * b + 3 * c + 2, 1 if c else 2) for e in (0, 1, 3) for said in SAID]
    small = [(order, budget, fuel) for order in orders for budget in (0, 3, 40) for fuel in (0, 1, 2, 3, 4, 6, 9)]
    large = [(Order(p, e, b, 1, said), budget, 9) for p, e in ((BIG, 1), (3, BIG), (BIG, BIG)) for b in (1, 2) for said in SAID for budget in (0, 40)]
    seen = Counter[str]()
    for asks, ways in ((small, "".join(WAYS)), (large, "".join(way for way in WAYS if way not in WALKS))):
        replies = in_parts(program, [order.asked(way, budget, fuel) for order, budget, fuel in asks for way in ways])
        account = {(order, fuel, order.due(way)): "" for order, _, fuel in asks for way in ways}
        account = {(order, fuel, dues): order.reply(dues, fuel) for order, fuel, dues in account}
        for ((order, budget, fuel), way), got in zip(product(asks, ways), replies, strict=True):
            want = account[order, fuel, order.due(way)]
            if got != want:
                fail(f"{order.asked(way, budget, fuel)} prints {got!r}; expected {want!r}")
            if way in "TLq":
                seen[f"{WAYS[way]}: cut"] += want[0] == "c"
                seen[f"{WAYS[way]}: with rows"] += "(" in want
        yield f"compared: {len(asks)} questions in {len(ways)} ways against the account, with rows, order and status" + (", 10^9 in the price, the fee or both" if asks is large else "")
    yield "among them: " + ", ".join(f"{n} {what}" for what, n in seen.items())
    wrong = ["", "T", "T/ 1 1 1 1 1", "z/ 1 1 1 1 1 1", "Tx/ 1 1 1 1 1 1", "Tx1/ 1 1 1 1 1 1", "Tq1+/ 1 1 1 1 1 1", "Txx+/ 1 1 1 1 1 1", "Tx1*/ 1 1 1 1 1 1", "T/ 1 1 1 1 1 1 1"]
    if refused := [line for line in kept.run(program, wrong[1:], counts=program.parent / "wrong.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    yield f"refused: {len(wrong) - 1} malformed requests"


# ---------------------------------------------------------------------------------------------------------------------
# The counts

WALKS: Final = "S"                                       # what reads the amount to its end
EVIDENCE: Final = ("CA37P.Till.plus-right", "CA37P.Till.fee-settled")
READING: Final = ("Asking.", "CA12D.Program.", "CA37P.Program.", "CA30Q.Program.")


def entered(root: Path, line: str, want: str) -> Counter[str]:
    """How often each function was entered"""
    with tempfile.TemporaryDirectory() as name:
        if (got := kept.run(root / "out" / "Main", [line], counts=Path(name) / "one.tix")) != [want]:
            fail(f"{line} prints {got}; expected {want!r}")
        ticked = (Path(name) / "one.tix").read_text()
    found = Counter[str]()
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca37p" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                found[f"{module}.{kept.readable(top[1])}"] += int(n)
    return found


def counted(root: Path) -> Iterator[str]:
    def at(order: Order, way: str, fuel: int = 99) -> Counter[str]:
        return entered(root, order.asked(way, 9, fuel), order.reply(order.due(way), fuel))

    yield "functions that are entered more often for a price of 3,000,000,000 than for 1,000,000,000 (3,000 and 1,000 where the amount is read)"

    def one(way: str) -> tuple[str, bool]:
        few, many = (1000, 3000) if way in WALKS else (BIG, 3 * BIG)
        first, then = (at(Order(p, 1, 2, 1, "y0-"), way) for p in (few, many))
        rest = ", ".join(f"{f} {first[f]} {then[f]}" for f in sorted(first.keys() | then.keys()) if first[f] != then[f])
        if bool(rest) != (way in WALKS):
            fail(f"{WAYS[way]}: {rest or 'nothing is entered more often'}")
        if missing := [f for f in EVIDENCE if f not in first]:
            fail(f"not compiled, so not counted: {missing}")
        return f"  {WAYS[way]}: {rest or 'none'}", any(first[f] or then[f] for f in EVIDENCE)
    with ThreadPoolExecutor(4) as pool:
        for line, proof in pool.map(one, WAYS):
            if proof:
                fail(f"a proof is computed: {line}")
            yield line
    yield "  no way computes a proof: " + ", ".join(EVIDENCE) + " are never entered"

    for title, order in (("price 4, fee 1, x up to 2, y is not x", Order(4, 1, 2, 0, "y0-")), ("price 1,000,000,000, fee 1, x up to 20, y is not x", Order(BIG, 1, 20, 1, "y0-")), ("price 40, fee 1, x up to 20, y is not x", Order(40, 1, 20, 1, "y0-"))):
        yield f"functions entered, reading the request left out: {title}"
        for way in "TsSLECWq":
            if way in WALKS and order.price == BIG:
                continue
            found = Counter({f: n for f, n in at(order, way).items() if not f.startswith(READING)})
            draws = found["Kics.Examples.upToᴸ"]
            yield f"  {WAYS[way]}: {found.total()}, of them upToᴸ {draws}, minusᴸ {found['CA11H.Workload.minusᴸ']}, resolve {found['CA28O.Preset.resolve']}, decided {found['Kics.Runtime.decided']}"


# ---------------------------------------------------------------------------------------------------------------------
# Times

BUDGET, FUEL = 9, 299                                   # x, y and z ask 201 questions at most


def jobs() -> dict[tuple[str, str], tuple[str, str]]:
    found = {("nothing", "-"): ("", "")}

    def add(case: str, order: Order, ways: str) -> None:
        for way in ways:
            found[case, WAYS[way]] = order.asked(way, BUDGET, FUEL), order.reply(order.due(way), FUEL)
    for p in (4, 10**4, 10**6, BIG):
        add(f"price {p:,}, x up to 2", Order(p, 1, 2, 1, "y0-"), "TsSLEC")
    for b in (20, 60, 100):
        add(f"price 1,000,000,000, x up to {b}", Order(BIG, 1, b, 1, "y0-"), "TsLECq")
    for b in (20, 60):
        add(f"price {3 * b - 6}, x up to {b}", Order(3 * b - 6, 1, b, 1, "y0-"), "TsSLECq")
    return found


def measure(program: Path, samples: int, raw: Path) -> None:
    timed = jobs()
    stopped = set[tuple[str, str]]()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "allocated MB", "stopped"])
        for turn in range(samples + 1):                  # the first one is a warm-up, and what is stopped there isn't tried again
            for job, (line, want) in Random(turn).sample(list(timed.items()), len(timed)):
                if job in stopped:
                    continue
                said, elapsed, allocated = timing.once(program, line)
                if said.startswith("stopped"):
                    if turn:
                        fail(f"{job} was fast enough before")
                    stopped.add(job)
                    table.writerow([0, *job, f"{elapsed:.5f}", "", said])
                    continue
                if said != want:
                    fail(f"{line} prints {said!r}; expected {want!r}")
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{allocated:.3f}", ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(timed)} jobs, one warm-up and {samples} rounds in mixed order, {len(stopped)} stopped by {timing.CAP:.0f} s or {timing.HEAP}")
    table_of(raw)


def live(program: Path) -> None:
    """A small nursery and one generation, so that every collection is a major one and sees all live data"""
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for order in (Order(10**5, 1, 2, 1, "y0-"), Order(BIG, 1, 60, 1, "y0-")):
        for way in "TsSLEC":
            if order.price < BIG or way not in WALKS:
                _, told = kept.once(program, order.asked(way, BUDGET, FUEL), order.reply(order.due(way), FUEL), "-A64k", "-G1")
                print(f"price {order.price:,}, x up to {order.b} | {WAYS[way]} | {int(told['max_bytes_used']) / 1e3:.0f}")


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, way), rows in sorted(timed.items()):
        if rows[0]["stopped"]:
            print(f"{case} | {way} | {rows[0]['stopped']} after {float(rows[0]['elapsed s']):.1f} s")
            continue
        ms = [1000 * float(row["elapsed s"]) for row in rows]
        print(f"{case} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca37p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca37p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return root / "out" / "Main"


def main() -> None:
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name)), int(number), Path(file).resolve())
        case ["live"]:
            with tempfile.TemporaryDirectory() as name:
                live(build(Path(name)))
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                build(root, "-fhpc")
                report = "\n".join([*counted(root), "", *compared(root / "out" / "Main")]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca37p: ok")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
