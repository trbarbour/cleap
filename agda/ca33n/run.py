#!/usr/bin/env python3
"""Step CA33N: which comparisons of the programs of CA32N, CA32Q and CA32I walk through a number that a user gives, and what one of them
costs when it is replaced (doc/reports/REPORT-CA33N.md). Run by hand; the study's check covers agda/clients/CA33N and agda/test/refused/CA33N.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33n/run.py check'                 the audit, the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33n/run.py record'                the same, but write agda/ca33n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca33n/run.py table <raw.csv>                                            the summary, from the raw samples

The audit has two halves. The first reads the generated Haskell and lists every function that a program can reach and that takes one off a
number; each has to be judged in JUDGED below. The second runs the compiled programs, gives each number that a user can choose the values
1,000 and 3,000, and lists the functions that are entered at least 1,000 times more (GHC's -fhpc). Every run has a limit for time and heap.
"""
import csv
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33n" / "recorded.txt"
LIMIT, HEAP = 120, "-M2g"                                # seconds and bytes of one run
BIG: Final = 10**9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33n: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The first half of the audit: the generated program

EQUAL: Final = "equality of two whole numbers"
ORDER: Final = "order; stops at the smaller number, which counts data"
VALUE: Final = "makes a number of the source language, unit by unit"
WORK: Final = "one unit for each step of a search, a reader or a list of answers"
WIDTH: Final = "one unit for each unknown, key, bit, digit or entry that is there"
NAME: Final = "makes the tree that a name means"
PROOF: Final = "a proof about data; not entered more often for a larger number"
ONCE: Final = "takes off one, once"

JUDGED: Final = {
    "Kics.Bag._≟_": EQUAL, "CA31I.Place.same-nat": EQUAL,
    "CA14C.Contract.≤-or-more": ORDER, "CA15E.Prune.at-most": ORDER, "CA18B.Numbers.greater": ORDER, "CA18B.Numbers.lesser": ORDER, "CA27M.Account.bigger": ORDER,
    "Search.Programs.numᴸ": VALUE,
    **dict.fromkeys(("CA22O.Search.Walk.walkC", "CA23G.Cursor._.later-on", "CA23R.Streams.throughC", "CA28M.Work.survey", "CA28M.Work.surveyC", "CA29M.Making._.make", "CA29M.Making._.makeC",
                     "CA29S.Exact._.cut-pathC", "CA30N.Both.Limited.Run._.scopedC", "CA30N.Both.Limited.Run.earlyC", "CA31C.Hunt._.hunt", "CA31C.Hunt._.probe", "CA32I.Program._._.answers",
                     "CA32Q.Metered._.hunt", "CA32Q.Metered._.probe", "CA32Q.Metered.look-with", "Kics.Runtime.searchC"), WORK),
    **dict.fromkeys(("CA12D.Program.numbers", "CA31N.Program.numbers", "CA13H.Query.run", "CA13H.Store.meet", "CA13H.Store.start", "CA15A.Translate.age", "CA15A.Translate.oldest", "CA15A.Translate.row",
                     "CA15A.Translate.then-last", "CA15E.Prune.opens", "CA15E.Prune.vars", "CA18B.Hints.equal", "CA18B.Hints.times", "CA22B.Text.digits", "CA23G.Cursor.first-in", "CA23G.Cursor.next-in",
                     "CA30I.Known.pass⁺", "CA31I.Place.cells", "CA31I.Place.filled", "CA31I.Place.is-row", "CA31I.Place.newest-of", "CA31N.Program._.at", "CA32I.Codec._.find", "CA32I.Codec._.from",
                     "CA32I.Codec.times", "CA32I.Saved.get-code", "CA32N.Shelf.Shelves.trim"), WIDTH),
    **dict.fromkeys(("CA24N.Shapes._.down", "CA24N.Shapes.region"), NAME),
    **dict.fromkeys(("CA27B.Numbers.numeral-along", "CA28O.Chains._.upTo-after", "CA31C.Hunt.≤-trans", "Kics.Runtime.≤-refl"), PROOF),
    **dict.fromkeys(("CA18B.Hints.less-one", "CA29M.Making.put"), ONCE)}
PROGRAMS: Final = ("CA32N", "CA32Q", "CA32I")


def reached(code: Path) -> dict[str, set[str]]:
    """The functions that take one off a number, with the programs that can reach them"""
    text: dict[tuple[str, str], str] = {}
    place: dict[tuple[str, str], tuple[str, str]] = {}
    for file in code.rglob("*.hs"):
        module = ".".join(file.relative_to(code).with_suffix("").parts)
        for part in re.split(r"^-- ", file.read_text(), flags=re.M)[1:]:
            name, _, body = part.partition("\n")
            if ids := set(re.findall(r"^(du?_\S+)", body, re.M)):
                here = module, min(ids)
                text[here] = name + "\n" + body
                place |= {(module, i): here for i in ids}
    found: dict[str, set[str]] = {}
    for program in PROGRAMS:
        seen = {k for k, t in text.items() if t.startswith(f"{program}.Program.program\n")}
        if len(seen) != 1:
            fail(f"{program} has {len(seen)} programs")
        todo = list(seen)
        while todo:
            here = todo.pop()
            for call in re.finditer(r"(?:MAlonzo\.Code\.([\w.]+?)\.)?(?<![\w'])(du?_[^\s()]+)", text[here]):
                if (next_one := place.get((call[1] or here[0], call[2]))) and next_one not in seen:
                    seen.add(next_one)
                    todo.append(next_one)
        for k in seen:
            if re.search(r"subInt\s*\(coe\s+\w+\)\s*\(coe\s*\(1 :: Integer\)\)", text[k]):
                found.setdefault(text[k].partition("\n")[0], set()).add(program)
    return found


def audited(root: Path) -> Iterator[str]:
    found = reached(root / "out" / "MAlonzo" / "Code")
    if found.keys() != JUDGED.keys():
        fail(f"not judged: {sorted(found.keys() - JUDGED.keys())}; not there: {sorted(JUDGED.keys() - found.keys())}")
    yield f"functions that take one off a number and that a program can reach: {len(found)}; " + ", ".join(f"{p} {sum(p in where for where in found.values())}" for p in PROGRAMS)
    for kind in dict.fromkeys(JUDGED.values()):
        yield f"  {kind}: " + ", ".join(f"{name} ({' '.join(p for p in PROGRAMS if p in found[name])})" for name in sorted(found) if JUDGED[name] == kind)


# ---------------------------------------------------------------------------------------------------------------------
# The requests

def shelf(way: str, limits: str, *calls: str) -> str:
    """`way` is b for CA32N's own shelf and n for this step's."""
    return "\n".join((way, limits, *calls, ""))


def query(question: str, way: str, **numbers: int) -> str:
    given = {"t": 9, "b": 1, "c": 4, "budget": 8, "fuel": 5, "probes": 9, "credit": 9} | numbers
    return f"q\n{question}{way}/ {' '.join(map(str, given.values()))}\n"


FIELDS: Final = ("version", "size of the plan", "split or block", "how many keys", "how many bits of a name", "a bit", "how many guards", "how many terms", "a term", "fuel", "how many first decisions", "how many choices", "how many cells")
SMALL: Final = (1, 1, 0, 1, 1, 1, 0, 1, 2, 5, 0, 0, 0)   # one block with one key, no guard, and one term that shows it


def saved(at: int = 0, x: int = 1, row: str = "0.") -> str:
    return "".join(f"{x if n == at else k}." for n, k in enumerate(SMALL[:-1])) + row


FUEL: Final = FIELDS.index("fuel")
PLACE: Final = "1.0."                                    # a row of one cell


def restore(mine: int, theirs: int) -> str:
    return f"i\nr 9. {saved(FUEL, mine)} {saved(FUEL, theirs, PLACE)}\n"


def twice(way: str, first: int, second: int) -> str:
    return shelf(way, "2 99 99", f"anno 1 {first} 99 99 31", f"anno 1 {second} 99 99 31")


CHOSEN: Final[dict[str, Callable[[int], str]]] = {
    "CA32N, fuel of two calls": lambda x: twice("b", x, x),
    "CA32N, summaries": lambda x: shelf("b", f"{x} 99 99", *["anno 1 9 99 99 31"] * 2),
    "CA32N, keys": lambda x: shelf("b", f"2 {x} 99", *["anno 1 9 99 99 31"] * 2),
    "CA32N, nodes": lambda x: shelf("b", f"2 99 {x}", *["anno 1 9 99 99 31"] * 2),
    "CA32N, places": lambda x: shelf("b", "2 99 99", *[f"anno 1 9 {x} 99 31"] * 2),
    "CA32N, work": lambda x: shelf("b", "2 99 99", *[f"anno 1 9 99 {x} 31"] * 2),
    "CA32N, work for keys": lambda x: shelf("b", "2 99 99", *[f"anno 1 9 99 99 {x}"] * 2),
    "CA32N, a promise": lambda x: shelf("b", f"2 {x} {x}", f"fnno 1 9 99 99 {x}", "!", "knno 1 9 99 99 0"),
    **{f"CA32Q, {what}, {asked}": lambda x, what=what, way=way: query("b", way, **{what: x})
       for what in ("t", "budget", "fuel", "probes", "credit") for way, asked in (("q", "the capped client"), ("c", "the installed one"), ("o", "the ordinary search"))},
    "CA32I, fuel of a place and of its request": lambda x: restore(x, x),
    "CA32I, answers to pass over": lambda x: f"i\nz {x}. 9. {saved()}\n",
    "CA32I, answers to show": lambda x: f"i\nr {x}. {saved()} {saved(row=PLACE)}\n",
    **{f"CA32I, written and read: {what}": lambda x, at=at: f"i\nd {saved(at, x) if at < len(SMALL) - 1 else saved(row=f'{x}.')}\n" for at, what in enumerate(FIELDS)}}


# ---------------------------------------------------------------------------------------------------------------------
# Running

def run(program: Path, request: str) -> tuple[str, str]:
    """What is printed, and GHC's counts if the program was built for them. Each process has counts of its own."""
    with tempfile.TemporaryDirectory() as name:
        tix = Path(name) / "one.tix"
        try:
            done = subprocess.run([program, "+RTS", HEAP, "-RTS"], input=request, capture_output=True, text=True, timeout=LIMIT, env={**os.environ, "HPCTIXFILE": str(tix)})
        except subprocess.TimeoutExpired:
            fail(f"{request!r} isn't done after {LIMIT} s")
        if done.returncode:
            fail(f"{request!r}: {done.stderr[-300:]}")
        return done.stdout, tix.read_text() if tix.exists() else ""


def counts(root: Path, request: str) -> dict[str, int]:
    """How often each function was entered"""
    printed, ticked = run(root / "out" / "Main", request)
    if printed == "not a request\n":
        fail(f"{request!r} is no request")
    found: dict[str, int] = {}
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca33n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                name = f"{module}.{readable(top[1])}"
                found[name] = found.get(name, 0) + int(n)
    return found


def readable(name: str) -> str:
    return re.sub(r"\\?'(\d+)\\?'", lambda c: chr(int(c[1])), re.sub(r"^du?_", "", name))


def grown(root: Path) -> Iterator[str]:
    yield "a number that a user chooses | functions that are entered at least 1,000 times more for 3,000 than for 1,000, with both counts"

    def one(item: tuple[str, Callable[[int], str]]) -> tuple[str, str]:
        few, many = counts(root, item[1](1000)), counts(root, item[1](3000))
        return item[0], ", ".join(f"{f} {few.get(f, 0)} {n}" for f, n in sorted(many.items()) if n - few.get(f, 0) >= 1000)
    with ThreadPoolExecutor(4) as pool:
        lines = list(pool.map(one, CHOSEN.items()))
    yield from (f"{what} | {found}" for what, found in lines if found)
    yield f"none for the other {sum(not found for _, found in lines)}: " + "; ".join(what for what, found in lines if not found)
    for what, request in {"this step's shelf": twice("n", 3000, 3000), "CA32N's": twice("b", 3000, 3000)}.items():
        entered = counts(root, request)
        yield f"two calls with a fuel of 3,000, {what}: _≟_ {entered.get('Kics.Bag._≟_', 0)}, decide {entered.get('CA33N.Equal.decide', 0)}"


def landed(step: str) -> object:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


def compared(program: Path) -> Iterator[str]:
    before = landed("ca32n")
    work = {s.text(): before.expected(s) for s in before.sequences()} | before.BY_HAND
    asks = [("n" if way == "n" else "b", text, want) for text, want in work.items() for way in "nb"]
    with ThreadPoolExecutor(4) as pool:
        bad = [(way, text) for (way, text, want), got in zip(asks, pool.map(lambda a: run(program, f"{a[0]}\n{a[1]}\n")[0], asks), strict=True) if got != want]
    if bad:
        fail(f"{len(bad)} differ, the first {bad[0]}")
    yield f"compared: {len(work)} inputs of CA32N's check, with its own shelf and with this step's; none differs from CA32N's account in Python"
    # The tree has 31 nodes in five levels, so a fuel of 9 is enough for all of it.
    line = "31 {} {} {} | +16/31 +8/16 -8 +8/16 -8 -16 end\n"
    sizes = (9, 10, 1000, 10**6, BIG - 1, BIG, BIG + 1)
    for x in sizes:
        same, other = "miss " + line.format(1, 4, 31) + "hit 0 " + line.format(1, 4, 31)[3:], "miss " + line.format(1, 4, 31) + "miss " + line.format(2, 8, 62)
        for request, want in ((twice("n", x, x), same), (twice("n", x, x + 1), other), (twice("n", x + 1, x), other)):
            if (got := run(program, request)[0]) != want:
                fail(f"{request!r} prints {got!r}; expected {want!r}")
    zero = run(program, twice("n", 0, 0))[0], run(program, twice("n", 0, 1))[0]
    if zero != ("miss 1 1 1 1 | end\nhit 0 1 1 1 | end\n", "miss 1 1 1 1 | end\nmiss 3 2 3 4 | +0/3 -0 end\n"):
        fail(f"a fuel of zero: {zero}")
    yield f"thresholds, with results written by hand: fuels of 0, {', '.join(f'{x:,}' for x in sizes)}, each twice, before and after its neighbour"


# ---------------------------------------------------------------------------------------------------------------------
# Times

SIZES: Final = (1000, 10**6, 10**7, 10**8, BIG)
TIMED: Final[dict[tuple[str, str], str]] = {
    **{(f"two calls, fuel {x:,}", who): twice(way, x, x) for x in SIZES for way, who in (("b", "CA32N"), ("n", "this step"))},
    **{(f"two calls, fuel {x:,} and one more", who): twice(way, x, x + 1) for x in SIZES for way, who in (("b", "CA32N"), ("n", "this step"))},
    **{(f"twenty calls for all sums, fuel 99, query {q}", who): shelf(way, "9 9999999 9999999", *[f"a{q}ns {p} 99 9999999 9999999 9999999"] * 20) for q, p in (("l", 40), ("n", 5)) for way, who in (("b", "CA32N"), ("n", "this step"))},
    **{(f"a saved place, fuel {x:,}", "CA32I"): restore(x, x) for x in SIZES},
    **{(f"nothing due up to {x:,}", who): query("b", way, t=x) for x in SIZES[:3] for way, who in (("q", "CA32Q"), ("o", "ordinary search"))}}


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted: dict[tuple[str, str], str] = {}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "program", "elapsed s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job, request in list(TIMED.items())[::1 if turn % 2 else -1]:
                with tempfile.TemporaryDirectory() as name:
                    said, start = Path(name) / "rts", time.monotonic()
                    try:
                        done = subprocess.run([program, "+RTS", f"-t{said}", "--machine-readable", HEAP, "-RTS"], input=request, capture_output=True, text=True, timeout=LIMIT)
                    except subprocess.TimeoutExpired:
                        fail(f"{job} isn't done after {LIMIT} s")
                    elapsed = time.monotonic() - start
                    allocated = int(re.search(r'"bytes allocated", "(\d+)"', said.read_text())[1]) / 1e6
                if done.returncode or wanted.setdefault(job, done.stdout) != done.stdout:
                    fail(f"{job}: {done.stdout[:200]}{done.stderr[:200]}")
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{allocated:.3f}"])
    for (case, who), printed in wanted.items():          # both programs print the same
        if who in ("this step", "ordinary search") and printed != wanted[case, "CA32N" if who == "this step" else "CA32Q"]:
            fail(f"{case}: the programs differ")
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["program"]), []).append(row)
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, who), rows in timed.items():
        ms = [1000 * float(row["elapsed s"]) for row in rows]
        print(f"{case} | {who} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca33n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca33n", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def report(root: Path) -> str:
    return "\n".join([*audited(root), "", *grown(root), "", *compared(root / "out" / "Main")]) + "\n"


def main() -> None:
    sys.dont_write_bytecode = True
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name)), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                build(Path(name), "-fhpc")
                text = report(Path(name))
            print(text, end="")
            if command == "record":
                RECORDED.write_text(text)
            elif text != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
