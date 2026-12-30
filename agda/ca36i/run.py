#!/usr/bin/env python3
"""Step CA36I, compiled (doc/reports/REPORT-CA36I.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36i/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36i/run.py measure DIRECTORY'   # part 5: raw.csv and times.txt

1. Many searches, each stopped several times. Every part is made by a new process, of a program chosen at random, and each process
   serves many searches in turn. Lines, refusals and texts are compared with an account written here. At the end a reader that has
   only the last text and the rows reads them, and gets the rows of a landed search that never stopped, and those of arithmetic.
2. Texts with an envelope, whole and damaged, judged as by the account.
3. The program is changed, each time in a copy: fields swapped, the same rows written by other code, another query changed, the
   search changed. Each copy gets the texts of the program before the change, in all three ways: landed, with an envelope, bound.
4. What is compiled in.
5. Times, allocation and live data of the three ways.
Needs `agda` of the study's pin on the PATH, and works on copies.
"""
import csv
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
SYMBOLS: Final = "0123456789."
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z
Row = tuple[int, int]               # x + y, z


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36i: {message}")


def ran(binary: Path, program: str, lines: list[str]) -> list[str]:
    done = subprocess.run([str(binary)], input="".join(f"{line}\n" for line in [program, *lines]), capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{program}: {lines[0][:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


# The account --------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Layout:
    name: str
    shape: re.Pattern[str]
    write: Callable[[Row], str]

    def read(self, text: str) -> Row:
        if not (found := self.shape.fullmatch(text)):
            fail(f"{text!r} isn't a row with {self.name}")
        return int(found["s"]), int(found["z"])


LAYOUTS: Final = {
    85: Layout("sum first", re.compile(r"(?P<s>\d+),(?P<z>\d+)"), lambda r: f"{r[0]},{r[1]}"),
    183: Layout("z first", re.compile(r"(?P<z>\d+),(?P<s>\d+)"), lambda r: f"{r[1]},{r[0]}"),
    261: Layout("sum first, with names", re.compile(r"x\+y=(?P<s>\d+),z=(?P<z>\d+)"), lambda r: f"x+y={r[0]},z={r[1]}"),
    418: Layout("z first, with names", re.compile(r"z=(?P<z>\d+),x\+y=(?P<s>\d+)"), lambda r: f"z={r[1]},x+y={r[0]}")}


@dataclass(frozen=True)
class Program:
    now: int                 # the code of its layout
    keeps: bool              # goes on in the layout of a text
    legacy: int | None       # the layout of texts without an envelope


PROGRAMS: Final = {"e": Program(85, False, None), "s": Program(183, False, None), "k": Program(183, True, None), "n": Program(418, True, None), "t": Program(261, True, 85)}


def residue(text: str) -> int:
    value = 0
    for symbol in text:
        value = 11 * value + SYMBOLS.index(symbol)
    return value % 97


def opened(program: str, text: str) -> tuple[int, str] | str:
    """The layout and the text inside, or why it isn't opened."""
    if program == "l":
        return "other format" if text.startswith("0.") else (85, text)
    policy = PROGRAMS[program]
    if not text.startswith("0."):
        return "no layout is stored with this text" if policy.legacy is None else (policy.legacy, text)
    if not text.startswith("0.1."):
        return "other envelope"
    code, point, inner = text[4:].partition(".")
    if not point or code not in map(str, LAYOUTS):
        return "unknown layout"
    if int(code) != policy.now and not policy.keeps:
        return f"other layout: {LAYOUTS[int(code)].name}"
    return int(code), inner


def words(query: Bundle) -> str:
    return " ".join(map(str, query))


def solutions(query: Bundle) -> list[Row]:
    b, t, c = query
    return sorted((x + y, z) for x in range(b + 1) for y in range(x + 1) for z in range(c + 1) if x + 2 * y + 1 + 3 * z == t)


# 1 ------------------------------------------------------------------------------------------------------------------------------

@dataclass
class Search:
    query: Bundle
    first: int
    pages: list[str]
    lines: list[str]                       # of the landed program that never stopped
    text: str = ""
    done: int = 0                          # pages shown
    code: int = 0
    rows: str = ""                         # what a user has kept of the rows
    tried: list[str] = field(default_factory=list)


def in_layout(line: str, code: int) -> str:
    rows, bar, end = line.partition("| ")
    return "".join(f"{LAYOUTS[code].write(LAYOUTS[85].read(row))} " for row in rows.split()) + bar + end


def sessions(binary: Path) -> None:
    rng, count, searches = random.Random(36), Counter[str](), list[Search]()
    for query in ((2, 7, 2), (1, 4, 1), (0, 1, 0), (0, 0, 0), (2, 14, 2), (4, 12, 3), (12, 25, 6)):
        for first in (0, 3):
            for _ in range(20):
                pages = [f"p{rng.choice((0, 1, 2, 9))},{rng.choice((3, 7, 60, 1000))}" for _ in range(rng.randint(1, 8))] + ["p99,1000000"]
                searches.append(Search(query, first, pages, []))
    for search, got in zip(searches, replies(ran(binary, "l", [f"n l {words(s.query)} {s.first} {' '.join(s.pages)}" for s in searches]), [len(s.pages) + 1 for s in searches]), strict=True):
        search.lines = got[:-1]
        if not got[-2].endswith("exhausted"):
            fail(f"{search.query} isn't finished")

    def number(search: Search) -> int:
        return int(search.lines[search.done - 1].split("| ")[1].split()[0]) if search.done else 0

    round_ = 0
    while waiting := [s for s in searches if s.done < len(s.pages)]:
        round_ += 1
        asked = dict[str, list[tuple[Search, str, int, list[str]]]]()
        for search in waiting:
            program = rng.choice("esknt") if search.text or rng.random() < 0.7 else "l"
            upto = rng.randint(search.done, len(search.pages))
            show = search.pages[search.done:upto]
            store = rng.choice("lc")
            if not search.text:
                code = 85 if program == "l" else PROGRAMS[program].now
                line, want = f"n {store} {words(search.query)} {search.first} {' '.join(show)}".rstrip(), [in_layout(x, code) for x in search.lines[:upto]]
                count["begun by the landed program" if program == "l" else "begun with an envelope"] += 1
            else:
                line = f"o {store} 90 - {words(search.query)} {search.text} a{number(search)} {' '.join(show)}".rstrip()
                way = opened(program, search.text)
                if isinstance(way, str):
                    asked.setdefault(program, []).append((search, line, -1, [way]))
                    count[f"refused: {way}"] += 1
                    continue
                code, want = way[0], ["there", *(in_layout(x, way[0]) for x in search.lines[search.done:upto])]
                count["went on" if search.text.startswith("0.") else "went on from a text without an envelope"] += 1
                count["went on in the layout of the text, in a program with another one"] += program != "l" and code != PROGRAMS[program].now
            asked.setdefault(program, []).append((search, line, code, want))
            search.tried.append(program)
            count["parts without a page"] += upto == search.done
            search.done, search.code = upto, code
        for program, items in asked.items():
            for (search, line, code, want), got in zip(items, replies(ran(binary, program, [i[1] for i in items]), [len(i[3]) + (i[2] >= 0) for i in items]), strict=True):
                if got[:len(want)] != want:
                    fail(f"{program}: {line}: {got}; expected {want}")
                if code >= 0:
                    search.text = got[-1]
                    if search.text.startswith("0.") == (program == "l") or (program != "l" and not search.text.startswith(f"0.1.{code}.1.1.")):
                        fail(f"{program}: {line}: the text {search.text}")
                    search.rows += "".join(x.partition("|")[0] for x in got[:-1] if "|" in x)
    for search in searches:                                # the reader has the last text and the kept rows
        layout = LAYOUTS[int(search.text.split(".")[2]) if search.text.startswith("0.") else 85]
        rows = [layout.read(row) for row in search.rows.split()]
        if rows != [LAYOUTS[85].read(row) for line in search.lines for row in line.partition("|")[0].split()] or sorted(rows) != solutions(search.query):
            fail(f"{search.query}: {search.rows} in {layout.name}")
        count["searches with parts of several programs"] += len(set(search.tried)) > 1
    print(f"{len(searches)} searches in {round_} rounds of processes. All kept rows are read as those of a search that never stopped, and of arithmetic")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")


def replies(lines: list[str], lengths: list[int]) -> list[list[str]]:
    if sum(lengths) != len(lines):
        fail(f"{len(lines)} lines, expected {sum(lengths)}: {lines[:20]}")
    rest = iter(lines)
    return [[next(rest) for _ in range(n)] for n in lengths]


# 2 ------------------------------------------------------------------------------------------------------------------------------

def damaged(binary: Path) -> None:
    query: Bundle = (2, 7, 2)
    inner = ran(binary, "l", [f"n l {words(query)} 0 p1,1000"])[-1]
    count, lines, wants = Counter[str](), list[str](), list[str]()
    for code in LAYOUTS:
        text = f"0.1.{code}.{inner}"
        if residue(text) != 1:
            fail(f"{text} doesn't give 1")
        others = [text, *(text[:i] + s + text[i + 1:] for i in range(len(text)) for s in SYMBOLS), *(text[:i] + text[i + 1:] for i in range(len(text)))]
        others += [text[:i] + text[i + 1] + text[i] + text[i + 2:] for i in range(len(text) - 1)]
        others += [f"0.2.{code}.{inner}", f"0.1.{code + 97}.{inner}", f"0.1.{code}.{text}", f"0.1.{code}."]
        for other in [text, *(other for other in others if other != text)]:
            lines.append(f"a 90 - {words(query)} {other}")
            way = opened("t", other)
            wants.append(way if isinstance(way, str) else "admitted 0 47" if way[1] == inner else "refused inside")
            if other != text and not isinstance(way, str) and way[1] == inner:
                fail(f"{other} is taken by the account, for {text}")
            count[wants[-1]] += 1
    inside = {"too long", "malformed", "other format", "damaged", "other counting", "other program", "other query"}
    for line, want, said in zip(lines, wants, ran(binary, "t", lines), strict=True):
        if said != want and not (want == "refused inside" and said in inside):
            fail(f"{line}: {said!r}, and the account has {want!r}")
    print(f"{len(lines)} texts with an envelope, whole and damaged: {', '.join(f'{n} {what}' for what, n in sorted(count.items()))}. No damaged one is taken")


# 3 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Change:
    what: str
    edits: tuple[tuple[str, str, str], ...]
    says: dict[str, str] | None           # what l, e and b make of an old text; None if there is no program


SOURCE: Final = "clients/CA19F/Queries.agda"
ROW: Final = "row-as l r = name-1 l ++ (numeral (fst (ordered (order l) r)) ++ comma ∷ (name-2 l ++ numeral (snd (ordered (order l) r))))"
SAME, OTHER, SWAPPED = "the same rows", "other program", "ROWS SWAPPED"
CHANGES: Final = (
    Change("fields swapped where each program names its display", (
        ("clients/CA35I/Program.agda", "parts = pair", "parts = λ { (n , m) → pair (m , n) }"),
        ("clients/CA36I/Program.agda", "record { now = sum-first in-notation bare", "record { now = z-first in-notation bare"),
        ("clients/CA36I/Bound.agda", "display = row-as (sum-first in-notation bare)", "display = row-as (z-first in-notation bare)")), {"l": SWAPPED, "e": "other layout: sum first", "b": OTHER}),
    Change("fields swapped in the meaning of the published layouts", (("clients/CA36I/Layouts.agda", "ordered sum-first (a , c) = a , c\nordered z-first   (a , c) = c , a", "ordered sum-first (a , c) = c , a\nordered z-first   (a , c) = a , c"),), None),
    Change("two published codes exchanged", (("clients/CA36I/Envelope.agda", "bare)  = 85\nlayout-code (z-first   in-notation bare)  = 183", "bare)  = 183\nlayout-code (z-first   in-notation bare)  = 85"),), None),
    Change("the same rows written by other code", (("clients/CA36I/Layouts.agda", ROW, "row-as l (a , c) = name-1 l ++ (numeral (fst (ordered (order l) (a , c))) ++ comma ∷ (name-2 l ++ numeral (snd (ordered (order l) (a , c)))))"),), {"l": SAME, "e": SAME, "b": OTHER}),
    Change("another query of the same source module", ((SOURCE, "(minus t (x ×ⁿ y))", "(minus t (y ×ⁿ x))"),), {"l": SAME, "e": SAME, "b": SAME}),
    Change("the search: y at most b, in the source", ((SOURCE, "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn", "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ fresh (upTo b) inn"),), {"l": OTHER, "e": OTHER, "b": OTHER}))


def changed(change: Change, root: Path, original: Path) -> str:
    for file, old, new in change.edits:
        path = root / file
        if path.read_text().count(old) != 1:
            fail(f"{change.what}: {file} has changed, so this test has to change too")
        path.write_text(path.read_text().replace(old, new))
    binary, output = compiled(root)
    if change.says is None:
        if binary is not None or "Frozen.agda" not in output:
            fail(f"{change.what}: there is a program: {output[-500:]}")
        return f"changed: {change.what}: no program, CA36I.Frozen isn't accepted"
    if binary is None:
        fail(f"{change.what}: {output[-2000:]}")
    said = dict[str, str]()
    for program in "leb":
        text = ran(original, program, ["n l 2 7 2 0 p1,99"])[-1]
        request = f"o l 90 - 2 7 2 {text} a47 p9,9999"
        was, now = ran(original, program, [request]), ran(binary, program, [request])
        said[program] = now[0] if len(now) == 1 else SAME if now == was else SWAPPED if now[1].startswith("0,4 1,2 ") and was[1].startswith("4,0 2,1 ") else f"?? {now}"
    if said != change.says:
        fail(f"{change.what}: {said}")
    return f"changed: {change.what}: landed: {said['l']}; envelope: {said['e']}; bound: {said['b']}"


# 4 ------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA36I.LayoutsRight", "CA36I.EnvelopeRight", "CA36I.Sessions", "CA36I.Controls", "CA35I.Whole", "CA35I.Right", "Saved.RepliesRight", "Saved.OpeningRight", "Saved.HeaderRight", "CA22M.Exact")


def closure(binary: Path) -> None:
    code = binary.parent / "MAlonzo" / "Code"
    found = {str(path.relative_to(code))[:-3].replace("/", ".") for path in code.rglob("*.hs")}
    if proofs := found & set(PROOFS):
        fail(f"proofs are compiled in: {proofs}")
    print(f"compiled in: {len(found)} modules, no proof but CA36I.Frozen. Of this step: {', '.join(sorted(m for m in found if m.startswith('CA36I')))}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
WAYS: Final = {"l": "landed", "e": "envelope", "b": "bound"}


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    loads = dict[tuple[str, str], tuple[str, list[str]]]()
    for program, way in WAYS.items():
        text = ran(binary, program, [f"n l {words(query)} 0 p10,9999999"])
        number = text[0].split("| ")[1].split()[0]
        loads["start and stop", way] = program, []
        loads["never stopped, 7 pages of 10", way] = program, [f"n l {words(query)} 0 {' '.join(['p10,9999999'] * 7)}"]
        loads["stopped after the first page, second part", way] = program, [f"o l 90 - {words(query)} {text[-1]} a{number} {' '.join(['p10,9999999'] * 6)}"]
        loads["2,000 verdicts on a text", way] = program, [f"a 90 - {words(query)} {text[-1]}"] * 2000
        loads["500 small searches, begun and sealed", way] = program, ["n l 2 7 2 0 p9,9999"] * 500
    times: dict[tuple[str, str], list[float]] = {load: [] for load in loads}
    raw = list[tuple[str, str, int, str]]()
    for round_ in range(ROUNDS + 1):
        for load in [*loads][round_:] + [*loads][:round_]:
            began = time.perf_counter()
            ran(binary, *loads[load])
            took = 1000 * (time.perf_counter() - began)
            raw.append((*load, round_, f"{took:.2f}"))
            if round_:
                times[load].append(took)
    table = ["load | way | ms of the process: median (range) | allocated MB | largest live MB"]
    for (what, way), (program, lines) in loads.items():
        done = subprocess.run([str(binary), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input="".join(f"{line}\n" for line in [program, *lines]), capture_output=True, text=True, timeout=600)
        live = max((int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M)), default=0)
        allocated = re.search(r"([\d,]+) bytes allocated", done.stderr)
        if done.returncode != 0 or allocated is None:
            fail("no count of the allocation")
        t = times[what, way]
        table.append(f"{what} | {way} | {statistics.median(t):.1f} ({min(t):.1f}-{max(t):.1f}) | {int(allocated[1].replace(',', '')) / 1e6:.1f} | {live / 1e6:.2f}")
    table += ["", "Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1, so after every 64 kB up to the end"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "way", "round (0 is the warm-up)", "ms of the process"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

def fresh(root: Path) -> None:
    for part in ("src", "clients", "ca36i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
    if (HERE / "_build").exists():
        shutil.copytree(HERE / "_build", root / "_build")
    (root / "test" / "refused").mkdir(parents=True)
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


def compiled(root: Path) -> tuple[Path | None, str]:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca36i", capture_output=True, text=True)
    return (root / "out" / "Main" if done.returncode == 0 else None), done.stdout + done.stderr


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name) / "0"
        fresh(root)
        binary, output = compiled(root)
        if binary is None:
            fail(f"the program isn't compiled: {output[-3000:]}")
        if sys.argv[1] == "measure":
            measure(binary, Path(sys.argv[2]))
            return
        sessions(binary)
        damaged(binary)

        def one(n: int) -> str:
            copy = Path(name) / str(n + 1)
            shutil.copytree(root, copy)
            return changed(CHANGES[n], copy, binary)
        with ThreadPoolExecutor(3) as pool:
            print("\n".join(pool.map(one, range(len(CHANGES)))))
        closure(binary)


if __name__ == "__main__":
    main()
