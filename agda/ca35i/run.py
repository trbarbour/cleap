#!/usr/bin/env python3
"""Step CA35I, compiled (doc/reports/REPORT-CA35I.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35i/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35i/run.py measure DIRECTORY'   # part 5: raw.csv and times.txt

1. A search that never stops beside one that stops after each of its pages and goes on in a new process, on both stores, with the
   check divided, and with pages that a quota cuts. The lines and the last text are the same, and the rows are those of arithmetic.
2. Texts are judged as by a second account of the stored format, written here: right ones, damaged ones, those of other bounds,
   other numbers and other limits. With too few calls, what is missing is told and no page is shown.
3. The program is changed, each time in a copy. A change of what is searched is noticed, also in a module that the client only
   imports. A change of how an answer is written isn't, and neither is one in a query beside it.
4. What is compiled in, and how many lines the client has.
5. Times, allocation and live data: never stopped, stopped once, and stopped after each page.
Needs `agda` of the study's pin on the PATH, and works on copies.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
SYMBOLS: Final = "0123456789."
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35i: {message}")


def ran(program: Path, lines: list[str]) -> str:
    done = subprocess.run([str(program)], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{lines[0][:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout


# The second account --------------------------------------------------------------------------------------------------------------

def residue(text: str) -> int:
    value = 0
    for symbol in text:
        value = 11 * value + SYMBOLS.index(symbol)
    return value % 97


def closed(numbers: list[int]) -> str:
    body = "".join(f"{n}." for n in numbers)
    return body + next(f"{c}." for c in range(1000) if residue(f"{body}{c}.") == 1)


def text_of(print_: int, query: Bundle, first: int, number: int) -> str:
    return closed([1, 1, print_, *query, first, number])


def judged(print_: int, query: Bundle, limit: int, wanted: int | None, text: str) -> str:
    if len(text) > limit:
        return "too long"
    if not re.fullmatch(r"((0|[1-9][0-9]*)\.)+", text):
        return "malformed"
    ns = [int(n) for n in text.split(".")[:-1]]
    if ns[0] != 1:
        return "other format"
    if len(ns) < 3:
        return "malformed"
    if residue(text) != 1:
        return "damaged"
    if ns[1] != 1:
        return "other counting"
    if ns[2] != print_:
        return "other program"
    if tuple(ns[3:6]) != query:
        return "other query"
    if len(ns) != 9 or closed(ns[:-1]) != text:
        return "malformed"
    return f"admitted {ns[6]} {ns[7]}" if wanted in (None, ns[6]) else "other first limit"


def solutions(query: Bundle) -> list[str]:
    b, t, c = query
    return sorted(f"{x + y},{z}" for x in range(b + 1) for y in range(x + 1) for z in range(c + 1) if x + 2 * y + 1 + 3 * z == t)


def words(query: Bundle) -> str:
    return " ".join(map(str, query))


def number_in(line: str) -> int:
    return int(line.split("| ")[1].split()[0])


def rows_in(lines: list[str]) -> list[str]:
    return [row for line in lines if "|" in line for row in line.split("|")[0].split()]


def countdown(calls: list[int], number: int) -> list[str]:
    out = []
    for call in calls:
        number = max(0, number - call)
        out.append(f"missing {number}" if number else "there")
    return out


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

def print_of(program: Path) -> int:
    return int(ran(program, ["n l 0 0 0 0"]).split(".")[2])


def going_on(program: Path) -> None:
    print_, count, work = print_of(program), Counter[str](), list[tuple[str, str]]()
    for query in ((2, 7, 2), (1, 4, 1), (0, 1, 0), (0, 0, 0), (2, 14, 2), (4, 12, 3)):
        for first in (0, 3, 9):
            for page in ("p1,1000", "p2,7", "p9,1000000"):
                pages = [page] * 400
                shown = ran(program, [f"n l {words(query)} {first} {' '.join(pages)}"]).splitlines()[:-1]
                pages = pages[:next(i for i, line in enumerate(shown) if line.endswith("exhausted")) + 1]
                *shown, last = ran(program, [f"n l {words(query)} {first} {' '.join(pages)}"]).splitlines()
                if sorted(rows_in(shown)) != solutions(query):
                    fail(f"{query} from {first}: {shown}, and arithmetic has {solutions(query)}")
                for at in sorted({0, 1, len(shown) // 2, len(shown)}):
                    number = number_in(shown[at - 1]) if at else 0
                    text = text_of(print_, query, first, number)
                    work.append((f"n c {words(query)} {first} {' '.join(pages[:at])}".rstrip(), "".join(f"{x}\n" for x in [*shown[:at], text])))
                    count["places"] += 1
                    count["places after a cut page without a row"] += bool(at and shown[at - 1].startswith("| ") and shown[at - 1].endswith("cut"))
                    for store in "lc":
                        for calls in ([number], [number // 2, number], [number // 3, number // 3, number]):
                            events = " ".join([*(f"a{call}" for call in calls), *pages[at:]])
                            work.append((f"o {store} 90 - {words(query)} {text} {events}", "".join(f"{x}\n" for x in [*countdown(calls, number), *shown[at:], last])))
                            count["processes that went on"] += 1
                        if number:
                            short = number - 1
                            work.append((f"o {store} 90 - {words(query)} {text} a{short} {page}", "missing 1\nmissing 1\nno text\n"))
                            count["with one call too few"] += 1

    def compare(item: tuple[str, str]) -> None:                 # each request in a process of its own
        if (got := ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print("a search that stopped shows what the one that never stopped shows")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")


def judging(program: Path) -> None:
    print_, lines, wants, verdicts = print_of(program), list[str](), list[str](), Counter[str]()
    for query, first, number in (((2, 7, 2), 0, 47), ((20, 60, 20), 3, 122062), ((0, 0, 0), 0, 0)):
        text, (b, t, c) = text_of(print_, query, first, number), query
        others = [text, *(text[:i] + s + text[i + 1:] for i in range(len(text)) for s in SYMBOLS), *(text[:i] + text[i + 1:] for i in range(len(text)))]
        others += [text_of(print_, q, first, number) for q in ((b + 1, t, c), (b, t + 1, c), (b, t, c + 1), (t, b, c + 1))]
        others += [text_of(print_ + 1, query, first, number), text_of(print_, query, first, number + 1), text_of(print_, query, first + 1, number)]
        others += [closed(ns) for ns in ([2, 1, print_, *query, first, number], [1, 2, print_, *query, first, number], [1, 1, print_, b, t, first, number], [1, 1, print_, *query, first])]
        for other in filter(None, others):
            for limit, wanted in ((90, None), (90, first), (len(text) - 1, None)):
                lines.append(f"a {limit} {'-' if wanted is None else wanted} {words(query)} {other}")
                wants.append(judged(print_, query, limit, wanted, other))
                verdicts[wants[-1].split(" ")[0] if wants[-1].startswith("admitted") else wants[-1]] += 1
    for line, want, said in zip(lines, wants, ran(program, lines).splitlines(), strict=True):
        if want != said:
            fail(f"{line}: {said!r}, and the second account has {want!r}")
    print(f"{len(lines)} texts judged as by the second account: {', '.join(f'{n} {what}' for what, n in sorted(verdicts.items()))}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Change:
    what: str
    file: str
    old: str
    new: str
    noticed: bool


SOURCE: Final = "clients/CA19F/Queries.agda"
CHANGES: Final = (
    Change("y at most b, in the source", SOURCE, "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn", "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ fresh (upTo b) inn", True),
    Change("the bounds exchanged where the client calls it", "clients/CA35I/Bundles.agda", "(numᴸ b) (numᴸ t) (numᴸ c)", "(numᴸ c) (numᴸ t) (numᴸ b)", True),
    Change("another query of the same module", SOURCE, "(minus t (x ×ⁿ y))", "(minus t (y ×ⁿ x))", False),
    Change("an answer written the other way round", "clients/CA35I/Program.agda", "parts = pair", "parts = λ { (n , m) → pair (m , n) }", False))


def changed(change: Change, root: Path, original: Path) -> str:
    path = root / change.file
    if path.read_text().count(change.old) != 1:
        fail(f"{change.what}: {change.file} has changed, so this test has to change too")
    path.write_text(path.read_text().replace(change.old, change.new))
    program = compiled(root)
    text = ran(original, ["n l 2 7 2 0 p1,99"]).splitlines()[-1]
    request = f"o l 90 - 2 7 2 {text} a{text.split('.')[-3]} p9,9999"
    was, now = ran(original, [request]), ran(program, [request])
    if (now == "other program\n") != change.noticed or (print_of(program) != print_of(original)) != change.noticed:
        fail(f"{change.what}: {now!r}")
    return f"changed: {change.what}: {'other program' if change.noticed else 'the text is taken, and the reply is ' + ('the same' if now == was else f'{now.splitlines()[1]!r} in place of {was.splitlines()[1]!r}')}"


# 4 ------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA35I.Right", "CA35I.Whole", "CA35I.Controls", "Saved.RepliesRight", "Saved.OpeningRight", "Saved.HeaderRight", "CA22M.Exact", "CA11J.RoundsCertified", "CA19F.ClientRight", "CA29A.Clients")


def closure(program: Path) -> None:
    code = program.parent / "MAlonzo" / "Code"
    found = {str(path.relative_to(code))[:-3].replace("/", ".") for path in code.rglob("*.hs")}
    if proofs := found & set(PROOFS):
        fail(f"proofs are compiled in: {proofs}")
    print(f"compiled in: {len(found)} modules, no proof. Of CA19F: {', '.join(sorted(m for m in found if m.startswith('CA19F')))}")
    for name in ("Bundles", "Program"):
        lines = [line for line in (HERE / "clients" / "CA35I" / f"{name}.agda").read_text().splitlines() if line.strip() and not line.startswith(("--", "{-#", "module", "open"))]
        print(f"the client's own lines in {name}, without comments and imports: {len(lines)}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    print_ = print_of(program)
    shown = ran(program, [f"n l {words(query)} 0 {' '.join(['p10,9999999'] * 20)}"]).splitlines()[:-1]
    numbers = [number_in(line) for line in shown[:next(i for i, line in enumerate(shown) if line.endswith("exhausted")) + 1]]
    all_, half = numbers[-1], numbers[len(numbers) // 2]

    def reopened(number: int, events: str) -> str:
        return f"o l 90 - {words(query)} {text_of(print_, query, 0, number)} a{number} {events}".rstrip()
    each = " ".join(["p10,9999999"] * len(numbers))
    loads: dict[str, tuple[int, list[str]]] = {
        "start and stop": (0, []),
        f"never stopped, {len(numbers)} pages of 10": (all_, [f"n l {words(query)} 0 {each}"]),
        "stopped once in the middle, second part": (all_, [reopened(half, " ".join(["p10,9999999"] * (len(numbers) - len(numbers) // 2 - 1)))]),
        "only made again, to the end": (all_, [reopened(all_, "")]),
        f"stopped after each page, {len(numbers)} requests": (sum(numbers), [f"n l {words(query)} 0 p10,9999999", *(reopened(n, "p10,9999999") for n in numbers[:-1])])}
    times: dict[str, list[float]] = {load: [] for load in loads}
    raw: list[tuple[str, int, str]] = []
    for round_ in range(ROUNDS + 1):
        at = round_ % len(loads)
        for load in [*loads][at:] + [*loads][:at]:
            began = time.perf_counter()
            ran(program, loads[load][1])
            took = 1000 * (time.perf_counter() - began)
            raw.append((load, round_, f"{took:.2f}"))
            if round_:
                times[load].append(took)
    table = ["load | transitions | ms of the process: median (range) | allocated MB | largest live MB"]
    for load, (transitions, lines) in loads.items():
        done = subprocess.run([str(program), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=600)
        live = max((int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M)), default=0)
        allocated = re.search(r"([\d,]+) bytes allocated", done.stderr)
        if allocated is None:
            fail("no count of the allocation")
        t = times[load]
        table.append(f"{load} | {transitions} | {statistics.median(t):.1f} ({min(t):.1f}-{max(t):.1f}) | {int(allocated[1].replace(',', '')) / 1e6:.1f} | {live / 1e6:.2f}")
    table += ["", "Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "round (0 is the warm-up)", "ms of the process"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

def fresh(root: Path) -> None:
    for part in ("src", "clients", "ca35i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
    if (HERE / "_build").exists():
        shutil.copytree(HERE / "_build", root / "_build")
    (root / "test" / "refused").mkdir(parents=True)
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


def compiled(root: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca35i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the program isn't compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name) / "0"
        fresh(root)
        program = compiled(root)
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        going_on(program)
        judging(program)

        def one(n: int) -> str:
            copy = Path(name) / str(n + 1)
            shutil.copytree(root, copy)
            return changed(CHANGES[n], copy, program)
        with ThreadPoolExecutor(4) as pool:
            print("\n".join(pool.map(one, range(len(CHANGES)))))
        closure(program)


if __name__ == "__main__":
    main()
