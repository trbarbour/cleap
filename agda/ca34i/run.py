#!/usr/bin/env python3
"""Step CA34I, compiled (doc/reports/REPORT-CA34I.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34i/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34i/run.py measure DIRECTORY'   # part 6: raw.csv and times.txt

1. The bytes. The coins through CA34I.Driver beside the landed saved/Main, and the guide's own files, as step 7 prints them, beside
   the same files with their part 3 replaced by two lines for the driver. For each request, both write the same.
2. The replies are those of a second account, written here: arithmetic for the answers, and a judge of texts.
3. A search is stopped and goes on in other processes, on both stores, with the check divided, and with too few calls.
4. The program is changed: an old text is refused, and taken again once the change is undone.
5. What is compiled into each program, and how many lines the user of each writes. Then the adoption is tried on a copy.
6. Times of the driver beside the landed program.
Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
GUIDE: Final = HERE.parent / "doc" / "GETTING-STARTED-AGDA.md"
sys.dont_write_bytecode = True
SYMBOLS: Final = "0123456789."
NONE: Final = "not a request\n"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34i: {message}")


def ran(program: Path, text: str) -> str:
    done = subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{text[:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout


# The programs -------------------------------------------------------------------------------------------------------------------

def blocks() -> dict[str, str]:
    """The guide's files for the connector problem, by name."""
    text = GUIDE.read_text()
    return {name: body for name, body in re.findall(r"^cat > (\S+) <<'(?:AGDA|LIB)'\n(.*?)^(?:AGDA|LIB)\n", text, re.M | re.S)}


def fresh(root: Path) -> None:
    for part in ("src", "clients", "saved", "ca34i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
    if (HERE / "_build").exists():
        shutil.copytree(HERE / "_build", root / "_build")
    (root / "test" / "refused").mkdir(parents=True)
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


USER: Final = """fill-client : Client
fill-client = record { queries = fills ; width = 3 ; fits = λ { (fill _ _ _) → refl } ; parts = pair }

reply : String → String
reply = one-line (short-form 90) fill-client
"""


def shortened(saved: str) -> str:
    """The guide's StockSaved with the driver in place of part 3, and without the imports that only part 3 needs."""
    head, _ = saved.split("-- 3. Requests")
    for line in ("Asking using (number; _&_)", "CA11J.RoundsStores using (list)", "CA22M.Client using (Event)", "CA22M.Program using (events; only; words)", "Saved.Header using (as-stored)",
                 "Saved.Program using (letters; symbols; reason; line)", "Agda.Builtin.Char using (Char)", "Agda.Builtin.String using (String; primStringToList; primStringFromList)"):
        if f"open import {line}\n" not in head:
            fail(f"the guide has changed: no import of {line}")
        head = head.replace(f"open import {line}\n", "")
    return head.replace("open import Stock\n", "open import Agda.Builtin.String using (String)\nopen import CA34I.Driver using (Client; pair; one-line; short-form)\nopen import Stock\n") + "-- 3. The driver\n" + USER


def install(root: Path, short: bool) -> None:
    files = blocks()
    (root / "stock-saved").mkdir()
    (root / "clients" / "Stock.agda").write_text(files["clients/Stock.agda"])
    saved = files["clients/StockSaved.agda"]
    (root / "clients" / "StockSaved.agda").write_text(shortened(saved) if short else saved)
    (root / "stock-saved" / "stock-saved.agda-lib").write_text(files["stock/stock.agda-lib"].replace("name: stock", "name: stock-saved"))
    (root / "stock-saved" / "Main.agda").write_text(files["stock-saved/Main.agda"])


def compiled(root: Path, folder: str, main: str = "Main") -> Path:
    out = root / f"out-{folder}-{main}"
    done = subprocess.run(["agda", "--compile", f"--compile-dir={out}", "--ghc-flag=-rtsopts", f"{main}.agda"], cwd=root / folder, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{folder}/{main} isn't compiled: {done.stdout[-3000:]}{done.stderr}")
    return out / main


# The second account --------------------------------------------------------------------------------------------------------------

def residue(text: str) -> int:
    value = 0
    for symbol in text:
        value = 11 * value + SYMBOLS.index(symbol)
    return value % 97


def closed(numbers: list[int]) -> str:
    body = "".join(f"{n}." for n in numbers)
    return body + next(f"{c}." for c in range(1000) if residue(f"{body}{c}.") == 1)


def judged(print_: int, query: list[int], limit: int, wanted: int | None, text: str) -> tuple[int, int] | str:
    """The first limit and the number of transitions, or why the text is refused."""
    if len(text) > limit:
        return "too long"
    if not re.fullmatch(r"((0|[1-9][0-9]*)\.)+", text):
        return "malformed"
    ns, k = [int(n) for n in text.split(".")[:-1]], len(query)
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
    if ns[3:3 + k] != query:
        return "other query"
    if len(ns) != 6 + k or closed(ns[:-1]) != text:
        return "malformed"
    return (ns[3 + k], ns[4 + k]) if wanted in (None, ns[3 + k]) else "other first limit"


def solutions(kind: str, query: list[int]) -> list[str]:
    t, b, c = query[-3:]
    if kind == "coins" and query[0] == 2:       # the guard tests a draw of its own
        return sorted(f"{x},{y}" for x in range(b + 1) for z in range(b + 1) for y in range(c + 1) if z + 2 * y == t)
    price = 2 if kind == "coins" else 4
    return sorted(f"{x},{y}" for x in range(b + 1) for y in range(c + 1) if x + price * y == t)


# 1 to 3 -------------------------------------------------------------------------------------------------------------------------

def spoiled(seed: random.Random, line: str) -> str:
    """One mistake somewhere: a word missing, twice, exchanged or replaced, or one character."""
    ws, at = line.split(" "), 0
    how, at = seed.randrange(6), seed.randrange(len(ws))
    if how == 0:
        del ws[at]
    elif how == 1:
        ws.insert(at, ws[at])
    elif how == 2:
        ws[at] = seed.choice(["", "-", "x", "7", "n", "o", "a", "l", "c", "p1", "p1,", "a", "a5x", "1.", "007", "é"])
    elif how == 3 and at:
        ws[at - 1], ws[at] = ws[at], ws[at - 1]
    else:
        i = seed.randrange(len(line))
        return line[:i] + seed.choice(["", seed.choice("0123456789.,-nolacp x")]) + line[i + 1:]
    return " ".join(ws)


def told(calls: list[int], number: int) -> list[str]:
    out = []
    for call in calls:
        number = max(0, number - call)
        out.append(f"missing {number}" if number else "there")
    return out


def begun(kind: str, store: str, query: list[int], first: int, events: list[str]) -> str:
    words = " ".join(map(str, query))
    return " ".join([*(["n", store, words, str(first)] if kind == "coins" else ["n", words]), *events])


def reopened(kind: str, store: str, limit: int, wanted: int | None, query: list[int], text: str, events: list[str]) -> str:
    words = " ".join(map(str, query))
    return " ".join([*(["o", store, str(limit), "-" if wanted is None else str(wanted), words, text] if kind == "coins" else ["o", words, text]), *events])


def compare(kind: str, old: Path, new: Path, many: bool) -> int:
    """Parts 1 to 3 for one problem. `many`: the programs take one request in each line. Otherwise only the first line counts.
    Returns the print."""
    seed, count = random.Random(34), Counter[str]()

    def both(requests: list[str]) -> list[str]:
        """The replies of both programs, which have to be the same. A reply may have several lines."""
        def one(text: str) -> str:
            a, b = ran(old, text), ran(new, text)
            if a != b:
                fail(f"{kind}: {text!r}: {a!r}, and with the driver {b!r}")
            return a
        with ThreadPoolExecutor(4) as pool:
            return list(pool.map(one, [f"{r}\n" for r in requests]))
    zero = [1, 0, 0, 0] if kind == "coins" else [0, 0, 0]
    print_ = int(both([begun(kind, "l", zero, 0, [])])[0].split(".")[2])
    queries = [[1, 5, 5, 3], [2, 3, 2, 2], [1, 9, 2, 2]] if kind == "coins" else [[8, 5, 2], [0, 0, 0], [9, 2, 2]]
    firsts, stores = ((0, 3) if kind == "coins" else (0,)), ("lc" if kind == "coins" else "l")
    going: list[tuple[str, str]] = []
    lines: list[str] = []
    for query in queries:
        for first in firsts:
            for page in ("p1,1000", "p2,7"):
                requests = [page] * 60
                shown = both([begun(kind, "l", query, first, requests)])[0].splitlines()[:-1]
                requests = requests[:next(i for i, line in enumerate(shown) if line.endswith("exhausted")) + 1]
                whole = both([begun(kind, stores[-1], query, first, requests)])[0].splitlines()
                shown, last = whole[:-1], whole[-1]
                made = [int(line.split("| ")[1].split()[0]) for line in shown]
                if sorted(a for line in shown for a in line.split("|")[0].split()) != solutions(kind, query):
                    fail(f"{kind} {query}: {shown}, and arithmetic has {solutions(kind, query)}")
                for at in sorted({0, 1, len(shown) // 2, len(shown)}):
                    number = made[at - 1] if at else 0
                    line = begun(kind, "l", query, first, requests[:at])
                    text = closed([1, 1, print_, *query, first, number])
                    going.append((line, "".join(f"{x}\n" for x in [*shown[:at], text])))
                    lines += [line, reopened(kind, "l", 90, None, query, text, [f"a{number}", *requests[at:]])]
                    for store in stores:
                        for calls in ([number], [number // 2, number], [number // 3, number // 3, number]):
                            events = [*(f"a{c}" for c in calls), *requests[at:]]
                            going.append((reopened(kind, store, 90, None, query, text, events), "".join(f"{x}\n" for x in [*told(calls, number), *shown[at:], last])))
                        if number > 1:
                            going.append((reopened(kind, store, 90, None, query, text, [f"a{number - 1}", page]), "missing 1\nmissing 1\nno text\n"))
                            count["with too few calls"] += 1
    for (line, want), got in zip(going, both([line for line, _ in going]), strict=True):
        if got != want:
            fail(f"{kind}: {line}: {got!r}, and the account has {want!r}")
    count["processes that begin or go on"] = len(going)
    # Texts: right ones, damaged ones, those of others, and limits
    texts: list[tuple[str, str]] = []
    for query in queries:
        for number in (7, 12345):
            text = closed([1, 1, print_, *query, 0, number])
            others = [text, *(text[:i] + s + text[i + 1:] for i in range(len(text)) for s in (SYMBOLS if many else seed.choice(SYMBOLS))), *(text[:i] + text[i + 1:] for i in range(len(text)))]
            others += [closed(ns) for ns in ([2, 1, print_, *query, 0, number], [1, 2, print_, *query, 0, number], [1, 1, print_ + 1, *query, 0, number], [1, 1, print_, *query[:-1], query[-1] + 1, 0, number],
                                             [1, 1, print_, *query, number], [1, 1, print_, *query, 0, 0, number])]
            for other in others:
                if other:
                    limits: list[tuple[int, int | None]] = [(90, None), (90, 0), (90, 1), (len(text) - 1, None)] if kind == "coins" else [(90, None)]
                    for limit, wanted in limits:
                        verdict = judged(print_, query, limit, wanted, other)
                        reply = f"{verdict}\n" if isinstance(verdict, str) else "no text\n" if verdict[1] else other + "\n"
                        texts.append((reopened(kind, "l", limit, wanted, query, other, []), reply))
                        count[f"text: {verdict if isinstance(verdict, str) else 'opened'}"] += 1
                        if kind == "coins":
                            shown_verdict = verdict if isinstance(verdict, str) else f"admitted {verdict[0]} {verdict[1]}"
                            texts.append((f"a {limit} {'-' if wanted is None else wanted} {' '.join(map(str, query))} {other}", f"{shown_verdict}\n"))
    lines += [line for line, _ in seed.sample(texts, 100)]
    if many:                                                    # all in one process
        got = both(["\n".join(line for line, _ in texts)])[0]
        if got != "".join(reply for _, reply in texts):
            fail(f"{kind}: the judge disagrees")
    else:
        for (line, reply), got in zip(texts, both([line for line, _ in texts]), strict=True):
            if got != reply:
                fail(f"{kind}: {line}: {got!r}, and the judge has {reply!r}")
    # Spoiled requests, and input that isn't a line
    bad = [spoiled(seed, spoiled(seed, line) if seed.random() < 0.3 else line) for line in seed.choices(lines, k=20000 if many else 3000)]
    bad = [line for line in bad if not re.search(r"\d{5,}(?![\d.])", re.sub(r"\S*\.\S*", "", line))]            # no long searches
    if many:
        for i in range(0, len(bad), 500):
            both(["\n".join(bad[i:i + 500])])
    got_all = both(bad if not many else bad[:1000])
    count["spoiled requests"] = len(bad)
    count["of the ones run alone, not a request"] = sum(got == NONE for got in got_all)
    for text in ("", "\n", "\n\n", lines[0], f"{lines[0]}\n{lines[1]}", f"{lines[0]}\n\n{lines[1]}\n", f"\r\n{lines[0]}\r\n", f" {lines[0]} \n", "x" * 5000):
        if ran(old, text) != ran(new, text):
            fail(f"{kind}: {text[:60]!r} differs")
        count["inputs of other shapes"] += 1
    print(f"{kind}: the driver writes the same bytes as {'the landed program' if many else 'the program of the guide'}")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")
    return print_


# 4 ------------------------------------------------------------------------------------------------------------------------------

def changed(root: Path, before: dict[str, int], new: dict[str, Path]) -> None:
    """The guide's change, two units of connector, and one in the coins' source."""
    stock, coin = root / "clients" / "Stock.agda", root / "clients" / "CA11H" / "Workload.agda"
    def change(path: Path, old: str, new_: str) -> None:
        source = path.read_text()
        if source.count(old) != 1:
            fail(f"{path.name} has changed, so this test has to change too")
        path.write_text(source.replace(old, new_))
    change(stock, "+ y))) (pair", "+ (y + y)))) (pair")
    change(stock, "(4 , 0) ∷ (0 , 1) ∷ []", "(4 , 0) ∷ []")
    stocks = compiled(root, "stock-saved")
    change(coin, "less (suc n) = n", "less (suc n) = suc n")
    coins = compiled(root, "ca34i")
    for kind, program, query in (("coins", coins, [1, 4, 4, 2]), ("connector", stocks, [4, 4, 2])):
        text = ran(new[kind], begun(kind, "l", query, 0, ["p1,99"]) + "\n").splitlines()[-1]
        number = int(text.split(".")[-3])
        request = reopened(kind, "l", 90, None, query, text, [f"a{number}"]) + "\n"
        if (got := ran(program, request)) != "other program\n" or ran(new[kind], request) != f"there\n{text}\n":
            fail(f"{kind}: the changed program says {got!r}")
        now = int(ran(program, begun(kind, "l", query, 0, []) + "\n").split(".")[2])
        print(f"{kind}: the changed program has another print and says `other program`. The unchanged one takes the text again" if now != before[kind] else fail("one print"))


# 5 ------------------------------------------------------------------------------------------------------------------------------

def modules(program: Path) -> set[str]:
    code = program.parent / "MAlonzo" / "Code"
    return {str(path.relative_to(code))[:-3].replace("/", ".") for path in code.rglob("*.hs")}


def lines_of(text: str) -> int:
    return sum(1 for line in text.splitlines() if line.strip() and not line.strip().startswith("--"))


PROOFS: Final = ("Saved.HeaderRight", "Saved.OpeningRight", "Saved.Controls", "CA22M.Exact", "CA22B.Right", "CA34I.Right", "CA34I.Same", "CA34I.Controls")
OWN: Final = ("Kics", "Search", "Link", "Meaning", "Agda")


def closure(what: str, program: Path) -> None:
    found = modules(program)
    if proofs := found & set(PROOFS):
        fail(f"proofs are compiled into {what}: {proofs}")
    rest = sorted(m for m in found if not m.startswith(OWN))
    print(f"{what}: {len(found)} modules, of them {len(rest)} outside {', '.join(OWN)}: {' '.join(rest)}")


# What Saved.Program has for all queries, by the names that begin its paragraphs
GENERAL: Final = ("letter", "symbol-of", "letters", "symbols", "reason", "verdict", "wanted", "none")
# And what later studies import of the coins' half
KEPT: Final = ("values", "query-of")


def adopted(root: Path) -> None:
    """The proposal, on a copy: Saved.Driver is CA34I.Driver with the general half of Saved.Program, and Saved.Program is the coins' client."""
    saved = root / "clients" / "Saved"
    paragraphs = (saved / "Program.agda").read_text().split("module Saved.Program where")[1].split("\n\n")
    general = [p.strip("\n") for p in paragraphs if p.strip("\n").split(" ")[0] in GENERAL]
    kept = "\n\n".join(p.strip("\n") for p in paragraphs if p.strip("\n").split(" ")[0] in KEPT)
    if len(general) != len(GENERAL):
        fail("Saved.Program has changed, so this trial has to change too")
    driver = (root / "clients" / "CA34I" / "Driver.agda").read_text().replace("CA34I.Driver", "Saved.Driver").replace("open import CA34I.Replies\n", "open import Saved.Replies\n")
    (saved / "Replies.agda").write_text((root / "clients" / "CA34I" / "Replies.agda").read_text().replace("CA34I.Replies", "Saved.Replies"))
    driver = driver.replace("open import Saved.Program using (letters; symbols; reason; verdict; wanted; none)\n", "").replace("CA22B.Text using (Symbol)", "CA22B.Text using (Symbol; end)")
    driver = driver.replace("Saved.Header using (First; as-stored)", "Saved.Header using (First; as-stored; exactly; Refusal; Admitted; refused; admitted)")
    driver = driver.replace("primShowNat)\n", "primShowNat)\nopen Symbol\nopen Refusal\n\n" + "\n\n".join(general) + "\n", 1)
    (saved / "Driver.agda").write_text(driver)
    (saved / "Program.agda").write_text("""{-# OPTIONS --safe --cubical-compatible #-}
module Saved.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA22M.Program using (only)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primShowNat)
open import Saved.Coins
open import Saved.Driver public hiding (values)

coin-client : Client
coin-client = record { queries = coins ; width = 4 ; fits = λ { (payment _ _ _) → refl ; (redrawn _ _ _) → refl } ; parts = pair }

program : String → String
program = every-line whole-form coin-client

""" + kept + "\n")
    stock = root / "clients" / "StockSaved.agda"
    stock.write_text(stock.read_text().replace("CA34I.Driver", "Saved.Driver"))
    print(f"adopted: Saved.Driver has {lines_of(driver)} lines, and Saved.Program {lines_of((saved / 'Program.agda').read_text())}, before {lines_of((HERE / 'clients' / 'Saved' / 'Program.agda').read_text())}")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(programs: dict[str, dict[str, Path]], target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    raw: list[tuple[str, str, int, float]] = []
    table = ["request | program | in one process | elapsed ms: median (range) | allocated MB | largest live MB"]
    loads: list[tuple[str, str, int, str]] = [("coins", "start and stop", 0, "")]
    for kind, query in (("coins", [1, 30, 30, 15]), ("connector", [40, 40, 10])):
        old = programs[kind]["landed"]
        text = ran(old, begun(kind, "l", query, 0, ["p9,20000"]) + "\n").splitlines()[-1]
        number = int(text.split(".")[-3])
        if kind == "coins":
            loads += [(kind, "coins: judge a text", 5000, (f"a 90 - 1 30 30 15 {text}\n") * 5000), (kind, "coins: not a request", 5000, "n l 1 30 30 x 0 p1,9\n" * 5000)]
            loads.append((kind, f"coins: open a text, {number} transitions again, one page", 20, (reopened(kind, "l", 90, None, query, text, [f"a{number}", "p1,99999"]) + "\n") * 20))
            loads.append((kind, "coins: 3,000 empty pages in one search", 1, begun(kind, "l", query, 0, ["p0,9"] * 3000) + "\n"))
        else:
            loads.append((kind, f"connector: open a text, {number} transitions again, one page", 1, reopened(kind, "l", 90, None, query, text, [f"a{number}", "p1,99999"]) + "\n"))
    times: dict[tuple[str, str], list[float]] = {}
    for round_ in range(ROUNDS + 1):
        for kind, what, _, text in loads:
            for way in (("landed", "driver") if round_ % 2 else ("driver", "landed")):
                began = time.perf_counter()
                ran(programs[kind][way], text)
                took = 1000 * (time.perf_counter() - began)
                raw.append((what, way, round_, took))
                if round_:
                    times.setdefault((what, way), []).append(took)
    for kind, what, n, text in loads:
        for way in ("landed", "driver"):
            done = subprocess.run([str(programs[kind][way]), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input=text, capture_output=True, text=True, timeout=600)
            live = max((int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M)), default=0)
            allocated = int(re.search(r"([\d,]+) bytes allocated", done.stderr)[1].replace(",", ""))       # type: ignore[index]
            t = times[what, way]
            table.append(f"{what} | {way} | {n} | {statistics.median(t):.1f} ({min(t):.1f}-{max(t):.1f}) | {allocated / 1e6:.2f} | {live / 1e6:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("request", "program", "round (0 is the warm-up)", "ms of the process"))
        writer.writerows((a, b, c, f"{d:.2f}") for a, b, c, d in raw)
    table += ["", "Agda's own GHC flags and -rtsopts; limits: 600 s, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1"]
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        one, two, three, four = (Path(name) / k for k in "1234")
        for root, short in ((one, False), (two, True)):
            fresh(root)
            install(root, short)
        part = "-- 3. Requests" + blocks()["clients/StockSaved.agda"].split("-- 3. Requests")[1]
        if (HERE / "clients" / "CA34I" / "Guide.agda").read_text().split("-- 3. Requests")[1] != part.split("-- 3. Requests")[1]:
            fail("CA34I.Guide isn't part 3 of the guide")
        with ThreadPoolExecutor(2) as pool:                       # one at a time in each copy
            olds = pool.submit(lambda: (compiled(one, "saved"), compiled(one, "stock-saved")))
            news = pool.submit(lambda: (compiled(two, "ca34i"), compiled(two, "stock-saved"), compiled(two, "ca34i", "Connector")))
        coins_old, guide_old = olds.result()
        coins_new, guide_new, connector = news.result()
        if sys.argv[1] == "measure":
            measure({"coins": {"landed": coins_old, "driver": coins_new}, "connector": {"landed": guide_old, "driver": guide_new}}, Path(sys.argv[2]))
            return
        prints = {"coins": compare("coins", coins_old, coins_new, True), "connector": compare("connector", guide_old, guide_new, False)}
        if ran(connector, "n 4 4 2 p1,99\n").splitlines()[0] != "4,0 | 30 cut":
            fail("ca34i/Connector")
        files = blocks()
        guide, short_ = files["clients/StockSaved.agda"], shortened(files["clients/StockSaved.agda"])
        print(f"the user's lines beside Stock.agda and Main.agda: {lines_of(guide)} in the guide, {lines_of(short_)} with the driver; part 3 alone: {lines_of(part)} and {lines_of(USER)}")
        for what, program in (("coins, landed", coins_old), ("coins, driver", coins_new), ("connector, guide", guide_old), ("connector, driver", guide_new)):
            closure(what, program)
        shutil.copytree(two, three, ignore=shutil.ignore_patterns("out-*"))
        shutil.copytree(two, four, ignore=shutil.ignore_patterns("out-*"))
        adopted(four)
        with ThreadPoolExecutor(2) as pool:
            again = pool.submit(lambda: (compiled(four, "saved"), compiled(four, "stock-saved")))
            pool.submit(changed, three, prints, {"coins": coins_new, "connector": guide_new}).result()
            coins_then, guide_then = again.result()
        for what, program in (("coins, adopted", coins_then), ("connector, adopted", guide_then)):
            closure(what, program)
        requests = "n l 1 4 4 2 0 p1,99\no l 90 - 1 4 4 2 1.1.1. p1,9\na 90 - 1 4 4 2 1.\nx\n"
        if ran(coins_then, requests) != ran(coins_old, requests) or ran(guide_then, "n 4 4 2 p1,99\n") != ran(guide_old, "n 4 4 2 p1,99\n"):
            fail("the adopted programs write something else")
        print("adopted: the same bytes for five requests")
        users = sorted(str(p.relative_to(four)) for p in (four / "clients").rglob("*.agda") if "open import Saved.Program " in p.read_text() and "CA34I" not in p.parts)
        for user in users:
            if subprocess.run(["agda", user], cwd=four, capture_output=True).returncode != 0:
                fail(f"after the adoption {user} is refused")
        print(f"adopted: {len(users)} modules of earlier studies import Saved.Program, and all are accepted: {' '.join(users)}")


if __name__ == "__main__":
    main()
