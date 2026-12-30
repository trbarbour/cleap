#!/usr/bin/env python3
"""Step CA34N: CA32I's and CA33I's way back from a saved text with the fuel compared by the builtin `_==_`, compiled (doc/reports/REPORT-CA34N.md).
CA31I's `same-nat` is that builtin since the step was adopted, so their own ways back are as fast as this step's. The former comparison is CA34N.Before's.
Run by hand; the study's check covers agda/clients/CA34N and agda/test/refused/CA34N.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py check'                 the calls, the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py record'                the same, but write agda/ca34n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34n/run.py live'                  the most live data of one run each
    python3 agda/ca34n/run.py table <raw.csv>                                            the summary, from the raw samples

The requests, the places, the changed texts and what each should get are those of the accounts in agda/ca32i/run.py and agda/ca33i/run.py, which have
their own writers and strict readers. The letters of the requests are explained in agda/clients/CA34N/Program.agda. Every run has a limit for time and heap.
"""
import csv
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
from collections.abc import Iterator, Sequence
from dataclasses import replace
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34n" / "recorded.txt"
LIMIT, HEAP = 300, "-M2g"                                # seconds and bytes of one run
BIG: Final = 10**9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34n: {message}")


def run(program: Path, lines: Sequence[str], *flags: str, counts: Path | None = None) -> list[str]:
    """What is printed for each line, by one new process"""
    try:
        done = subprocess.run([program, "+RTS", HEAP, *flags, "-RTS"], input="\n".join(lines), capture_output=True, text=True, timeout=LIMIT, env={**os.environ, "HPCTIXFILE": str(counts or program.parent / "all.tix")})
    except subprocess.TimeoutExpired:
        fail(f"{lines[0][:200]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0][:200]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def same(program: Path, asked: Sequence[tuple[str, str]]) -> None:
    for (line, want), got in zip(asked, run(program, [line for line, _ in asked]), strict=True):
        if got.strip() != want.strip():
            fail(f"{line[:2000]}: the program prints {got[:500]!r}; expected {want[:500]!r}")


# ---------------------------------------------------------------------------------------------------------------------
# One block with one name, no guard, and one term that shows it. So the answers are 0 and 1. The place is the first row.

def one(fuel: int, place: bool = True) -> str:
    return f"1.1.0.1.1.1.0.1.2.{fuel}.0.0." + ("1.0." if place else "0.")


def several(fuel: int) -> str:
    return f"2.1.0.1.1.1.0.1.2.{fuel}.0.2." + "0.1.0." * 2   # the same place twice


def back(way: str, mine: int, theirs: int) -> tuple[str, str]:
    """A request with the fuel `mine` and a text with `theirs`, and what should be printed, by hand"""
    right = mine == theirs or way == "s"
    match way:
        case "r" | "n" | "s":
            return f"{way} 9. {one(mine, False)} {one(theirs)}", "e 0.1." if right else "other run"
        case "m" | "o":
            return f"{way} 9. {one(mine, False)} {several(theirs)}", "e 0.1.;e 0.1.;" if right else "other run"
        case "d":
            return f"d {one(theirs)}", "read"
        case "e":
            return f"e {several(theirs)}", "read"
        case _:
            return f"{way} {theirs}. {mine}.", "same" if right else "other"


# ---------------------------------------------------------------------------------------------------------------------
# The generated calls

def reached(code: Path, start: str) -> dict[str, str]:
    """All functions that the generated code of `start` can reach, with their code"""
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
    seen = {k for k, t in text.items() if t.startswith(f"{start}\n")}
    if len(seen) != 1:
        fail(f"{start} is there {len(seen)} times")
    todo = list(seen)
    while todo:
        here = todo.pop()
        for call in re.finditer(r"(?:MAlonzo\.Code\.([\w.]+?)\.)?(?<![\w'])(du?_[^\s()]+)", text[here]):
            if (next_one := place.get((call[1] or here[0], call[2]))) and next_one not in seen:
                seen.add(next_one)
                todo.append(next_one)
    return {name: body for name, _, body in (text[k].partition("\n") for k in seen)}


def calls(root: Path) -> Iterator[str]:
    code = root / "out" / "MAlonzo" / "Code"
    yield "functions of the generated code that a way back can reach, and how CA31I.Place.same-nat compares if it is one of them"
    for start, has in (("CA32I.Saved._.restore", True), ("CA34N.Restore._.restore", False), ("CA33I.Together._.opened", True), ("CA34N.Restore._.opened", False)):
        found = reached(code, start)
        if ("CA31I.Place.same-nat" in found) != has:
            fail(f"{start}: same-nat is expected to be {'there' if has else 'gone'}")
        if has and ("eqInt" not in found["CA31I.Place.same-nat"] or "subInt" in found["CA31I.Place.same-nat"]):
            fail(f"same-nat isn't the builtin: {found['CA31I.Place.same-nat']}")
        yield f"  {start}: {len(found)}, {'same-nat is eqInt' if has else 'without same-nat'}; {sum('eqInt' in body for body in found.values())} functions call eqInt"


def readable(name: str) -> str:
    return re.sub(r"\\?'(\d+)\\?'", lambda c: chr(int(c[1])), re.sub(r"^du?_", "", name))


def entered(root: Path, way: str, mine: int, theirs: int) -> dict[str, int]:
    """How often each function was entered"""
    line, want = back(way, mine, theirs)
    with tempfile.TemporaryDirectory() as name:
        if (got := run(root / "out" / "Main", [line], counts=Path(name) / "one.tix")[0].strip()) != want:
            fail(f"{line}: the program prints {got!r}; expected {want!r}")
        ticked = (Path(name) / "one.tix").read_text()
    found: dict[str, int] = {}
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca34n" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                found[f"{module}.{readable(top[1])}"] = found.get(f"{module}.{readable(top[1])}", 0) + int(n)
    return found


def grown(root: Path) -> Iterator[str]:
    yield "functions that are entered more often for a larger fuel, with both counts; all others are entered equally often"
    names = {"r": "CA32I", "n": "this step, one place", "m": "CA33I", "o": "this step, several places", "u": "the former comparison alone"}
    for way, who in names.items():
        few, many = (1000, 3000) if way == "u" else (BIG, 3 * BIG)
        for what, more in (("equal", 0), ("the text's one larger", 1)):
            before, after = entered(root, way, few, few + more), entered(root, way, many, many + more)
            rest = ", ".join(f"{f} {before.get(f, 0)} {after.get(f, 0)}" for f in sorted(before.keys() | after.keys()) if before.get(f, 0) != after.get(f, 0))
            if bool(rest) != (way == "u"):
                fail(f"{who}, {what}: {rest}")
            yield f"  {who}, {few:,} and {many:,}, {what}: {rest or 'none'}"


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


def ending(want: str) -> str:
    """The refusal, or that a state was given"""
    return want if want in ("malformed", "other version", "other plan", "other run", "no such place") else "accepted"


def compared(program: Path) -> Iterator[str]:
    rng = random.Random(3440)
    many = landed("ca33i")
    single = many.saving
    asked: list[tuple[str, str]] = []
    ends: Counter[str] = Counter()

    def ask(way: str, old: str, request: str, text: str, k: int, want: str) -> None:
        asked.extend(((f"{way} {k}. {request} {text}", want), (f"{old} {k}. {request} {text}", want)))
        ends[f"{'one place' if way == 'n' else 'several'}, {ending(want)}"] += 1

    for r in single.small():
        found = single.every_place(r)
        if not found:
            continue
        p, k = rng.choice(found), rng.choice((1, 2, 1000))
        s = single.Saved(1, r, p.choices, p.row)
        t = single.text(s)
        at = rng.randrange(len(t))
        flipped = tuple(1 - b if x == 0 else b for x, b in enumerate(p.row))
        texts = [t, t[:at], t[:at] + rng.choice("0123456789.") + t[at + 1:], single.text(replace(s, version=2)), single.text(replace(s, row=flipped)), single.text(replace(s, request=replace(r, plan=single.altered(rng, r.plan)))),
                 *(single.text(replace(s, request=replace(r, fuel=f))) for f in {r.fuel + 1, max(r.fuel, 1) - 1, 0}), single.text(replace(s, request=replace(r, given=(("11111", 1), *r.given))))]
        for new in texts:
            ask("n", "r", single.asking(r), new, k, single.expected(r, found, new, k))
    alone = len(asked) // 2
    for c in many.cases_of(rng):
        t = many.text(c.bundle)
        for caller, new in ((c.caller, t), *((caller, new) for _, caller, new in rng.sample(list(many.changes(rng, c, t)), 3))):
            ask("o", "m", many.asking(caller.request), new, c.k, caller.opened(new, c.k) or "")
    same(program, asked)
    if any(ends[f"{kind}, {end}"] == 0 for kind in ("one place", "several") for end in ("accepted", "malformed", "other version", "other plan", "other run")):
        fail(f"the cases are too weak: {ends}")
    yield f"compared: {alone} texts of one place and {len(asked) // 2 - alone} of several, right and changed ones, each with the old and the new way back; all replies are the account's"
    yield from (f"  {end}: {n}" for end, n in sorted(ends.items()))

    # The same requests with a large fuel. The account doesn't walk either.
    sizes = (0, 1, BIG - 1, BIG, BIG + 1)
    large: list[tuple[str, str]] = []
    for r in rng.sample(list(single.small()), 200):
        for mine in sizes:
            q = replace(r, fuel=mine)
            found = single.every_place(q)
            # A place of the request with the most fuel. With 0 or 1 it may not be paid for.
            if not (all_places := single.every_place(replace(r, fuel=BIG))):
                continue
            p = rng.choice(all_places)
            caller = many.Caller.of(q)
            for theirs in sizes:
                t = single.text(single.Saved(1, replace(r, fuel=theirs), p.choices, p.row))
                large.extend((f"{way} 2. {single.asking(q)} {t}", single.expected(q, found, t, 2)) for way in "nr")
                b = many.text(many.Bundle(many.VERSION, replace(r, fuel=theirs), (many.Spot(p.choices, p.row),) * 2))
                large.extend((f"{way} 2. {single.asking(q)} {b}", caller.opened(b, 2)) for way in "om")
    same(program, large)
    yield f"compared: {len(large)} texts with fuels of {', '.join(f'{x:,}' for x in sizes)}, each against each, half of them with the old ways back; " + ", ".join(f"{end} {n}" for end, n in sorted(Counter(ending(w) if "-;" not in w else "no such place" for _, w in large).items()))
    tiny = [back(way, mine, theirs) for way in "nobrm" for mine in sizes[2:] for theirs in sizes]
    same(program, tiny)
    yield f"compared: {len(tiny)} replies for one name, with results written by hand"
    wrong = [" ", "n", "n 1.", f"n 1. {one(5)}", f"o x {one(5)} {one(5)}", "b 1.", "d", "q 1. 1."]
    if refused := [line for line in run(program, wrong) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    yield f"refused: {len(wrong)} malformed requests"


# ---------------------------------------------------------------------------------------------------------------------
# Times

WAYS: Final = {"r": "one place, CA32I", "n": "one place, this step", "s": "one place, nothing compared", "d": "one place, only read", "m": "two places, CA33I", "o": "two places, this step", "e": "two places, only read", "u": "the former comparison alone", "b": "_==_ alone"}
type Job = tuple[str, str]


def jobs() -> dict[Job, tuple[list[str], list[str]]]:
    """The lines of one process, and what it should print"""
    found: dict[Job, tuple[list[str], list[str]]] = {("nothing", "-"): ([], [])}
    for what, mine, theirs in (("1,000, equal", 1000, 1000), ("10^6, equal", 10**6, 10**6), ("10^9, equal", BIG, BIG), ("10^9, the text's one larger", BIG, BIG + 1), ("10^9, the text's one smaller", BIG, BIG - 1), ("10^9, the text's 0", BIG, 0)):
        for way, who in WAYS.items():
            if way == "u" and what not in ("10^6, equal", "10^9, equal"):
                continue                                 # ten seconds each
            line, want = back(way, mine, theirs)
            found[what, who] = [line], [want]
    # The largest requests of CA32I's and CA33I's own times, with their fuel of 1,000: five equal ones in one process
    many = landed("ca33i")
    single = many.saving
    for what, q, r, places in single.larger():
        if what in ("one block of 14 names, after 8192 answers", "33 blocks of 2 names in a chain, after 66 answers"):
            line, want = single.request("r", q, r, places)
            for way, who in (("r", "CA32I"), ("n", "this step")):
                found[f"{what}, five times", who] = [way + line[1:]] * 5, [want] * 5
    for x in many.larger():
        if len(x.texts) == 64:
            want = x.caller.all_from(map(many.spot_of, x.texts), many.ANSWERS)
            for way, who in (("m", "CA33I"), ("o", "this step")):
                found[f"{x.what}, five times", who] = [f"{way} {many.ANSWERS}. {many.asking(x.caller.request)} {x.bundle}"] * 5, [want] * 5
    return found


def measure(program: Path, samples: int, raw: Path) -> None:
    timed = jobs()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job, (lines, want) in random.Random(turn).sample(list(timed.items()), len(timed)):
                with tempfile.TemporaryDirectory() as name:
                    said, start = Path(name) / "rts", time.monotonic()
                    got = run(program, lines, f"-t{said}", "--machine-readable")
                    elapsed = time.monotonic() - start
                    told = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', said.read_text()))
                if [line.strip() for line in got] != [line.strip() for line in want]:
                    fail(f"{job}: {str(got)[:300]}")
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{int(told['bytes allocated']) / 1e6:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(timed)} jobs, one warm-up and {samples} rounds in mixed order, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Job, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, who), rows in sorted(timed.items()):
        ms = [1000 * float(row["elapsed s"]) for row in rows]
        print(f"{case} | {who} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def live(program: Path) -> None:
    """A small nursery and one generation, so that every collection is a major one and sees all live data"""
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (case, who), (lines, want) in sorted(jobs().items()):
        with tempfile.TemporaryDirectory() as name:
            got = run(program, lines, "-A64k", "-G1", f"-t{Path(name) / 'rts'}", "--machine-readable")
            told = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', (Path(name) / "rts").read_text()))
        if [line.strip() for line in got] != [line.strip() for line in want]:
            fail(f"{case}, {who}: {str(got)[:300]}")
        print(f"{case} | {who} | {int(told['max_bytes_used']) / 1e3:.0f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca34n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca34n", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def report(root: Path) -> str:
    return "\n".join([*calls(root), "", *grown(root), "", *compared(root / "out" / "Main")]) + "\n"


def main() -> None:
    sys.dont_write_bytecode = True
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
