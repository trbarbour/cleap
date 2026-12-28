#!/usr/bin/env python3
"""Step CA31O: a sequence of pages of the answers of x + 2 y = t, each checked when it arrives, compiled (doc/reports/REPORT-CA31O.md).
Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31o/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31o/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

The right pages, the changes, and the verdict on one page are those of ca30o/run.py, whose rows come from trying all pairs within the bounds.

1. Sequences of up to six pages with lengths from 0 to 3, the empty one included, for small equations, every fuel around both ends, and every
   start up to two past the last row. In half of them one page is wrong. Read page by page, the client prints what is expected: all rows up to a
   wrong page, and the reason. Joined first and checked once, it doesn't notice some of them.
2. Pages are asked for as long as there are rows: what it says at the end, and never more pages than there are rows left.
3. No proof is compiled in, and GHC counts the rows that are checked.
4. Time, allocation and live data, beside joining all pages first. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


o: Final = loaded("ca30o")              # one page and two
l: Final = loaded("ca30l")              # GHC's counts by name
b, v, m = l.k.b, l.k.v, l.k.m           # builds, requests, samples
Asked = o.Asked


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Sequence:
    start: "o.Asked"                    # with length 0    # type: ignore[name-defined]
    lengths: tuple[int, ...]
    change: str = "g"
    at: int = 0                         # the page that starts there is changed
    k: int = 1

    def text(self, task: str) -> str:
        q = self.start
        return " ".join(map(str, (task + self.change, q.t, q.b, q.c, q.fuel, q.start, self.at, self.k, *self.lengths)))

    def page(self, q: "o.Asked") -> "o.Page":           # type: ignore[name-defined]
        return o.changed(self.change, q, self.k) if q.start == self.at else o.right(q)


def end_of(p: "o.Page") -> str:         # type: ignore[name-defined]
    return f"{p.about.start}+{p.about.most} {p.next} {'more' if p.more else 'none'} {'exhausted' if p.ended else 'cut'}"


@dataclass(frozen=True)
class Read:
    rows: tuple[tuple[tuple[int, int], ...], ...]       # of the pages that passed
    end: str
    refused: bool

    def all(self) -> str:
        return "".join("".join(f"{x},{y} " for x, y in page) + "; " for page in self.rows) + self.end

    def counted(self) -> str:
        return f"{len(self.rows)} {sum(map(len, self.rows))} {self.end}"


def read(s: Sequence) -> Read:
    rows, start = [], s.start.start
    for n in s.lengths:
        q = replace(s.start, start=start, most=n)
        page = s.page(q)
        if (why := o.verdict(q, page)) != "ok":
            return Read(tuple(rows), why, True)
        rows.append(page.rows)
        start = page.next
    # What all say together comes from the answers, and not from the pages.
    return Read(tuple(rows), end_of(o.right(replace(s.start, most=sum(s.lengths)))), False)


def joined(s: Sequence) -> str:
    whole, start = o.right(s.start), s.start.start
    for n in s.lengths:
        q = replace(s.start, start=start, most=n)
        whole = o.joined(whole, s.page(q))
        if isinstance(whole, str):
            return whole
        start = o.right(q).next
    why = o.verdict(replace(s.start, most=sum(s.lengths)), whole)
    return f"{len(whole.rows)} {end_of(whole)}" if why == "ok" else why


def fetched(s: Sequence) -> tuple[str, int]:
    """What is printed, and the pages that were asked for."""
    (allowed, grant), now, made, total, asked = s.lengths, o.right(s.start), 0, 0, 0
    while now.more and grant and made < allowed:
        q = replace(s.start, start=now.next, most=grant)
        page, asked = s.page(q), asked + 1
        if (why := o.verdict(q, page)) != "ok":
            return f"{made} {total} {why}", asked
        now, made, total = page, made + 1, total + len(page.rows)
    said = "all" if not now.more else "allowed" if grant else "still"
    return f"{made} {total} {said} {end_of(replace(now, about=replace(s.start, most=made * grant)))}", asked


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

def questions() -> list["o.Asked"]:     # type: ignore[name-defined]
    return [Asked(t, x, y, fuel, start, 0) for t in range(7) for x in (0, 2, 4, 6) for y in range(4) for fuel in range(max(x + y - 3, 0), x + y + 2) for start in range(len(o.answers(t, x, y, fuel)) + 3)]


def ask(program: Path, work: list[tuple[str, str]]) -> None:
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda part: v.ran(program, [asked for asked, _ in part]).splitlines(), parts), strict=True):
            for (asked, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{asked}' prints {line!r}; expected {want!r}")


def compared(program: Path) -> None:
    rng, work = random.Random(51), list[tuple[str, str]]()
    seen, reasons, hidden = Counter[str](), Counter[str](), Counter[str]()
    for q in questions():
        for lengths in ((), *(tuple(rng.randrange(4) for _ in range(rng.randrange(1, 7))) for _ in range(8))):
            right = Sequence(q, lengths)
            starts = [q.start]
            for n in lengths:
                starts.append(o.right(replace(q, start=starts[-1], most=n)).next)
            wrong = replace(right, change=rng.choice(o.CHANGED), at=rng.choice(starts))
            for s in (right, wrong):
                now, once = read(s), joined(s)
                work += [(s.text("r"), now.all()), (s.text("c"), now.counted()), (s.text("j"), once)]
                # What was given out is right, however the sequence goes on.
                rows = [v for page in now.rows for v in page]
                if tuple(rows) != o.answers(q.t, q.b, q.c, q.fuel)[q.start:q.start + len(rows)]:
                    fail(f"{s}: wrong rows were given out")
                if not now.refused and once != f"{len(rows)} {now.end}":
                    fail(f"{s} passes page by page and not at once")
                if now.refused:
                    reasons[now.end] += 1
                    if once[0].isdecimal():
                        hidden[s.change] += 1
                        if once != f"{len(o.right(replace(q, most=sum(lengths))).rows)} {end_of(o.right(replace(q, most=sum(lengths))))}":
                            fail(f"{s}: the long page is wrong")
                else:
                    seen["no pages"] += not lengths
                    seen["a page of length 0 with rows behind it"] += any(n == 0 and o.right(replace(q, start=at)).more for n, at in zip(lengths, starts))
                    seen["a short last page"] += bool(rows) and len(now.rows[-1]) < lengths[-1] and len(now.rows[-1]) > 0
                    seen["empty pages after the last row"] += any(n and not page for n, page in zip(lengths, now.rows))
                    seen["cut, and no row left"] += now.end.endswith("none cut")
    ask(program, work)
    if min(seen.values()) < 100 or len(reasons) != 7 or set(hidden) != {"e", "z"}:
        fail(f"some case is hardly reached: {seen}, {reasons}, {hidden}")
    print(f"sequences: {len(work)} requests for {len(work) // 3} sequences, and {len(questions())} questions, print what is expected")
    print(f"  that pass: {len(work) // 3 - sum(reasons.values())}, among them {dict(seen)}")
    print(f"  refused page by page, by the reason: {dict(sorted(reasons.items()))}. The rows given out before were right in all")
    print(f"  of these, joined first and checked once, {sum(hidden.values())} pass, by the change (e: whether rows follow, z: whether the search has ended): {dict(sorted(hidden.items()))}")

    work, ends, most = [], Counter[str](), Counter[str]()
    for q in questions():
        left = len(o.answers(q.t, q.b, q.c, q.fuel)[q.start:])
        for allowed in (0, 1, 2, 9):
            for grant in range(4):
                for s in (Sequence(q, (allowed, grant)), Sequence(q, (allowed, grant), rng.choice(o.CHANGED), q.start + rng.randrange(3))):
                    want, asked = fetched(s)
                    work.append((s.text("f"), want))
                    if asked > left or not grant and asked:
                        fail(f"{s} asks for {asked} pages, and {left} rows are left")
                    word = want.split()[2]
                    ends[word if word in ("all", "allowed", "still") else "refused"] += 1
                    most["as many pages as rows"] += asked == left > 1
    ask(program, work)
    print(f"as long as there are rows: {len(work)} requests print what is expected: {dict(ends)}. Never more pages than rows were left, and as many in {most['as many pages as rows']}; none with length 0")


# 3 ------------------------------------------------------------------------------------------------------------------------------

LINE: Final = replace(o.LINE, most=0)   # 499,999 answers, from number 400,000 on
SMALL: Final = Asked(2000, 2000, 1000, 1500, 300, 0)


def counts(program: Path) -> None:
    print("how | pages | rows | rows checked, as GHC counted")
    for lengths in ((), (100,), (50, 50), (10,) * 10, (1,) * 100, (0,) * 10):
        s = Sequence(SMALL, lengths)
        for how, task, want, checked in (("page by page", "c", read(s).counted(), sum(lengths) + len(lengths) + 1), ("joined, then once", "j", joined(s), sum(lengths) + 1)):
            text, count = l.entered(program, s.text(task))
            got = count("check", r"CA28K\.Check")
            if text != want + "\n" or got != checked:
                fail(f"{s.text(task)}: {got} rows are checked, expected {checked}, and it prints {text!r}")
            print(f"{how} | {len(lengths)} | {sum(lengths)} | {got}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = 20_000


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked = {(size, how): (Sequence(LINE, (ROWS // size, size) if task == "f" else (size,) * (ROWS // size)), task)
             for size in (1, 10, 100, 1000, ROWS) for how, task in (("page by page", "c"), ("asked for in turn", "f"), ("joined, then once", "j"))}
    end = f"400000+{ROWS} {400_000 + ROWS} more cut\n"
    wants = {key: {"c": f"{ROWS // key[0]} {ROWS} ", "f": f"{ROWS // key[0]} {ROWS} allowed ", "j": f"{ROWS} "}[task] + end for key, (_, task) in asked.items()}
    times: dict[tuple[int, str], list[float]] = {key: [] for key in asked}
    allocated, rows = dict[tuple[int, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            s, task = asked[key]
            sample = m.sampled(program, s.text(task))
            if sample.output != wants[key]:
                fail(f"{key}: prints {sample.output!r}; expected {wants[key]!r}")
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"{ROWS} rows; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "rows in a page | how | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        s, task = asked[key]
        live = m.sampled(program, s.text(task), l.k.b.FREQUENT if allocated[key] < 500 else ("-G1", "-A4m", "-F0.1")).live
        lines.append(f"{key[0]} | {key[1]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("rows in a page", "how", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA31O/Right", "CA31O/Controls", "CA30O/Right", "CA29O/Right")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca31o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca31o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        compared(program)
        counts(b.build(root, "ca31o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
