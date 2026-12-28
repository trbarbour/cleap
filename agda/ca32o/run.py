#!/usr/bin/env python3
"""Step CA32O: a reader that asks for pages of the answers of x + 2 y = t, with a list of lengths, compiled (doc/reports/REPORT-CA32O.md).
Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32o/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32o/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

The right pages, the changes, and the verdict on one page are those of ca30o/run.py, whose rows come from trying all pairs within the bounds.

1. Lists of up to six grants from 0 to 3 and some large ones, the empty list and lists of zeros included, for small equations, every fuel
   around both ends, and every start up to two past the last row. In half of them one page is wrong. The client prints the rows, why it
   ends, and which grants are left. With right pages it comes to the last row just when the grants before the first 0 are enough.
2. The same with all zeros taken out; with equal grants, beside CA31O's `fetch`; and with one more fuel, where the rows are often the same.
3. No proof is compiled in, and GHC counts the pages that are asked for and the rows that are checked.
4. Time, allocation and live data, beside CA31O's readers. No threshold.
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


s: Final = loaded("ca31o")              # sequences, and equal pages
o, l, b, m = s.o, s.l, s.b, s.m         # one page and two, GHC's counts by name, builds, samples
Asked, Sequence = o.Asked, s.Sequence


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Taken:
    rows: tuple[tuple[tuple[int, int], ...], ...]       # of the pages that passed
    why: str                                            # all, allowed, zero or refused
    left: tuple[int, ...]                               # the grants that weren't used
    asked: int
    reason: str
    end: str

    def all(self) -> str:
        pages = "".join("".join(f"{x},{y} " for x, y in page) + "; " for page in self.rows)
        # The 0 where it stops isn't shown among those behind it.
        return pages + f"{self.why} [{''.join(f'{n} ' for n in self.shown())}] {self.said()}"

    def shown(self) -> tuple[int, ...]:
        return self.left[1:] if self.why == "zero" else self.left

    def said(self) -> str:
        return f"{self.reason}\n{self.end}" if self.why == "refused" else self.end

    def counted(self) -> str:
        left = "" if self.why == "allowed" else f"{len(self.shown())} "
        return f"{len(self.rows)} {sum(map(len, self.rows))} {self.why} [{left}] {self.said()}"


def taken(q: "s.Sequence") -> Taken:            # type: ignore[name-defined]
    """`q.lengths` are the grants."""
    rows, now, at, asked, reason = [], o.right(q.start), 0, 0, ""
    while True:
        if not now.more:
            why = "all"
        elif at == len(q.lengths):
            why = "allowed"
        elif q.lengths[at] == 0:
            why = "zero"
        else:
            question = replace(q.start, start=now.next, most=q.lengths[at])
            page, asked = q.page(question), asked + 1
            if (reason := o.verdict(question, page)) == "ok":
                rows, now, at = [*rows, page.rows], page, at + 1
                continue
            why = "refused"
        # What all say together comes from the answers, and not from the pages.
        return Taken(tuple(rows), why, q.lengths[at:], asked, reason, s.end_of(o.right(replace(q.start, most=sum(q.lengths[:at])))))


def run(program: Path, work: list[tuple[str, str]]) -> None:
    """A refusal is printed on two lines, so whole outputs are compared."""
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda part: s.v.ran(program, [asked for asked, _ in part]), parts), strict=True):
            if got != "".join(want + "\n" for _, want in part):
                for asked, want in part:
                    if (one := s.v.ran(program, [asked])) != want + "\n":
                        fail(f"'{asked}' prints {one!r}; expected {want!r}")
                fail("some output is different only when many are asked for")


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

def questions() -> list["o.Asked"]:     # type: ignore[name-defined]
    """Those of CA31O, and some with up to seven answers."""
    return s.questions() + [Asked(t, 12, 6, fuel, start, 0) for t in (8, 9, 11, 12) for fuel in range(9, 20) for start in range(4) for _ in range(10)]


def compared(program: Path) -> None:
    rng, work, same = random.Random(61), list[tuple[str, str]](), 0
    seen, reasons = Counter[str](), Counter[str]()

    def add(asked: str, want: str) -> None:
        work.append((asked, want))
    for q in questions():
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for grants in ((), (0,) * rng.randrange(1, 4), *(tuple(rng.choice((0, 1, 1, 2, 2, 3, 99)) if zeros else rng.choice((1, 1, 2, 3, 99)) for _ in range(rng.randrange(1, 7))) for zeros in (0, 0, 0, 1, 1, 1))):
            right = Sequence(q, grants)
            starts = [q.start]
            for n in grants:
                starts.append(o.right(replace(q, start=starts[-1], most=n)).next)
            wrong = replace(right, change=rng.choice(o.CHANGED), at=rng.choice(starts))
            for x in (right, wrong):
                now = taken(x)
                add(x.text("a"), now.all())
                add(x.text("n"), now.counted())
                rows, positive = [v for page in now.rows for v in page], [n for n in grants if n]
                add(x.text("z"), taken(replace(x, lengths=tuple(positive))).counted())
                used = grants[:len(grants) - len(now.left)]
                if rows != list(answers[:len(rows)]) or now.asked > len(answers) or 0 in used or len(rows) != min(sum(used), len(answers)) or now.asked != len(now.rows) + (now.why == "refused"):
                    fail(f"{x}: {now}")
                if now.why == "refused":
                    reasons[now.reason] += 1
                    seen["refused after some rows"] += bool(rows)
                    if now.reason == "more" and rows and len(rows) < len(answers) - 1:
                        seen["a wrong flag in the middle"] += 1
                    # From there on right pages give the rest.
                    rest = Sequence(replace(q, start=q.start + len(rows)), now.left)
                    if (then := taken(rest)).rows and [*rows, *(v for page in then.rows for v in page)] != list(answers[:len(rows) + sum(map(len, then.rows))]):
                        fail(f"{x} can't go on")
                    add(rest.text("n"), then.counted())
                elif x is right:
                    before = grants[:grants.index(0)] if 0 in grants else grants
                    if (now.why == "all") != (sum(before) >= len(answers)):
                        fail(f"{x}: {now.why}, with {len(answers)} rows left")
                    seen["all, with just as many"] += now.why == "all" and sum(used) == len(answers) > 0
                    seen["one row less than there are"] += now.why == "allowed" and sum(used) == len(answers) - 1 > 0
                    seen["grants left over"] += now.why == "all" and bool(now.left)
                    seen["a short last page"] += bool(rows) and sum(used) > len(answers)
                    seen["nothing but zeros, with rows"] += bool(grants) and not positive and bool(answers)
                    seen["a 0 after some rows"] += now.why == "zero" and bool(rows)
                    # One more fuel: another sequence, whose rows may be the same.
                    other = replace(x, start=replace(q, fuel=q.fuel + 1))
                    if o.answers(q.t, q.b, q.c, q.fuel + 1) == o.answers(q.t, q.b, q.c, q.fuel) and answers and grants and grants[0]:
                        then = taken(other)
                        if then.rows != now.rows:
                            fail(f"{x} has other rows with one more fuel")
                        seen["the same rows with one more fuel"] += 1
                        add(other.text("a"), then.all())
                        # The same rows in a sequence for this fuel: refused.
                        mixed = replace(x, change="f", at=q.start)
                        if (got := taken(mixed)).reason != "question" or got.rows:
                            fail(f"{mixed}: {got}")
                        add(mixed.text("a"), got.all())
        for pages, grant in ((rng.randrange(4), rng.randrange(1, 4)), (9, 1)):
            x = Sequence(q, (grant,) * pages, rng.choice(("g", *o.CHANGED)), q.start + rng.randrange(3))
            now, (want, asked) = taken(x), s.fetched(replace(x, lengths=(pages, grant)))
            add(x.text("n"), now.counted())
            add(replace(x, lengths=(pages, grant)).text("f"), want)
            if now.asked != asked or now.why != "refused" and want != f"{len(now.rows)} {sum(map(len, now.rows))} {now.why} {now.end}" or now.why == "refused" and want.split()[2] != now.reason:
                fail(f"{x}: {now}, and `fetch` says {want}")
            same += 1
    run(program, work)
    if min(seen.values()) < 50 or len(seen) != 9 or len(reasons) != 7:
        fail(f"some case is hardly reached: {seen}, {reasons}")
    print(f"lists of grants: {len(work)} requests for {len(questions())} questions print what is expected; {same} with equal grants agree with `fetch`")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  refused, by the reason: {dict(sorted(reasons.items()))}. The rows before were right in all, and with right pages the rest came after them")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("grants | pages asked for | rows | pages, and rows checked, as GHC counted")
    for grants in ((), (100,), (1, 99), (1, 2, 3, 4) * 10, (1,) * 100, (0,) * 100, (50, 0, 50), (300, 400, *(1,) * 100)):
        x = Sequence(s.SMALL, grants)
        now = taken(x)
        text, count = l.entered(program, x.text("n"))
        # The page of length 0 at the start is checked, too. Each check looks for a row behind the last one.
        pages, rows, want = count("answer", r"CA31O\.Program"), count("check", r"CA28K\.Check"), sum(map(len, now.rows)) + len(now.rows) + 1
        if text != now.counted() + "\n" or (pages, rows) != (now.asked, want):
            fail(f"{x.text('n')[:80]}: {pages} pages and {rows} rows, expected {now.asked} and {want}, and it prints {text!r}")
        print(f"{len(grants)}, {sum(grants)} rows in all | {now.asked} | {sum(map(len, now.rows))} | {pages}, {rows}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = s.ROWS
SHAPES: Final[dict[str, tuple[int, ...]]] = {
    "20,000 of 1": (1,) * ROWS, "2,000 of 10": (10,) * (ROWS // 10), "1 and 19 in turn": (1, 19) * (ROWS // 20),
    "1, 2, 3 and so on to 199, and 100": (*range(1, 200), 100), "one of 20,000": (ROWS,)}


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked = {(shape, how): Sequence(s.LINE, grants).text(task) for shape, grants in SHAPES.items() for how, task in (("here", "n"), ("CA31O, the pages are given", "c"))}
    asked |= {(shape, "CA31O, equal pages"): Sequence(s.LINE, (len(grants), grants[0])).text("f") for shape, grants in SHAPES.items() if len(set(grants)) == 1}
    asked["2,000 of 10, each with a 0 before it that is taken out", "here"] = Sequence(s.LINE, (0, 10) * (ROWS // 10)).text("z")
    end = f"400000+{ROWS} {400_000 + ROWS} more cut\n"
    pages = {shape: len(grants) for shape, grants in SHAPES.items()}
    wants = {(shape, how): f"{pages.get(shape, ROWS // 10)} {ROWS} {'allowed [] ' if how == 'here' else 'allowed ' if 'equal' in how else ''}{end}" for shape, how in asked}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, rows = dict[tuple[str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            if sample.output != wants[key]:
                fail(f"{key}: prints {sample.output!r}; expected {wants[key]!r}")
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"{ROWS} rows; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "grants | reader | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], b.FREQUENT).live
        lines.append(f"{key[0]} | {key[1]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("grants", "reader", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA32O/Right", "CA32O/Controls", *s.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca32o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca32o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        compared(program)
        counts(b.build(root, "ca32o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
