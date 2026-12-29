#!/usr/bin/env python3
"""Step CA34O: a reader of the answers of x + 2 y = t with budgets of commands, rows and refusals, compiled (doc/reports/REPORT-CA34O.md).
Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34o/run.py check'               # parts 1 and 2
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34o/run.py measure DIRECTORY'   # part 3: raw.csv and measured.txt

The right pages, the changes, and the verdict on one page are those of ca30o/run.py, whose rows come from trying all pairs within the bounds.
The budgets are written again here.

1. Seven policies with all small budgets and some larger ones, for small equations, every fuel around both ends, and every start up to two
   past the last row, with right and wrong pages. The client prints the rows, the grants as cut, the refusals, why it ends, what is left of
   each budget, and where the reader is. With enough rows and refusals CA33O's client prints the same steps.
2. No proof is compiled in, and GHC counts the pages that are asked for, the rows that are checked, and how often the policy is asked.
3. Time, allocation and live data, beside CA33O's reader for the same policy. No threshold.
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
from collections.abc import Callable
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


a: Final = loaded("ca33o")              # the same without budgets of rows and refusals
e, s = a.e, a.s                         # lists of grants, sequences
o, l, b, m = s.o, s.l, s.b, s.m         # one page and two, GHC's counts by name, builds, samples


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Reader(a.Reader):                 # type: ignore[name-defined,misc]
    rows: int = 0
    refusals: int = 0

    def text(self, task: str) -> str:
        return f"{super().text(task)} {self.rows} {self.refusals}"

    def before(self) -> "a.Reader":     # type: ignore[name-defined]
        """The reader of CA33O with the same commands"""
        return a.Reader(self.start, self.policy, self.n, self.commands, self.change, self.at, self.k, self.until)

    def wanted(self, reason: str, last: int, rows: int, refusals: int) -> int:
        match self.policy:
            case "a": return 1 if reason else rows
            case "c": return 1 if not reason or refusals > 1 else 0
            case "s": return 1
            case _: return self.grant(reason, last)


Step = tuple[int, str, tuple[tuple[int, int], ...]]                     # grant as cut, reason of a refusal, rows


@dataclass(frozen=True)
class Read:
    steps: tuple[Step, ...]
    why: str                                                            # all, zero, commands, refusals or rows
    wanted: int
    left: tuple[int, int, int]                                          # commands, rows, refusals
    where: str

    def realised(self) -> tuple[int, ...]:
        return tuple(n for n, reason, _ in self.steps if not reason)

    def in_vain(self) -> tuple[int, ...]:
        return tuple(n for n, reason, _ in self.steps if reason)

    def rows(self) -> list[tuple[int, int]]:
        return [v for _, _, rows in self.steps for v in rows]

    def last(self) -> str:
        return " ".join((self.why, *map(str, (self.wanted, *self.left)), self.where))

    def all(self) -> str:
        return "".join(f"{n} {reason}; " if reason else f"{n}:{''.join(f' {x},{y}' for x, y in rows)}; " for n, reason, rows in self.steps) + self.last()

    def counted(self, rows: int) -> str:
        return f"{len(self.realised())} {rows} {len(self.in_vain())} {sum(self.realised())} {sum(self.in_vain())} {self.last()}"


def steps_of(r: Reader, more: bool, ask: Callable[[int, int, int], tuple[str, tuple[tuple[int, int], ...], bool]]) -> tuple[tuple[Step, ...], str, int, tuple[int, int, int]]:
    """`ask` gets the rows granted so far, the grant and the commands that are left, and says the verdict, the rows, and whether more follow."""
    steps, reason, last = list[Step](), "", 0
    commands, rows, refusals = r.commands, r.rows, r.refusals
    while more:
        wanted = r.wanted(reason, last, rows, refusals)
        for why, budget in (("zero", wanted), ("commands", commands), ("refusals", refusals), ("rows", rows)):
            if not budget:
                return tuple(steps), why, wanted, (commands, rows, refusals)
        last, commands = min(wanted, rows), commands - 1
        reason, page, further = ask(r.rows - rows, last, commands)
        if reason:
            refusals -= 1
        else:
            rows, more = rows - last, further
        steps.append((last, reason, page))
    return tuple(steps), "all", 0, (commands, rows, refusals)


def read(r: Reader) -> Read:
    def ask(granted: int, grant: int, left: int) -> tuple[str, tuple[tuple[int, int], ...], bool]:
        so_far = o.right(replace(r.start, most=granted))
        question = replace(r.start, start=so_far.next, most=grant)
        page = r.page(question, left)
        verdict = o.verdict(question, page)
        return ("", page.rows, page.more) if verdict == "ok" else (verdict, (), False)

    steps, why, wanted, left = steps_of(r, o.right(r.start).more, ask)
    # Where it is comes from the answers, and not from the pages.
    whole = o.right(replace(r.start, most=sum(n for n, wrong, _ in steps if not wrong)))
    standing = ("rows left" + ", and the search is over" * whole.ended) if whole.more else "none ever" if whole.ended else "none yet"
    return Read(steps, why, wanted, left, f"{standing}; {s.end_of(whole)}\n")


# 1 ------------------------------------------------------------------------------------------------------------------------------

ENOUGH: Final = 10**6


def compared(program: Path) -> None:
    rng, work = random.Random(73), list[tuple[str, str]]()
    seen, reasons, ends = Counter[str](), Counter[str](), Counter[str]()
    readers = 0
    for q in e.questions():
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for policy in "dhioacs":
            right = Reader(q, policy, rng.randrange(5), rng.choice((0, 1, 2, 3, 4, 5, 6, 9, 30)), rows=rng.choice((0, 1, 2, 3, 4, 5, 7, 40)), refusals=rng.choice((0, 1, 2, 3, 9)))
            lie = replace(right, change=rng.choice(o.CHANGED), at=q.start + rng.randrange(3), k=rng.randrange(1, 3))
            few = replace(right, change="c", k=rng.randrange(3))
            family = [right, lie, replace(lie, until=max(right.commands - rng.randrange(1, 4), 0)), few, replace(lie, rows=0), replace(lie, refusals=0), replace(lie, commands=0)]
            if policy in "dhio":
                family += [replace(x, rows=ENOUGH, refusals=ENOUGH) for x in (right, lie, few)]
            for r in family:
                now = read(r)
                rows, realised, in_vain = now.rows(), now.realised(), now.in_vain()
                work += [(r.text("a"), now.all()), (r.text("n"), now.counted(len(rows)))]
                readers += 1
                if (rows != list(answers[:sum(realised)]) or 0 in realised + in_vain or now.left != (r.commands - len(now.steps), r.rows - sum(realised), r.refusals - len(in_vain))
                        or min(now.left) < 0 or sum(in_vain) > r.refusals * r.rows):
                    fail(f"{r}: {now}")
                if r.rows == ENOUGH:            # CA33O's client and its own model
                    then = a.read(r.before())
                    if then.steps != now.steps or then.why != now.why:
                        fail(f"{r}: {now}, and in CA33O {then}")
                    work.append((r.before().text("a"), then.all()))
                if r is right and r.commands >= r.rows and r.refusals and (policy not in "h" or r.n) and (in_vain or len(rows) != min(r.rows, len(answers))):
                    fail(f"{r}: as many commands as rows, and {now}")
                reasons.update(reason for _, reason, _ in now.steps if reason)
                ends[now.why] += 1
                wants = [x for x in now.steps if x[0] == r.n + 1]
                seen["a grant cut to the rows that are left"] += policy == "i" and bool(realised) and realised[-1] <= r.n
                seen["a cut grant, and a row is left behind it"] += policy == "i" and now.why == "rows" and bool(wants) and realised[-1] <= r.n
                seen["two refusals or more, after some rows"] += len(in_vain) > 1 and bool(now.steps[0][2])
                seen["refusals used up, with commands and rows left"] += now.why == "refusals" and min(now.left[:2]) > 0 and bool(in_vain)
                seen["refused, and then all rows"] += bool(in_vain) and now.why == "all" and not now.steps[-1][1]
                seen["rows used up at the last row"] += now.why == "all" and not now.left[1] and bool(rows)
                seen["all rows, and the search was cut"] += now.where.startswith("none yet") and bool(rows)
                seen["all rows, and the search is over"] += now.where.startswith("none ever") and bool(rows)
                seen["a budget is used up, and the search is over"] += "over" in now.where and now.why in ("commands", "rows", "refusals")
    a.run(program, work)
    if min(seen.values()) < 50 or len(seen) != 9 or len(reasons) != 7 or len(ends) != 5 or min(ends.values()) < 1000:
        fail(f"some case is hardly reached: {seen}, {reasons}, {ends}")
    print(f"readers: {len(work)} requests for {readers} readers and {len(e.questions())} questions print what is expected, {len(work) - 2 * readers} of them from CA33O's client with the same policy")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  ends: {dict(sorted(ends.items()))}")
    print(f"  refused pages, by the reason: {dict(sorted(reasons.items()))}. The rows given out were the first ones in all")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("policy; commands, rows, refusals | passed | refused | rows | pages asked for, rows checked, and questions to the policy, as GHC counted")
    left = len(o.answers(s.SMALL.t, s.SMALL.b, s.SMALL.c, s.SMALL.fuel)) - s.SMALL.start
    at = s.SMALL.start

    def always_10(commands: int, rows: int, refusals: int, change: str = "g") -> Reader:
        return Reader(s.SMALL, "i", 9, commands, change, at, rows=rows, refusals=refusals)

    # The rows that are checked: each page looks for one row behind its last, and so does the page of length 0 at the start.
    for name, r, checked, asked in (
            ("always 10, right; 0, 1000, 9", always_10(0, 1000, 9), 1, 1),
            ("always 10, right; 300, 1000, 1", always_10(300, 1000, 1), left + 20 + 1, 20),
            ("always 10, right; 300, 95, 1", always_10(300, 95, 1), 95 + 10 + 1, 11),
            ("always 10, a wrong flag at the first page; 50, 1000, 50", always_10(50, 1000, 50, "e"), 50 * 11 + 1, 51),
            ("the same; 50, 1000, 3", always_10(50, 1000, 3, "e"), 3 * 11 + 1, 4),
            ("the same; 50, 5, 3", always_10(50, 5, 3, "e"), 3 * 6 + 1, 4),
            ("all at once, right; 9, 50, 1", Reader(s.SMALL, "a", 0, 9, rows=50, refusals=1), 51 + 1, 2),
            ("1 after 1,000 steps, right; 300, 10, 1", Reader(s.SMALL, "s", 1000, 300, rows=10, refusals=1), 10 + 10 + 1, 11)):
        now = read(r)
        text, count = l.entered(program, r.text("n"))
        got = count("answer", r"CA31O\.Program"), count("check", r"CA28K\.Check"), count("noted", r"CA34O\.Program")
        steps = count("burn", r"CA34O\.Program") if r.policy == "s" else 0
        if text != now.counted(len(now.rows())) or got != (len(now.steps), checked, asked) or steps != (asked * (r.n + 1) if r.policy == "s" else 0):
            fail(f"{r.text('n')}: {got} and {steps}, expected {(len(now.steps), checked, asked)}, and it prints {text!r}")
        print(f"{name} | {len(now.realised())} | {len(now.in_vain())} | {len(now.rows())} | {', '.join(map(str, got))}" + f", with {steps} steps of its own" * bool(steps))


# 3 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = s.ROWS
READS: Final[dict[str, Reader]] = {
    "20,000 of 1": Reader(s.LINE, "i", 0, ROWS, rows=ROWS, refusals=1),
    "2,000 of 10": Reader(s.LINE, "i", 9, ROWS // 10, rows=ROWS, refusals=1),
    "2,000 of 1, each after 10,000 steps of the policy": Reader(s.LINE, "s", 10_000, ROWS // 10, rows=ROWS, refusals=1),
    "8,000, halved until pages of at most 100 pass": Reader(s.LINE, "h", 8000, 330, "c", 0, 100, rows=ENOUGH, refusals=8),
    "2,000 of 10, all refused": Reader(s.LINE, "i", 9, ROWS // 10, "e", s.LINE.start, rows=ROWS, refusals=ROWS // 10),
    "the same with 20 refusals": Reader(s.LINE, "i", 9, ROWS // 10, "e", s.LINE.start, rows=ROWS, refusals=20)}


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked, wants, sizes = dict[tuple[str, str], str](), dict[tuple[str, str], str](), dict[tuple[str, str], str]()
    for name, r in READS.items():
        # The rows of this long equation are known without trying all pairs: only their number is printed.
        def ask(granted: int, grant: int, left: int, r: Reader = r) -> tuple[str, tuple[tuple[int, int], ...], bool]:
            return "short" if r.change == "c" and grant > r.k else "more" if r.change == "e" else "", (), True

        steps, why, wanted, left = steps_of(r, True, ask)
        now = Read(steps, why, wanted, left, "")
        rows, refused = sum(now.realised()), len(now.in_vain())
        end = f"rows left; {s.LINE.start}+{rows} {s.LINE.start + rows} more cut\n"
        asked[name, "here"], wants[name, "here"] = r.text("n"), now.counted(rows) + end
        sizes[name, "here"] = sizes[name, "CA33O"] = f"{len(now.realised())} | {refused} | {rows}"
        if why == "commands" and r.policy != "s":
            asked[name, "CA33O"], wants[name, "CA33O"] = r.before().text("n"), f"{len(now.realised())} {rows} {refused} {rows} commands {wanted} {end}"
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, samples = dict[tuple[str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            if sample.output != wants[key]:
                fail(f"{key}: prints {sample.output!r}; expected {wants[key]!r}")
            allocated[key] = sample.allocated
            samples.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "grants | reader | pages passed | refused | rows | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], b.FREQUENT).live
        lines.append(f"{key[0]} | {key[1]} | {sizes[key]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("grants", "reader", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(samples)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA34O/Right", "CA34O/Controls", *a.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca34o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca34o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        compared(program)
        counts(b.build(root, "ca34o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
