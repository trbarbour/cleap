#!/usr/bin/env python3
"""Step CA36O: CA35O's reader with a small program as its policy and an allowance for the program's steps, compiled
(doc/reports/REPORT-CA36O.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36o/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36o/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

The right pages, the changes and the verdict on one page are those of ca30o/run.py, and what a page costs that of ca35o/run.py. Programs are
run here statement by statement, with Python's own calls for blocks, and not with a list of what is still to be done.

1. Drawn programs, many of them without an end, with few and with many steps: the client grants the same, and leaves and compares as many.
2. The reader with drawn programs and with those of CA36O.Language, with right and wrong pages and small limits. The client prints each page
   with the steps and comparisons of its call, why it ends, and all that is left. Where the steps run out, CA35O's reader goes on to
   what comes in one go.
3. No proof is compiled in, and GHC counts the steps, the comparisons of the program and of the reader, the pages asked for, the looks, and
   the rows that someone made for it.
4. Time, allocation and live data, beside CA35O's reader for the same grants. No threshold.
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


y: Final = loaded("ca35o")              # the same with a function as its policy
a, e, s, o, l, b, m = y.a, y.e, y.s, y.o, y.l, y.b, y.m


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36o: {message}")


# Programs -----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Atom:
    kind: int                           # 0 a number, 1 an input, 2 a variable
    n: int

    def code(self) -> list[int]:
        return [self.kind, self.n]


@dataclass(frozen=True)
class Set:
    var: int
    a: Atom
    minus: bool
    b: Atom


@dataclass(frozen=True)
class Give:
    a: Atom


@dataclass(frozen=True)
class When:
    a: Atom
    b: Atom
    yes: "Block"
    no: "Block"


@dataclass(frozen=True)
class While:
    a: Atom
    b: Atom
    body: "Block"


Block = tuple[Set | Give | When | While, ...]


def coded(p: Block) -> list[int]:
    codes: list[int] = []
    for one in p:
        match one:
            case Set(var, a_, minus, b_): codes += [1, var, *a_.code(), int(minus), *b_.code()]
            case Give(a_): codes += [2, *a_.code()]
            case When(a_, b_, yes, no): codes += [3, *a_.code(), *b_.code(), *coded(yes), *coded(no)]
            case While(a_, b_, body): codes += [4, *a_.code(), *b_.code(), *coded(body)]
    return [*codes, 0]


class Granted(Exception):
    pass


class OutOfSteps(Exception):
    pass


@dataclass(frozen=True)
class Call:
    grant: int | None                   # None if the steps ran out
    left: int
    compared: int


def call(p: Block, inputs: tuple[int, int, int, int, int], steps: int) -> Call:
    """Each statement, each test and each end of a block is a step."""
    left, compared, variables = steps, 0, [0, 0]

    def pay() -> None:
        nonlocal left
        if not left:
            raise OutOfSteps
        left -= 1

    def value(one: Atom) -> int:
        return (one.n, *inputs)[1 + one.n] if one.kind == 1 else variables[one.n] if one.kind == 2 else one.n

    def less(a_: Atom, b_: Atom) -> bool:
        nonlocal compared
        pay()
        compared += 1
        return value(a_) < value(b_)

    def run(block: Block) -> None:
        for one in block:
            match one:
                case Set(var, a_, minus, b_):
                    pay()
                    variables[var] = max(value(a_) - value(b_), 0) if minus else value(a_) + value(b_)
                case Give(a_):
                    pay()
                    raise Granted(value(a_))
                case When(a_, b_, yes, no): run(yes if less(a_, b_) else no)
                case While(a_, b_, body):
                    while less(a_, b_):
                        run(body)
        pay()

    try:
        run(p)
    except Granted as grant:
        return Call(grant.args[0], left, compared)
    except OutOfSteps:
        return Call(None, 0, compared)
    return Call(0, left, compared)


num, inp, var = (lambda n: Atom(0, n)), (lambda n: Atom(1, n)), (lambda n: Atom(2, n))
ROWS_LEFT, WORK, REFUSED, X, Y = inp(1), inp(3), inp(4), var(0), var(1)


def always(n: int) -> Block:
    return (Give(num(n)),)


def slow(n: int, g: int) -> Block:
    return Set(0, num(0), False, num(0)), While(X, num(n), (Set(0, X, False, num(1)),)), Give(num(g))


CHECKABLE: Final[Block] = (Set(0, WORK, True, num(2)), When(num(0), REFUSED, (Set(1, num(1), False, num(0)),), (Set(1, ROWS_LEFT, False, num(0)),)), When(Y, X, (Give(Y),), (Give(X),)))
HALVING: Final[Block] = (When(num(0), REFUSED, (), (Give(ROWS_LEFT),)), Set(1, REFUSED, False, num(0)), While(num(1), Y, (Set(1, Y, True, num(2)), Set(0, X, False, num(1)))), Give(X))
FOR_EVER: Final[Block] = (While(num(0), num(1), ()),)
DOUBLES_FOR_EVER: Final[Block] = (Set(0, num(1), False, num(0)), While(num(0), X, (Set(0, X, False, X),)))


def doubling(n: int) -> Block:
    return Set(0, num(1), False, num(0)), While(Y, num(n), (Set(0, X, False, X), Set(1, Y, False, num(1)))), Give(X)


def drawn(rng: random.Random, depth: int = 2) -> Block:
    def atom() -> Atom:
        return rng.choice((num(rng.randrange(5)), inp(rng.randrange(5)), var(rng.randrange(2)), var(rng.randrange(2))))

    def one() -> Set | Give | When | While:
        kind = rng.random()
        if kind < 0.45 or not depth:
            return Set(rng.randrange(2), atom(), rng.random() < 0.4, atom()) if kind < 0.8 else Give(atom())
        if kind < 0.6:
            return Give(atom())
        return When(atom(), atom(), drawn(rng, depth - 1), drawn(rng, depth - 1)) if kind < 0.8 else While(atom(), atom(), drawn(rng, depth - 1))
    return tuple(one() for _ in range(rng.randrange(4)))


# 1 ------------------------------------------------------------------------------------------------------------------------------

def programs(program: Path) -> None:
    rng, work, seen = random.Random(103), list[tuple[str, str]](), Counter[str]()
    named = [always(3), slow(4, 1), CHECKABLE, HALVING, FOR_EVER, (), doubling(3), DOUBLES_FOR_EVER]
    for at in range(3000):
        p = named[at % len(named)] if at < 1500 else drawn(rng)
        inputs = tuple(rng.choice((0, 1, 2, 3, 7, 20)) for _ in range(5))
        for steps in {rng.randrange(8), rng.randrange(60), 2000}:
            now = call(p, inputs, steps)            # type: ignore[arg-type]
            work.append((f"e {' '.join(map(str, (*inputs, steps, *coded(p))))}", f"undecided {now.compared}\n" if now.grant is None else f"{now.grant} {now.left} {now.compared}\n"))
            seen["undecided"] += now.grant is None
            seen["undecided with 2,000 steps"] += now.grant is None and steps == 2000
            seen["a loop was left"] += now.grant is not None and now.compared > 4
            seen["grants 0"] += now.grant == 0
            seen["grants some"] += bool(now.grant)
    a.run(program, work)
    for wrong in ("e 1 1 1 1 0 9", "e 1 1 1 1 0 9 1 0 0 1 0 0 1", "e 1 1 1 1 0 9 2 3 0 0", "e 1 1 1 1 0 9 0 0", "ag 1"):
        if (text := m.sampled(program, wrong).output) != "not a request\n":
            fail(f"{wrong}: {text!r}")
    if min(seen.values()) < 100:
        fail(f"some case is rare: {seen}")
    print(f"programs: {len(work)} calls grant what is expected, with as many steps left and as many comparisons; {dict(sorted(seen.items()))}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Reader:
    of: "y.Reader"                                  # type: ignore[name-defined]
    program: Block
    steps: int

    def text(self, task: str) -> str:
        r, q = self.of, self.of.start
        return (f"{task}{r.change} {q.t} {q.b} {q.c} {q.fuel} {q.start} {r.at} {r.k} {r.until} {r.commands} {r.rows} {r.refusals} {r.work} {self.steps} "
                + " ".join(map(str, coded(self.program))))


@dataclass(frozen=True)
class Read:
    read: "y.Read"                                  # type: ignore[name-defined]
    calls: tuple[tuple[int, int], ...]              # steps and comparisons of each
    left: int
    undecided: bool

    def ending(self) -> str:
        if self.undecided:
            return f"{self.calls[-1][0]}/{self.calls[-1][1]} 0 undecided {self.read.last()}"
        last = f"{self.calls[-1][0]}/{self.calls[-1][1]}" if self.read.why != "all" else "-"
        return f"{last} {self.left} {self.read.last()}"

    def all(self) -> str:
        shown = "".join(f"{n} {reason} {c}; {u}/{d}; " if reason else f"{n}:{''.join(f' {x_},{y_}' for x_, y_ in rows)}; {u}/{d}; "
                        for (n, reason, c, rows), (u, d) in zip(self.read.steps, self.calls))
        return shown + self.ending()

    def counted(self, rows: int) -> str:
        paid, refused = self.calls[:len(self.read.steps)], self.read.refused()
        return f"{len(self.read.realised())} {rows} {len(refused)} {sum(c for _, c in refused)} {sum(u for u, _ in paid)} {sum(d for _, d in paid)} | {self.ending()}"


def follow(r: Reader, more: bool, ask: Callable[[int, int, int], tuple[str, int, tuple[tuple[int, int], ...], bool]], where: Callable[[int], str], go_on: int | None = None) -> Read:
    """`ask` is as in ca35o/run.py. With `go_on` each call gets so many steps, and the allowance isn't used."""
    done, calls, reason, last = list["y.Step"](), list[tuple[int, int]](), "", 0          # type: ignore[name-defined]
    commands, rows, refusals, work, steps = r.of.commands, r.of.rows, r.of.refusals, r.of.work, r.steps

    def ends(why: str, wanted: int = 0, half: int = 0, undecided: bool = False) -> Read:
        granted = sum(n for n, wrong, _, _ in done if not wrong)
        return Read(y.Read(tuple(done), why, wanted, half, (commands, rows, refusals, 0 if half else work), where(granted)), tuple(calls), steps, undecided)
    while more:
        now = call(r.program, (commands, rows, refusals, work, last if reason else 0), steps if go_on is None else go_on)
        calls.append(((steps if go_on is None else go_on) - now.left, now.compared))
        if go_on is None:
            steps = now.left
            if now.grant is None:
                return ends("all", undecided=True)
        wanted = now.grant or 0
        for why, budget in (("zero", wanted), ("commands", commands), ("refusals", refusals), ("rows", rows), ("work", work)):
            if not budget:
                return ends(why, wanted)
        last, commands = min(wanted, rows), commands - 1
        reason, cost, page, further = ask(r.of.rows - rows, last, commands)
        if cost > work:
            return ends("unfinished", last, work)
        if reason:
            refusals, work = refusals - 1, work - cost
        else:
            rows, more = rows - last, further
        done.append((last, reason, cost if reason else 0, page))
    return ends("all")


def read(r: Reader, go_on: int | None = None) -> Read:
    start = r.of.start

    def ask(granted: int, grant: int, left: int) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
        so_far = o.right(replace(start, most=granted))
        question = replace(start, start=so_far.next, most=grant)
        page = r.of.page(question, left)
        verdict = o.verdict(question, page)
        cost = y.looks(verdict, len(page.rows), grant)
        return ("", cost, page.rows, page.more) if verdict == "ok" else (verdict, cost, (), False)

    def where(granted: int) -> str:
        whole = o.right(replace(start, most=granted))
        standing = ("rows left" + ", and the search is over" * whole.ended) if whole.more else "none ever" if whole.ended else "none yet"
        return f"{standing}; {s.end_of(whole)}\n"
    return follow(r, o.right(start).more, ask, where, go_on)


def compared(program: Path) -> None:
    rng, work = random.Random(107), list[tuple[str, str]]()
    seen, ends, reasons = Counter[str](), Counter[str](), Counter[str]()
    readers = 0
    for q in e.questions()[::3]:
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for name in ("always", "slow", "checkable", "halving", "drawn", "drawn"):
            p = {"always": always(rng.randrange(6)), "slow": slow(rng.randrange(6), rng.randrange(1, 5)), "checkable": CHECKABLE, "halving": HALVING, "drawn": drawn(rng)}[name]
            of = y.Reader(q, "i", 0, rng.choice((0, 1, 2, 3, 4, 5, 9, 30)), rows=rng.choice((1, 2, 3, 4, 5, 7, 40)), refusals=rng.choice((1, 2, 3, 9)), work=rng.choice((2, 3, 4, 5, 6, 7, 9, 12, 40)))
            lie = replace(of, change=rng.choice(o.CHANGED + "yee"), at=q.start + rng.randrange(3), k=rng.randrange(1, 3))
            most = max((c for c, _ in read(Reader(of, p, 0), 300).calls), default=0)
            for r in (Reader(of, p, 300 * (1 + of.commands)), Reader(lie, p, 300 * (1 + of.commands)), Reader(lie, p, rng.randrange(60)), Reader(of, p, rng.randrange(1 + most * 3))):
                readers += 1
                now = read(r)
                rows, realised = now.read.rows(), now.read.realised()
                work += [(r.text("a"), now.all()), (r.text("n"), now.counted(len(rows)))]
                in_vain = bool(now.calls) and (now.undecided or now.read.why not in ("all", "unfinished"))
                if (rows != list(answers[:sum(realised)]) or sum(u for u, _ in now.calls) + now.left != r.steps or any(d > u for u, d in now.calls)
                        or len(now.calls) != r.of.commands - now.read.left[0] + in_vain):
                    fail(f"{r}: {now}")
                then = read(r, 300)
                if all(c < 300 for c, _ in then.calls):
                    # With so many steps for each call no program that is seen here changes its mind: CA35O's reader with this policy.
                    work.append((r.text("r"), then.read.all()))
                    seen["CA35O's reader goes on after the steps ran out"] += now.undecided and len(then.read.steps) > len(now.read.steps)
                    if (now.undecided and rows != then.read.rows()[:len(rows)]) or (not now.undecided and now.read != then.read):
                        fail(f"{r}: {now}, and with more {then}")
                    needs = max((c for c, _ in then.calls), default=0)
                    if now.undecided and r.steps >= (1 + r.of.commands) * needs:
                        fail(f"{r}: enough steps, and {now}")
                    seen["undecided with enough for each command, but not for one more call"] += now.undecided and not now.read.left[0]
                else:
                    seen["a program without an end"] += 1
                ends["undecided" if now.undecided else now.read.why] += 1
                reasons.update(reason for _, reason, _, _ in now.read.steps if reason)
                seen["undecided after some rows"] += now.undecided and bool(rows)
                seen["undecided after a refusal"] += now.undecided and any(reason for _, reason, _, _ in now.read.steps)
    a.run(program, work)
    if min(seen.values()) < 50 or len(ends) != 8 or min(ends.values()) < 50 or len(reasons) != 7:
        fail(f"some case is hardly reached: {seen}, {reasons}, {ends}")
    print(f"readers: {len(work)} requests for {readers} readers print what is expected")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  ends: {dict(sorted(ends.items()))}")
    print(f"  refused pages, by the reason: {dict(sorted(reasons.items()))}. The rows given out were the first ones in all")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    q = s.SMALL
    print("policy; commands, rows, refusals, work, steps | why it ends | passed | refused | rows | steps, comparisons of the program, comparisons of the reader, pages asked for, places looked at, rows made behind an "
          "overlong page, and first numbers that whoever answers tries, as GHC counted")

    def of(work: int, change: str = "g", k: int = 1, commands: int = 50, refusals: int = 50) -> "y.Reader":          # type: ignore[name-defined]
        return y.Reader(q, "i", 0, commands, change, q.start, k, rows=1000, refusals=refusals, work=work)
    for name, r in (
            ("counts to 100, 1 row", Reader(of(3, commands=5), slow(100, 1), 303 * 6)),
            ("the same, one step less", Reader(of(3, commands=5), slow(100, 1), 303 * 6 - 1)),
            ("the same, grant + 1 looks", Reader(of(2, commands=5), slow(100, 1), 303 * 6)),
            ("always 10", Reader(of(12), always(10), 51)),
            ("counts to 100, 10 rows, a wrong flag each time", Reader(of(120, "e"), slow(100, 10), 303 * 51)),
            ("counts to 100, 10 rows, a million too many each time", Reader(of(110, "y", 10**6), slow(100, 10), 303 * 51)),
            ("half after a refusal, a wrong flag each time", Reader(of(5000, "e"), HALVING, 10**5)),
            ("without an end", Reader(of(12), FOR_EVER, 10**4))):
        small = replace(r, of=replace(r.of, k=min(r.of.k, 1000)))
        now = read(small)
        text, count = l.entered(program, r.text("n"))
        asked = len(now.read.steps) + (now.read.why == "unfinished")
        # A call that runs out of steps begins one more, and so does one that ends without a grant.
        steps = sum(u for u, _ in now.calls) + now.undecided
        got = (count("exec", r"CA36O\.Language"), count("choose", r"CA36O\.Language"), count("smaller", r"CA21D\.Checking"), count("answer", r"CA31O\.Program") if r.of.change != "y" else count("further'45'rows", r"CA35O\.Program"), count("look", r"CA35O\.Meter"), count("further'45'rows", r"CA35O\.Program"), count("attempt", r"CA13D\.Threshold"))
        want = (steps, sum(d for _, d in now.calls), asked, asked)
        if text != now.counted(len(now.read.rows())) or got[:4] != want:
            fail(f"{r.text('n')}: {got}, expected {want}, and it prints {text!r}; expected {now.counted(len(now.read.rows()))!r}")
        print(f"{name}; {r.of.commands}, {r.of.rows}, {r.of.refusals}, {r.of.work}, {r.steps} | {'undecided' if now.undecided else now.read.why} | {len(now.read.realised())} | {len(now.read.refused())} | {len(now.read.rows())} | "
              f"{got[0] - now.undecided}, {got[1]}, {got[2]}, {got[3]}, {got[4]}, {got[5]}, {got[6]}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = s.ROWS
PLENTY: Final = 10**9


def line(grant: int, change: str = "g", work: int = PLENTY, commands: int | None = None) -> "y.Reader":              # type: ignore[name-defined]
    return y.Reader(s.LINE, "i", grant - 1, commands or ROWS // grant, change, s.LINE.start, rows=ROWS, refusals=ROWS // grant, work=work)


READS: Final[dict[str, Reader]] = {
    "2,000 of 10, granted at once": Reader(line(10), always(10), PLENTY),
    "2,000 of 10, counted to 10 first": Reader(line(10), slow(10, 10), PLENTY),
    "2,000 of 10, counted to 1,000 first": Reader(line(10), slow(1000, 10), PLENTY),
    "the same with steps for 20 calls": Reader(line(10), slow(1000, 10), 20 * 3003),
    "20,000 of 1, granted at once": Reader(line(1), always(1), PLENTY),
    "20,000 of 1, counted to 10 first": Reader(line(1), slow(10, 1), PLENTY),
    "2,000 of 10, all refused for the flag, counted to 10 first": Reader(line(10, "e"), slow(10, 10), PLENTY),
    "a program without an end, 100,000 steps": Reader(line(10), FOR_EVER, 10**5),
    "a program without an end, a million steps": Reader(line(10), FOR_EVER, 10**6),
    "one that doubles a number for ever, 100,000 steps": Reader(line(10), DOUBLES_FOR_EVER, 10**5),
    "one that doubles a number for ever, a million steps": Reader(line(10), DOUBLES_FOR_EVER, 10**6)}


def measure(program: Path, before: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked, wants, sizes = dict[tuple[str, str], str](), dict[tuple[str, str], str](), dict[tuple[str, str], str]()
    for name, r in READS.items():
        # The rows of this long equation are known without trying all pairs: only their number is printed.
        def ask(granted: int, grant: int, left: int, r: Reader = r) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
            reason = {"e": "more", "g": ""}[r.of.change]
            return reason, y.looks(reason, grant, grant), (), True

        now = follow(r, True, ask, lambda granted: f"rows left; {s.LINE.start}+{granted} {s.LINE.start + granted} more cut\n")
        rows = sum(now.read.realised())
        asked[name, "here"], wants[name, "here"] = r.text("n"), now.counted(rows)
        sizes[name, "here"] = f"{rows} | {len(now.read.refused())} | {sum(u for u, _ in now.calls)} | {sum(d for _, d in now.calls)}"
        if name in ("2,000 of 10, granted at once", "20,000 of 1, granted at once"):
            asked[name, "CA35O"], sizes[name, "CA35O"] = r.of.text("n"), f"{rows} | 0 | - | -"
            wants[name, "CA35O"] = now.read.counted(rows)
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, samples = dict[tuple[str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program if key[1] == "here" else before, asked[key])
            if sample.output != wants[key]:
                fail(f"{key}: prints {sample.output!r}; expected {wants[key]!r}")
            allocated[key] = sample.allocated
            samples.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "grants | reader | rows | refused | steps | comparisons | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program if key[1] == "here" else before, asked[key], b.FREQUENT).live
        lines.append(f"{key[0]} | {key[1]} | {sizes[key]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("grants", "reader", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(samples)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA36O/Steps", "CA36O/Right", "CA36O/Controls", *y.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca35o", "ca36o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca36o", "out")
        if sys.argv[1] == "measure":
            measure(program, b.build(root, "ca35o", "before"), Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        programs(program)
        compared(program)
        counts(b.build(root, "ca36o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
