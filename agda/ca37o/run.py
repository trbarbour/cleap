#!/usr/bin/env python3
"""Step CA37O: CA36O's reader with a largest number for its policy, compiled (doc/reports/REPORT-CA37O.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37o/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37o/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

Programs, right and wrong pages, and the reader without the new limit are those of ca36o/run.py. Here is one more way to run a program: with
the largest number, and with a count of comparisons, additions and subtractions.

1. Single calls: the client says the same (a grant, undecided or too large), leaves as many steps and does as many operations. Without the
   limit CA36O's model grants the same, or a number was too large. 2^steps times the largest number at the start is always enough.
2. The reader, with drawn and named programs, right and wrong pages and small limits. Where a number was too large CA36O's reader goes on to
   what comes in one go.
3. No proof is compiled in, and GHC counts the steps and the operations.
4. Time, allocation and live data, beside CA36O's reader, and beside a copy that doesn't work out its counts at each test. No threshold.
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


g: Final = loaded("ca36o")              # the same without the new limit
y = g.y
a, e, s, o, l, b, m = y.a, y.e, y.s, y.o, y.l, y.b, y.m


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37o: {message}")


# A program with a largest number ------------------------------------------------------------------------------------------------

class OutOfSteps(Exception):
    pass


class TooLarge(Exception):
    pass


@dataclass(frozen=True)
class Call:
    said: str                           # "", "undecided" or "too large"
    grant: int
    left: int
    compared: int
    summed: int
    largest: int                        # of all numbers that were there, the refused one not counted

    def work(self) -> str:
        return f"{self.compared}+{self.summed}"

    def text(self) -> str:
        return {"": f"{self.grant} {self.left} ", "undecided": "undecided ", "too large": f"too large {self.left} "}[self.said] + self.work() + "\n"


def call(p: "g.Block", inputs: tuple[int, int, int, int, int], steps: int, largest: int) -> Call:           # type: ignore[name-defined]
    left, compared, summed, seen, variables = steps, 0, 0, 0, [0, 0]

    def pay() -> None:
        nonlocal left
        if not left:
            raise OutOfSteps
        left -= 1

    def value(one: "g.Atom") -> int:                # type: ignore[name-defined]
        nonlocal compared, seen
        if one.kind == 2:
            return variables[one.n]
        compared += 1
        n = one.n if one.kind == 0 else inputs[one.n]
        if n > largest:
            raise TooLarge
        seen = max(seen, n)
        return n

    def less(a_: "g.Atom", b_: "g.Atom") -> bool:   # type: ignore[name-defined]
        nonlocal compared
        pay()
        first, second = value(a_), value(b_)
        compared += 1
        return first < second

    def calculated(first: int, minus: bool, second: int) -> int:
        nonlocal compared, summed, seen
        summed += 1
        if minus:
            return max(first - second, 0)
        compared += 1
        if first + second > largest:
            raise TooLarge
        summed += 1
        seen = max(seen, first + second)
        return first + second

    def run(block: "g.Block") -> None:              # type: ignore[name-defined]
        for one in block:
            match one:
                case g.Set(at, a_, minus, b_):
                    pay()
                    first, second = value(a_), value(b_)
                    variables[at] = calculated(first, minus, second)
                case g.Give(a_):
                    pay()
                    raise g.Granted(value(a_))
                case g.When(a_, b_, yes, no): run(yes if less(a_, b_) else no)
                case g.While(a_, b_, body):
                    while less(a_, b_):
                        run(body)
        pay()

    try:
        run(p)
    except g.Granted as grant:
        return Call("", grant.args[0], left, compared, summed, seen)
    except OutOfSteps:
        return Call("undecided", 0, 0, compared, summed, seen)
    except TooLarge:
        return Call("too large", 0, left, compared, summed, seen)
    return Call("", 0, left, compared, summed, seen)


num, inp, var, X, Y = g.num, g.inp, g.var, g.X, g.Y


def doubled(n: int) -> "g.Block":                   # type: ignore[name-defined]
    """2^n rows, n doublings and nothing else"""
    return g.Set(0, num(1), False, num(0)), *(g.Set(0, X, False, X) for _ in range(n)), g.Give(X)


# 9 less the rows that are left, eight times, and then one row: larger from call to call
GROWS: Final = (g.Set(0, num(9), True, g.ROWS_LEFT), g.Set(0, X, False, X), g.Set(0, X, False, X), g.Set(0, X, False, X), g.Give(num(1)))

# After a refusal, eight times what was asked for
AFTER_REFUSAL: Final = (g.Set(0, g.REFUSED, False, g.REFUSED), g.Set(0, X, False, X), g.Set(0, X, False, X), g.Give(num(2)))


def numerals(p: "g.Block") -> list[int]:            # type: ignore[name-defined]
    found: list[int] = []
    for one in p:
        match one:
            case g.Set(_, a_, _, b_): atoms, blocks = (a_, b_), ()
            case g.Give(a_): atoms, blocks = (a_,), ()
            case g.When(a_, b_, yes, no): atoms, blocks = (a_, b_), (yes, no)
            case g.While(a_, b_, body): atoms, blocks = (a_, b_), (body,)
        found += [at.n for at in atoms if at.kind == 0] + [n for q in blocks for n in numerals(q)]
    return found


# 1 ------------------------------------------------------------------------------------------------------------------------------

def programs(program: Path) -> None:
    rng, work, seen = random.Random(109), list[tuple[str, str]](), Counter[str]()
    named = [g.always(3), g.slow(4, 1), g.CHECKABLE, g.HALVING, g.FOR_EVER, (), g.doubling(3), g.DOUBLES_FOR_EVER, doubled(5), GROWS]
    for at in range(3000):
        p = named[at % len(named)] if at < 1500 else g.drawn(rng)
        inputs = tuple(rng.choice((0, 1, 2, 3, 7, 20, 10**30)) for _ in range(5))
        for steps, largest in ((rng.randrange(8), rng.randrange(6)), (rng.randrange(60), rng.randrange(40)), (300, rng.randrange(1000)), (300, 10**40)):
            now, before = call(p, inputs, steps, largest), g.call(p, inputs, steps)               # type: ignore[arg-type]
            work.append((f"e {' '.join(map(str, (*inputs, steps, largest, *g.coded(p))))}", now.text()))
            paid = steps - now.left
            if now.largest > largest or now.compared + now.summed > 5 * paid or now.left > steps:
                fail(f"{p}, {inputs}, {steps}, {largest}: {now}")
            if now.said != "too large" and ((before.grant is None) != (now.said == "undecided") or (not now.said and (before.grant, before.left) != (now.grant, now.left))):
                fail(f"{p}, {inputs}, {steps}, {largest}: {now}, and without the limit {before}")
            enough = 2**steps * max(*inputs, *numerals(p), 0)
            if call(p, inputs, steps, enough).said == "too large":                                # type: ignore[arg-type]
                fail(f"{p}, {inputs}, {steps}: {enough} isn't enough")
            # The largest number that was there is just enough, and one less isn't.
            if now.said != "too large" and now.largest:
                exact, less = call(p, inputs, steps, now.largest), call(p, inputs, steps, now.largest - 1)        # type: ignore[arg-type]
                if exact != now or less.said != "too large":
                    fail(f"{p}, {inputs}, {steps}: {now}, {exact} and {less}")
                seen["one less than the largest is too little"] += 1
            seen[now.said or ("grants 0" if not now.grant else "grants some")] += 1
            seen["too large, without steps left"] += now.said == "too large" and not now.left
            seen["too large, and undecided without the limit"] += now.said == "too large" and before.grant is None
            seen["a large input that nobody reads"] += max(inputs) > largest and now.said != "too large"
    a.run(program, work)
    for wrong in ("e 1 1 1 1 0 9 9", "e 1 1 1 1 0 9 9 1 0 0 1 0 0 1", "e 1 1 1 1 0 9 9 2 3 0 0", "ag 1", "l 1 a"):
        if (text := m.sampled(program, wrong).output) != "not a request\n":
            fail(f"{wrong}: {text!r}")
    if min(seen.values()) < 100:
        fail(f"some case is rare: {seen}")
    print(f"programs: {len(work)} calls say what is expected, with as many steps left and as many operations; {dict(sorted(seen.items()))}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Reader:
    of: "g.Reader"                                  # type: ignore[name-defined]
    largest: int

    def text(self, task: str) -> str:
        r, q = self.of.of, self.of.of.start
        return (f"{task}{r.change} {q.t} {q.b} {q.c} {q.fuel} {q.start} {r.at} {r.k} {r.until} {r.commands} {r.rows} {r.refusals} {r.work} {self.of.steps} {self.largest} "
                + " ".join(map(str, g.coded(self.of.program))))


@dataclass(frozen=True)
class Read:
    read: "y.Read"                                  # type: ignore[name-defined]
    calls: tuple[Call, ...]
    paid: tuple[int, ...]                           # steps of each
    left: int
    said: str

    def ending(self) -> str:
        last = f"{self.paid[-1]}/{self.calls[-1].work()}" if self.said or self.read.why != "all" else "-"
        return f"{last} {self.left} {self.said + ' ' if self.said else ''}{self.read.last()}"

    def all(self) -> str:
        shown = "".join(f"{n} {reason} {c}; {u}/{d.work()}; " if reason else f"{n}:{''.join(f' {x_},{y_}' for x_, y_ in rows)}; {u}/{d.work()}; "
                        for (n, reason, c, rows), u, d in zip(self.read.steps, self.paid, self.calls))
        return shown + self.ending()

    def counted(self, rows: int) -> str:
        done, refused = len(self.read.steps), self.read.refused()
        return (f"{len(self.read.realised())} {rows} {len(refused)} {sum(c for _, c in refused)} {sum(self.paid[:done])} "
                f"{sum(c.compared for c in self.calls[:done])}+{sum(c.summed for c in self.calls[:done])} | {self.ending()}")


Asked = Callable[[int, int, int], tuple[str, int, tuple[tuple[int, int], ...], bool]]


def follow(r: Reader, more: bool, ask: Asked, where: Callable[[int], str]) -> Read:
    """`ask` is as in ca35o/run.py."""
    done, calls, paid, reason, last = list["y.Step"](), list[Call](), list[int](), "", 0          # type: ignore[name-defined]
    of = r.of.of
    commands, rows, refusals, work, steps = of.commands, of.rows, of.refusals, of.work, r.of.steps

    def ends(why: str, wanted: int = 0, half: int = 0, said: str = "") -> Read:
        granted = sum(n for n, wrong, _, _ in done if not wrong)
        return Read(y.Read(tuple(done), why, wanted, half, (commands, rows, refusals, 0 if half else work), where(granted)), tuple(calls), tuple(paid), steps, said)
    while more:
        now = call(r.of.program, (commands, rows, refusals, work, last if reason else 0), steps, r.largest)
        calls.append(now)
        paid.append(steps - now.left)
        steps = now.left
        if now.said:
            return ends("all", said=now.said)
        for why, budget in (("zero", now.grant), ("commands", commands), ("refusals", refusals), ("rows", rows), ("work", work)):
            if not budget:
                return ends(why, now.grant)
        last, commands = min(now.grant, rows), commands - 1
        reason, cost, page, further = ask(of.rows - rows, last, commands)
        if cost > work:
            return ends("unfinished", last, work)
        if reason:
            refusals, work = refusals - 1, work - cost
        else:
            rows, more = rows - last, further
        done.append((last, reason, cost if reason else 0, page))
    return ends("all")


def read(r: Reader) -> Read:
    of = r.of.of
    start = of.start

    def ask(granted: int, grant: int, left: int) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
        so_far = o.right(replace(start, most=granted))
        question = replace(start, start=so_far.next, most=grant)
        page = of.page(question, left)
        verdict = o.verdict(question, page)
        cost = y.looks(verdict, len(page.rows), grant)
        return ("", cost, page.rows, page.more) if verdict == "ok" else (verdict, cost, (), False)

    def where(granted: int) -> str:
        whole = o.right(replace(start, most=granted))
        standing = ("rows left" + ", and the search is over" * whole.ended) if whole.more else "none ever" if whole.ended else "none yet"
        return f"{standing}; {s.end_of(whole)}\n"
    return follow(r, o.right(start).more, ask, where)


def compared(program: Path) -> None:
    rng, work = random.Random(113), list[tuple[str, str]]()
    seen, ends = Counter[str](), Counter[str]()
    readers = 0
    for q in e.questions()[::3]:
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for name in ("always", "slow", "checkable", "halving", "grows", "after a refusal", "drawn", "drawn"):
            p = {"always": g.always(rng.randrange(6)), "slow": g.slow(rng.randrange(6), rng.randrange(1, 5)), "checkable": g.CHECKABLE, "halving": g.HALVING, "grows": GROWS, "after a refusal": AFTER_REFUSAL, "drawn": g.drawn(rng)}[name]
            of = y.Reader(q, "i", 0, rng.choice((0, 1, 2, 3, 4, 5, 9, 30)), rows=9 if name == "grows" else rng.choice((1, 2, 3, 4, 5, 7, 40)), refusals=rng.choice((1, 2, 3, 9)), work=rng.choice((2, 3, 4, 5, 6, 7, 9, 12, 40)))
            lie = replace(of, change=rng.choice(o.CHANGED + "yee"), at=q.start + rng.randrange(3), k=rng.randrange(1, 3))
            for r in (Reader(g.Reader(of, p, 300 * (1 + of.commands)), 10**6), Reader(g.Reader(of, p, 500), rng.randrange(12)), Reader(g.Reader(lie, p, 500), rng.randrange(3, 45)), Reader(g.Reader(lie, p, rng.randrange(60)), rng.randrange(3, 12))):
                readers += 1
                now, before = read(r), g.read(r.of)
                bare = replace(before, calls=tuple((c, 0) for c, _ in before.calls))
                work += [(r.text("a"), now.all()), (r.text("n"), now.counted(len(now.read.rows()))), (r.text("r"), bare.all())]
                rows = now.read.rows()
                if rows != list(answers[:sum(now.read.realised())]) or rows != before.read.rows()[:len(rows)] or sum(now.paid) + now.left != r.of.steps:
                    fail(f"{r}: {now}, and without the limit {before}")
                if now.said != "too large" and (now.read != before.read or now.paid != tuple(c for c, _ in before.calls) or (now.said == "undecided") != before.undecided):
                    fail(f"{r}: {now}, and without the limit {before}")
                ends[now.said or now.read.why] += 1
                if now.said == "too large":
                    seen["too large after some rows"] += bool(rows)
                    seen["too large after a refusal"] += any(reason for _, reason, _, _ in now.read.steps)
                    seen["too large in a last call without a command"] += not now.read.left[0]
                    seen["CA36O's reader goes on after it"] += len(before.read.steps) > len(now.read.steps)
                    seen["steps ran out without the limit"] += before.undecided
    a.run(program, work)
    if min(seen.values()) < 50 or len(ends) != 9 or min(ends.values()) < 50:
        fail(f"some case is hardly reached: {seen}, {ends}")
    print(f"readers: {len(work)} requests for {readers} readers print what is expected")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  ends: {dict(sorted(ends.items()))}. The rows given out were the first ones in all")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    q = s.SMALL
    print("policy; commands, rows, refusals, work, steps, largest | why it ends | rows | steps, comparisons and sums of the program, and pages asked for, as GHC counted")

    def of(work: int, commands: int = 50) -> "y.Reader":          # type: ignore[name-defined]
        return y.Reader(q, "i", 0, commands, "g", q.start, 1, rows=1000, refusals=50, work=work)
    for name, r in (
            ("counts to 100, 1 row", Reader(g.Reader(of(3, 5), g.slow(100, 1), 303 * 6), 1000)),
            ("the same, largest 99", Reader(g.Reader(of(3, 5), g.slow(100, 1), 303 * 6), 99)),
            ("always 10", Reader(g.Reader(of(12), g.always(10), 51), 10)),
            ("all that can be checked", Reader(g.Reader(of(12), g.CHECKABLE, 10**4), 1000)),
            ("the same, largest 999", Reader(g.Reader(of(12), g.CHECKABLE, 10**4), 999)),
            ("doubles for ever", Reader(g.Reader(of(12), g.DOUBLES_FOR_EVER, 10**4), 2**100)),
            ("without an end", Reader(g.Reader(of(12), g.FOR_EVER, 10**4), 1))):
        now = read(r)
        text, count = l.entered(program, r.text("n"))
        steps = sum(now.paid) + (now.said == "undecided")
        asked = len(now.read.steps) + (now.read.why == "unfinished")
        want = (steps, sum(c.compared + c.summed for c in now.calls), asked)
        got = (count("exec", r"CA37O\.Bounded"), count("counted", r"CA37O\.Bounded"), count("smaller", r"CA21D\.Checking"))
        if text != now.counted(len(now.read.rows())) or got != want:
            fail(f"{r.text('n')}: {got}, expected {want}, and it prints {text!r}; expected {now.counted(len(now.read.rows()))!r}")
        print(f"{name}; {r.of.of.commands}, {r.of.of.rows}, {r.of.of.refusals}, {r.of.of.work}, {r.of.steps}, {r.largest if r.largest < 10**6 else '2^100'} | {now.said or now.read.why} | {len(now.read.rows())} | "
              f"{sum(now.paid)}, {got[1]}, {got[2]}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
WORD: Final = 2**62


def at_the_top(bits: int) -> "g.Block":             # type: ignore[name-defined]
    """x doubles while it is small enough, and then y = x - x and y = x + y for ever: each step on a number of so many bits"""
    return *g.doubling(bits)[:-1], g.While(num(0), num(1), (g.Set(1, X, True, X), g.Set(1, X, False, Y)))


READS: Final[dict[str, Reader]] = {
    "2,000 of 10, granted at once": Reader(g.READS["2,000 of 10, granted at once"], WORD),
    "2,000 of 10, counted to 10 first": Reader(g.READS["2,000 of 10, counted to 10 first"], WORD),
    "2,000 of 10, counted to 1,000 first": Reader(g.READS["2,000 of 10, counted to 1,000 first"], WORD),
    "the same with 999 as the largest number": Reader(g.READS["2,000 of 10, counted to 1,000 first"], 999),
    "20,000 of 1, granted at once": Reader(g.READS["20,000 of 1, granted at once"], WORD),
    "without an end, a million steps": Reader(g.READS["a program without an end, a million steps"], WORD),
    "doubles for ever, a million steps, 2^62": Reader(g.READS["one that doubles a number for ever, a million steps"], WORD),
    "doubles for ever, a million steps, 2^100000": Reader(g.READS["one that doubles a number for ever, a million steps"], 2**100000)}
# Also in a copy that doesn't work out its counts at each test
LAZY: Final = ("without an end, a million steps", "doubles for ever, a million steps, 2^100000")
# One call each: steps on a number of so many bits, and a program that is nothing but a long numeral
BITS: Final = (60, 1000, 10000, 100000)
DIGITS: Final = (1000, 4000, 16000)


def measure(program: Path, before: Path, lazy: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    sys.set_int_max_str_digits(0)
    asked, wants, sizes = dict[tuple[str, str], str](), dict[tuple[str, str], str](), dict[tuple[str, str], str]()
    for name, r in READS.items():
        # The rows of this long equation are known without trying all pairs: only their number is printed.
        def ask(granted: int, grant: int, left: int) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
            return "", y.looks("", grant, grant), (), True

        def where(granted: int) -> str:
            return f"rows left; {s.LINE.start}+{granted} {s.LINE.start + granted} more cut\n"
        now = follow(r, True, ask, where)
        rows = sum(now.read.realised())
        asked[name, "here"], wants[name, "here"] = r.text("n"), now.counted(rows)
        sizes[name, "here"] = f"{rows} | {sum(now.paid)} | {sum(c.compared + c.summed for c in now.calls)}"
        if name not in ("the same with 999 as the largest number", "doubles for ever, a million steps, 2^100000"):
            then = g.follow(r.of, True, ask, where)
            asked[name, "CA36O"], wants[name, "CA36O"] = r.of.text("n"), then.counted(sum(then.read.realised()))
            sizes[name, "CA36O"] = f"{sum(then.read.realised())} | {sum(u for u, _ in then.calls)} | -"
    inputs = (9, 9, 9, 9, 0)
    for bits in BITS:
        p, steps = at_the_top(bits), 4 * bits + 100000
        name = f"100,000 steps on a number of {bits:,} bits"
        now = call(p, inputs, steps, 2**bits)
        asked[name, "here"], wants[name, "here"], sizes[name, "here"] = f"e {' '.join(map(str, (*inputs, steps, 2**bits, *g.coded(p))))}", now.text(), f"- | {steps - now.left} | {now.compared + now.summed}"
    for digits in DIGITS:
        name, p = f"a numeral of {digits:,} digits, largest 9", g.always(10**(digits - 1))
        now = call(p, inputs, 5, 9)
        asked[name, "here"], wants[name, "here"], sizes[name, "here"] = f"e {' '.join(map(str, (*inputs, 5, 9, *g.coded(p))))}", now.text(), f"- | {5 - now.left} | {now.compared + now.summed}"
        asked[name, "numeral not worked out"], wants[name, "numeral not worked out"], sizes[name, "numeral not worked out"] = asked[name, "here"].replace("e ", "l ", 1), f"{7 + len(g.coded(p))}\n", "- | - | -"
    for name in LAZY:
        asked[name, "lazy counts"], wants[name, "lazy counts"], sizes[name, "lazy counts"] = asked[name, "here"], wants[name, "here"], sizes[name, "here"]
    clients = {"CA36O": before, "lazy counts": lazy}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, samples = dict[tuple[str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(clients.get(key[1], program), asked[key])
            if sample.output != wants[key]:
                fail(f"{key}: prints {sample.output!r}; expected {wants[key]!r}")
            allocated[key] = sample.allocated
            samples.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "policy | reader | rows | steps | operations | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        # With lazy counts a complete collection at every turn takes minutes. The usual ones say too little, if anything.
        live = m.sampled(clients.get(key[1], program), asked[key], () if key[1] == "lazy counts" else b.FREQUENT).live
        lines.append(f"{key[0]} | {key[1]} | {sizes[key]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("policy", "reader", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(samples)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA37O/Costs", "CA37O/Against", "CA37O/Right", "CA37O/Controls", *g.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca36o", "ca37o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca37o", "out")
        if sys.argv[1] == "measure":
            before, bounded = b.build(root, "ca36o", "before"), root / "clients" / "CA37O" / "Bounded.agda"
            text = bounded.read_text()
            if text.count("after (settled v l) (") != 1:
                fail("the copy with lazy counts can't be made")
            bounded.write_text(text.replace("after (settled v l) (", "("))
            measure(program, before, b.build(root, "ca37o", "lazy"), Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        programs(program)
        compared(program)
        counts(b.build(root, "ca37o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
