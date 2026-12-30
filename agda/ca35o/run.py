#!/usr/bin/env python3
"""Step CA35O: a reader of the answers of x + 2 y = t with a limit on the work of checking refused pages, compiled
(doc/reports/REPORT-CA35O.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35o/run.py check'               # parts 1 and 2
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35o/run.py measure DIRECTORY'   # part 3: raw.csv and measured.txt

The right pages, the changes, and the verdict on one page are those of ca30o/run.py, whose rows come from trying all pairs within the bounds.
What a page costs is read from its length and the verdict, and not by going through it. The limits are written again here.

1. Eight policies with small limits, for small equations, every fuel around both ends, and every start up to two past the last row, with
   right and wrong pages. The client prints the rows, the grants as cut, the refusals with their looks, why it ends, what is left, and
   where the reader is. Where work ends it, CA34O's reader goes on to what the model of ca34o/run.py says.
2. No proof is compiled in, and GHC counts the places that are looked at, the rows that are checked, and the rows that someone made for it.
3. Time, allocation and live data, beside CA34O's reader for the same policy. No threshold.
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
from dataclasses import dataclass, fields, replace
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


y: Final = loaded("ca34o")              # the same without a limit on the work
a, e, s = y.a, y.e, y.s                 # one budget, lists of grants, sequences
o, l, b, m = y.o, y.l, y.b, y.m         # one page and two, GHC's counts by name, builds, samples


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Reader(y.Reader):                 # type: ignore[name-defined,misc]
    work: int = 0

    def text(self, task: str) -> str:
        return f"{super().text(task)} {self.work}"

    def without(self) -> "y.Reader":    # type: ignore[name-defined]
        """CA34O's reader with the same budgets"""
        return y.Reader(**{f.name: getattr(self, f.name) for f in fields(y.Reader)})

    def next_grant(self, reason: str, last: int, rows: int, refusals: int, work: int) -> int:
        if self.policy == "w":          # all rows that are left, or 1 after a refusal, if so many can be checked
            return min(1 if reason else rows, max(work - 2, 0))
        return self.wanted(reason, last, rows, refusals)

    def page(self, q: "o.Asked", left: int) -> "o.Page":        # type: ignore[name-defined]
        if self.change != "y":
            return super().page(q, left)
        p = o.right(q)
        return replace(p, rows=p.rows + ((0, 0),) * self.k) if q.start == self.at and left >= self.until else p


def looks(verdict: str, rows: int, grant: int) -> int:
    """All rows and the end of the list, and then the row behind it, if nothing was wrong before"""
    match verdict:
        case "question": return 0
        case "long": return grant + 1
        case "row" | "next" | "status": return rows + 1
        case _: return rows + 2


Step = tuple[int, str, int, tuple[tuple[int, int], ...]]                # grant as cut, reason of a refusal, its looks, rows
Left = tuple[int, int, int, int]                                        # commands, rows, refusals, work


@dataclass(frozen=True)
class Read:
    steps: tuple[Step, ...]
    why: str                                                            # all, zero, commands, refusals, rows, work or unfinished
    wanted: int
    half: int                                                           # looks at a page whose check isn't finished
    left: Left
    where: str

    def realised(self) -> tuple[int, ...]:
        return tuple(n for n, reason, _, _ in self.steps if not reason)

    def refused(self) -> tuple[tuple[int, int], ...]:
        return tuple((n, c) for n, reason, c, _ in self.steps if reason)

    def rows(self) -> list[tuple[int, int]]:
        return [v for _, _, _, rows in self.steps for v in rows]

    def last(self) -> str:
        return " ".join((self.why, *map(str, (self.wanted, self.half, *self.left)), self.where))

    def all(self) -> str:
        return "".join(f"{n} {reason} {c}; " if reason else f"{n}:{''.join(f' {x},{y_}' for x, y_ in rows)}; " for n, reason, c, rows in self.steps) + self.last()

    def counted(self, rows: int) -> str:
        refused = self.refused()
        return f"{len(self.realised())} {rows} {len(refused)} {sum(self.realised())} {sum(n for n, _ in refused)} {sum(c for _, c in refused)} {self.last()}"


NOT_CHECKED: Final = "not checked\n"                                    # the page of length 0 at the start has two looks


def steps_of(r: Reader, more: bool, ask: Callable[[int, int, int], tuple[str, int, tuple[tuple[int, int], ...], bool]]) -> tuple[tuple[Step, ...], str, int, int, Left]:
    """`ask` gets the rows granted so far, the grant and the commands that are left, and says the verdict, the cost, the rows, and whether more follow."""
    steps, reason, last = list[Step](), "", 0
    commands, rows, refusals, work = r.commands, r.rows, r.refusals, r.work
    while more:
        wanted = r.next_grant(reason, last, rows, refusals, work)
        for why, budget in (("zero", wanted), ("commands", commands), ("refusals", refusals), ("rows", rows), ("work", work)):
            if not budget:
                return tuple(steps), why, wanted, 0, (commands, rows, refusals, work)
        last, commands = min(wanted, rows), commands - 1
        reason, cost, page, further = ask(r.rows - rows, last, commands)
        if cost > work:
            return tuple(steps), "unfinished", last, work, (commands, rows, refusals, 0)
        if reason:
            refusals, work = refusals - 1, work - cost
        else:
            rows, more = rows - last, further
        steps.append((last, reason, cost if reason else 0, page))
    return tuple(steps), "all", 0, 0, (commands, rows, refusals, work)


def read(r: Reader) -> Read:
    def ask(granted: int, grant: int, left: int) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
        so_far = o.right(replace(r.start, most=granted))
        question = replace(r.start, start=so_far.next, most=grant)
        page = r.page(question, left)
        verdict = o.verdict(question, page)
        cost = looks(verdict, len(page.rows), grant)
        return ("", cost, page.rows, page.more) if verdict == "ok" else (verdict, cost, (), False)

    steps, why, wanted, half, left = steps_of(r, o.right(r.start).more, ask)
    # Where it is comes from the answers, and not from the pages.
    whole = o.right(replace(r.start, most=sum(n for n, wrong, _, _ in steps if not wrong)))
    standing = ("rows left" + ", and the search is over" * whole.ended) if whole.more else "none ever" if whole.ended else "none yet"
    return Read(steps, why, wanted, half, left, f"{standing}; {s.end_of(whole)}\n")


# 1 ------------------------------------------------------------------------------------------------------------------------------

def compared(program: Path) -> None:
    rng, work = random.Random(97), list[tuple[str, str]]()
    seen, reasons, ends = Counter[str](), Counter[str](), Counter[str]()
    readers, questions = 0, e.questions()[::3]
    for q in questions:
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for policy in "dhioacsw":
            right = Reader(q, policy, rng.randrange(5), rng.choice((2, 3, 4, 5, 6, 9, 30)), rows=rng.choice((1, 2, 3, 4, 5, 7, 40)), refusals=rng.choice((1, 2, 3, 9)), work=rng.choice((2, 3, 4, 5, 6, 7, 9, 12, 40)))
            lie = replace(right, change=rng.choice(o.CHANGED + "yee"), at=q.start + rng.randrange(3), k=rng.randrange(1, 3))
            few = replace(right, change="c", k=rng.randrange(3))
            for r in (right, lie, replace(lie, until=max(right.commands - rng.randrange(1, 4), 0)), few, replace(lie, work=rng.randrange(2)), replace(lie, work=lie.refusals * (lie.rows + 2))):
                readers += 1
                if r.work < 2:
                    work += [(r.text(task), NOT_CHECKED) for task in "an"]
                    seen["the start isn't checked"] += 1
                    continue
                now = read(r)
                rows, realised, refused = now.rows(), now.realised(), now.refused()
                work += [(r.text("a"), now.all()), (r.text("n"), now.counted(len(rows)))]
                half = now.why == "unfinished"
                spent = sum(c for _, c in refused)
                if (rows != list(answers[:sum(realised)]) or now.left != (r.commands - len(now.steps) - half, r.rows - sum(realised), r.refusals - len(refused), r.work - spent - now.half)
                        or min(now.left) < 0 or any(c > n + 2 for n, c in refused)):
                    fail(f"{r}: {now}")
                if now.why in ("work", "unfinished") and (now.left[3] or r.work >= r.refusals * (r.rows + 2) or half and policy == "w"):
                    fail(f"{r}: enough work, and {now}")
                if policy != "w":               # CA34O's reader goes on to what its own model says
                    then = y.read(r)
                    work.append((r.text("r"), then.all()))
                    seen["CA34O's reader goes on"] += now.why in ("work", "unfinished") and len(then.steps) > len(now.steps)
                reasons.update(reason for _, reason, _, _ in now.steps if reason)
                ends[now.why] += 1
                seen["unfinished, after some rows and a refusal"] += half and bool(rows) and bool(refused)
                seen["a right page isn't finished"] += half and r is right
                seen["wrong final flags use all work"] += now.why == "work" and {reason for _, reason, _, _ in now.steps if reason} == {"more"}
                seen["overlong pages use all work"] += now.why in ("work", "unfinished") and {reason for _, reason, _, _ in now.steps if reason} == {"long"}
                seen["a short last page passes"] += now.why == "all" and bool(now.steps) and now.steps[-1][0] > len(now.steps[-1][3])
                seen["all rows with less work than the looks at right pages"] += now.why == "all" and not refused and r.work < sum(len(v) + 2 for _, _, _, v in now.steps)
    a.run(program, work)
    if min(seen.values()) < 50 or len(seen) != 8 or len(reasons) != 7 or len(ends) != 7 or min(ends.values()) < 100:
        fail(f"some case is hardly reached: {seen}, {reasons}, {ends}")
    print(f"readers: {len(work)} requests for {readers} readers and {len(questions)} questions print what is expected")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  ends: {dict(sorted(ends.items()))}")
    print(f"  refused pages, by the reason: {dict(sorted(reasons.items()))}. The rows given out were the first ones in all")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("policy; commands, rows, refusals, work | passed | refused | rows | looks at refused pages | pages asked for, places looked at, rows checked, and rows made behind an overlong page, as GHC counted")
    left = len(o.answers(s.SMALL.t, s.SMALL.b, s.SMALL.c, s.SMALL.fuel)) - s.SMALL.start
    at = s.SMALL.start

    def always_10(work: int, change: str = "g", k: int = 1, refusals: int = 50, policy: str = "i") -> Reader:
        return Reader(s.SMALL, policy, 9, 50, change, at, k, rows=1000, refusals=refusals, work=work)

    # Places: the rows and the end of each list, and one entry more where the work is out. The page of length 0 at the start has one place.
    # Rows checked: also the look-ahead of each page that comes to it.
    for name, r, places, checked, made in (
            ("always 10, right; 50, 1000, 50, 12", always_10(12), left + 20 + 1, left + 20 + 1, 0),
            ("the same with 11", always_10(11), 11 + 1, 10 + 1, 0),
            ("what 12 can check, right; the same", always_10(12, policy="w"), left + 20 + 1, left + 20 + 1, 0),
            ("always 10, a wrong flag at the first page; 50, 1000, 50, 100", always_10(100, "e"), 8 * 11 + 5 + 1, 8 * 11 + 4 + 1, 0),
            ("the same with 600", always_10(600, "e"), 50 * 11 + 1, 50 * 11 + 1, 0),
            ("always 10, and a million rows too many; 50, 1000, 50, 100", always_10(100, "y", 10**6), 9 * 11 + 2 + 1, 9 * 10 + 1 + 1, 9),
            ("the same with 1 refusal", always_10(100, "y", 10**6, 1), 11 + 1, 10 + 1, 1)):
        small = replace(r, k=min(r.k, 1000))
        now = read(small)
        text, count = l.entered(program, r.text("n"))
        got = (count("answer", r"CA31O\.Program") if r.change != "y" else len(now.steps) + bool(now.half), count("look", r"CA35O\.Meter"), count("check", r"CA28K\.Check"), count("further'45'rows", r"CA35O\.Program"))
        want = (len(now.steps) + bool(now.half), places, checked, made)
        if text != now.counted(len(now.rows())) or got != want:
            fail(f"{r.text('n')}: {got}, expected {want}, and it prints {text!r}")
        print(f"{name} | {len(now.realised())} | {len(now.refused())} | {len(now.rows())} | {sum(c for _, c in now.refused()) + now.half} | {', '.join(map(str, got))}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = s.ROWS
PLENTY: Final = 10**9
READS: Final[dict[str, Reader]] = {
    "20,000 of 1": Reader(s.LINE, "i", 0, ROWS, rows=ROWS, refusals=1, work=3),
    "2,000 of 10": Reader(s.LINE, "i", 9, ROWS // 10, rows=ROWS, refusals=1, work=12),
    "20 of 1,000": Reader(s.LINE, "i", 999, ROWS // 1000, rows=ROWS, refusals=1, work=1002),
    "2,000 of 10, all refused for the flag": Reader(s.LINE, "i", 9, ROWS // 10, "e", s.LINE.start, rows=ROWS, refusals=ROWS // 10, work=PLENTY),
    "the same with work for 20": Reader(s.LINE, "i", 9, ROWS // 10, "e", s.LINE.start, rows=ROWS, refusals=ROWS // 10, work=240),
    "2,000 of 10, each a million rows too long": Reader(s.LINE, "i", 9, ROWS // 10, "y", s.LINE.start, 10**6, rows=ROWS, refusals=ROWS // 10, work=PLENTY)}


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked, wants, sizes = dict[tuple[str, str], str](), dict[tuple[str, str], str](), dict[tuple[str, str], str]()
    for name, r in READS.items():
        # The rows of this long equation are known without trying all pairs: only their number is printed.
        def ask(granted: int, grant: int, left: int, r: Reader = r) -> tuple[str, int, tuple[tuple[int, int], ...], bool]:
            reason = {"e": "more", "y": "long", "g": ""}[r.change]
            return reason, looks(reason, grant, grant), (), True

        steps, why, wanted, half, left = steps_of(r, True, ask)
        now = Read(steps, why, wanted, half, left, "")
        rows, refused = sum(now.realised()), now.refused()
        end = f"rows left; {s.LINE.start}+{rows} {s.LINE.start + rows} more cut\n"
        asked[name, "here"], wants[name, "here"] = r.text("n"), now.counted(rows) + end
        sizes[name, "here"] = f"{len(now.realised())} | {len(refused)} | {rows} | {sum(c for _, c in refused)}"
        if why != "work" and r.change != "y":
            asked[name, "CA34O"] = r.without().text("n")
            wants[name, "CA34O"] = f"{len(now.realised())} {rows} {len(refused)} {rows} {sum(n for n, _ in refused)} {why} {wanted} {' '.join(map(str, left[:3]))} {end}"
            sizes[name, "CA34O"] = f"{len(now.realised())} | {len(refused)} | {rows} | -"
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
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})", "grants | reader | pages passed | refused | rows | looks at refused pages | median ms (least to most) | allocated MB | most live MB"]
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

PROOFS: Final = ("CA35O/Cost", "CA35O/Right", "CA35O/Controls", *y.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca35o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca35o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        compared(program)
        counts(b.build(root, "ca35o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
