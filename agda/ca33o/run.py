#!/usr/bin/env python3
"""Step CA33O: a reader of the answers of x + 2 y = t whose next grant depends on the last reply, compiled (doc/reports/REPORT-CA33O.md).
Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33o/run.py check'               # parts 1 and 2
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33o/run.py measure DIRECTORY'   # part 3: raw.csv and measured.txt

The right pages, the changes, and the verdict on one page are those of ca30o/run.py, whose rows come from trying all pairs within the bounds.
The policies are written again here.

1. Four policies with all small numbers of commands and some larger ones, for small equations, every fuel around both ends, and every
   start up to two past the last row. The pages are right, or one of them is wrong (always, or until few commands are left), or
   nobody gives more than some number of rows. The client prints the rows, the grants, the refusals, why it ends, how many
   commands are left, and where the reader is. CA32O's client, given the realised grants as a list, prints the same rows and state.
2. No proof is compiled in, and GHC counts the pages that are asked for and the rows that are checked.
3. Time, allocation and live data, beside CA32O's reader for the list of the same grants. No threshold.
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


e: Final = loaded("ca32o")              # lists of grants
s: Final = e.s                          # sequences
o, l, b, m = s.o, s.l, s.b, s.m         # one page and two, GHC's counts by name, builds, samples
Asked, Sequence = o.Asked, s.Sequence


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Reader:
    start: "o.Asked"                    # type: ignore[name-defined]
    policy: str
    n: int
    commands: int
    change: str = "g"                   # c: no page has more than k rows
    at: int = 0                         # the page that starts there is changed,
    k: int = 1
    until: int = 0                      # as long as so many commands are left behind it

    def text(self, task: str) -> str:
        q = self.start
        return " ".join(map(str, (task + self.change + self.policy, q.t, q.b, q.c, q.fuel, q.start, self.at, self.k, self.until, self.commands, self.n)))

    def grant(self, reason: str, last: int) -> int:
        """After a page that passed (no reason) or was refused, and its grant"""
        match self.policy:
            case "d": return 0 if reason else 2 * last or 1
            case "h": return (last or self.n) if not reason else last // 2 if reason == "short" else 0
            case "i": return self.n + 1
            case "o": return 1 if not reason else last + 1 if last + 1 <= self.n else 0
            case _: fail(f"no policy {self.policy}")

    def page(self, q: "o.Asked", left: int) -> "o.Page":        # type: ignore[name-defined]
        if self.change == "c":
            return replace(o.right(replace(q, most=min(q.most, self.k))), about=q)
        return o.changed(self.change, q, self.k) if q.start == self.at and left >= self.until else o.right(q)


@dataclass(frozen=True)
class Read:
    steps: tuple[tuple[int, str, tuple[tuple[int, int], ...]], ...]     # grant, reason of a refusal, rows
    why: str                                                            # all, zero or commands
    number: int                                                         # the commands left, or the grant that was wanted
    standing: str
    end: str

    def realised(self) -> tuple[int, ...]:
        return tuple(n for n, reason, _ in self.steps if not reason)

    def rows(self) -> list[tuple[int, int]]:
        return [v for _, _, rows in self.steps for v in rows]

    def refusals(self) -> int:
        return len(self.steps) - len(self.realised())

    def last(self) -> str:
        return f"{self.why} {self.number} {self.standing}; {self.end}\n"

    def all(self) -> str:
        return "".join(f"{n} {reason}; " if reason else f"{n}:{''.join(f' {x},{y}' for x, y in rows)}; " for n, reason, rows in self.steps) + self.last()

    def counted(self) -> str:
        return f"{len(self.realised())} {len(self.rows())} {self.refusals()} {sum(self.realised())} {self.last()}"


def read(r: Reader) -> Read:
    steps, now, commands, reason, last = [], o.right(r.start), r.commands, "", 0
    while True:
        grant = r.grant(reason, last)
        if not now.more:
            why, number = "all", commands
        elif not grant:
            why, number = "zero", commands
        elif not commands:
            why, number = "commands", grant
        else:
            commands, last = commands - 1, grant
            question = replace(r.start, start=now.next, most=grant)
            page = r.page(question, commands)
            reason = o.verdict(question, page)
            if reason == "ok":
                reason, now = "", page
            steps.append((grant, reason, () if reason else page.rows))
            continue
        # Where it is comes from the answers, and not from the pages.
        whole = o.right(replace(r.start, most=sum(n for n, wrong, _ in steps if not wrong)))
        standing = ("rows left" + ", and the search is over" * whole.ended) if whole.more else "none ever" if whole.ended else "none yet"
        return Read(tuple(steps), why, number, standing, s.end_of(whole))


def run(program: Path, work: list[tuple[str, str]]) -> None:
    """Some answers have two lines, so whole outputs are compared."""
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda part: s.v.ran(program, [asked for asked, _ in part]), parts), strict=True):
            if got != "".join(want for _, want in part):
                for asked, want in part:
                    if (one := s.v.ran(program, [asked])) != want:
                        fail(f"'{asked}' prints {one!r}; expected {want!r}")
                fail("some output is different only when many are asked for")


# 1 ------------------------------------------------------------------------------------------------------------------------------

def compared(program: Path) -> None:
    rng, work = random.Random(71), list[tuple[str, str]]()
    seen, reasons, kinds = Counter[str](), Counter[str](), Counter[str]()
    for q in e.questions():
        answers = o.answers(q.t, q.b, q.c, q.fuel)[q.start:]
        for policy in "dhio":
            n, commands = rng.randrange(5), rng.choice((0, 1, 2, 3, 4, 5, 6, 9, 30))
            right = Reader(q, policy, n, commands)
            for r in (right, replace(right, commands=len(answers)),
                      replace(right, change=rng.choice(o.CHANGED), at=q.start + rng.randrange(3), k=rng.randrange(1, 3)),
                      replace(right, change=rng.choice(o.CHANGED), at=q.start + rng.randrange(3), until=max(commands - rng.randrange(1, 4), 0)),
                      replace(right, change="c", k=rng.randrange(3))):
                now, rows = read(r), read(r).rows()
                work += [(r.text("a"), now.all()), (r.text("n"), now.counted())]
                realised, spent = now.realised(), len(now.steps)
                if rows != list(answers[:len(rows)]) or 0 in realised or len(realised) > len(answers) or spent > r.commands or len(rows) != min(sum(realised), len(answers)) or now.why != "commands" and now.number != r.commands - spent:
                    fail(f"{r}: {now}")
                # CA32O's reader for the list of the realised grants
                listed = e.taken(Sequence(q, realised))
                if [v for page in listed.rows for v in page] != rows or listed.end != now.end or listed.why != ("all" if now.why == "all" else "allowed"):
                    fail(f"{r}: {now}, and with the list {listed}")
                work.append((Sequence(q, realised).text("a"), listed.all() + "\n"))
                kinds[policy] += 1
                reasons.update(reason for _, reason, _ in now.steps if reason)
                if r is not right and r.change == "g" and (policy in "dio" or n) and now.why != "all":
                    fail(f"{r}: as many commands as rows, and {now}")
                if policy == "i" and now.refusals() == r.commands > 1 and (now.why != "commands" or rows):
                    fail(f"{r}: {now}")
                changes = [after[0] for before, after in zip(now.steps, now.steps[1:]) if before[1]]
                seen["all rows, and the search was cut"] += now.standing == "none yet" and bool(rows)
                seen["all rows, and the search is over"] += now.standing == "none ever" and bool(rows)
                seen["the search is over, and rows are left"] += now.standing.endswith("over")
                seen["a grant of 0, with commands left"] += now.why == "zero" and now.number > 0
                seen["no command left"] += now.why == "commands"
                seen["every command refused, two or more"] += now.refusals() == r.commands > 1
                seen["another grant after a short page"] += any(b[1] == "short" and a[0] != b[0] and not a[1] for b, a in zip(now.steps, now.steps[1:]))
                seen["a wrong flag after some rows"] += any(step[1] == "more" for step in now.steps) and bool(now.steps[0][2])
                seen["refused, and then all rows"] += bool(changes) and now.why == "all"
                seen["a short last page"] += sum(realised) > len(rows) > 0
    run(program, work)
    if min(seen.values()) < 50 or len(seen) != 10 or len(reasons) != 7:
        fail(f"some case is hardly reached: {seen}, {reasons}")
    print(f"readers: {len(work)} requests for {sum(kinds.values())} readers and {len(e.questions())} questions print what is expected, a third of them from CA32O's client with the realised grants")
    print(f"  among them {dict(sorted(seen.items()))}")
    print(f"  refused pages, by the reason: {dict(sorted(reasons.items()))}. The rows given out were right in all")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("policy, commands, pages | passed | refused | rows | pages asked for, and rows checked, as GHC counted")
    left = len(o.answers(s.SMALL.t, s.SMALL.b, s.SMALL.c, s.SMALL.fuel)) - s.SMALL.start
    at = s.SMALL.start
    for name, r, checked in (
            ("doubling, 0, right", Reader(s.SMALL, "d", 0, 0), 1),
            ("doubling, 300, right", Reader(s.SMALL, "d", 0, 300), left + 8 + 1),
            ("always 10, 300, right", Reader(s.SMALL, "i", 9, 300), left + 20 + 1),
            ("always 1, 100, right", Reader(s.SMALL, "i", 0, 100), 100 + 100 + 1),
            ("always 10, 50, a wrong flag at the first page", Reader(s.SMALL, "i", 9, 50, "e", at), 50 * 11 + 1),
            ("always 10, 50, the same until 40 are left", Reader(s.SMALL, "i", 9, 50, "e", at, 1, 40), 10 * 11 + left + 20 + 1),
            ("doubling, 50, a wrong flag at the first page", Reader(s.SMALL, "d", 0, 50, "e", at), 2 + 1)):
        now = read(r)
        text, count = l.entered(program, r.text("n"))
        # The page of length 0 at the start is checked, too. Each check looks for a row behind the last one.
        pages, rows = count("answer", r"CA31O\.Program"), count("check", r"CA28K\.Check")
        if text != now.counted() or (pages, rows) != (len(now.steps), checked):
            fail(f"{r.text('n')}: {pages} pages and {rows} rows, expected {len(now.steps)} and {checked}, and it prints {text!r}")
        print(f"{name} | {len(now.realised())} | {now.refusals()} | {len(now.rows())} | {pages}, {rows}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
ROWS: Final = s.ROWS
HERE_READS: Final[dict[str, Reader]] = {
    "20,000 of 1": Reader(s.LINE, "i", 0, ROWS),
    "2,000 of 10": Reader(s.LINE, "i", 9, ROWS // 10),
    "1, 2, 4 and so on, 14 pages": Reader(s.LINE, "d", 0, 14),
    "8,000, halved until pages of at most 100 pass": Reader(s.LINE, "h", 8000, 330, "c", 0, 100),
    "2,000 of 10, all refused": Reader(s.LINE, "i", 9, ROWS // 10, "e", s.LINE.start)}


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked, wants, sizes = dict[tuple[str, str], str](), dict[tuple[str, str], str](), dict[tuple[str, str], str]()
    for name, r in HERE_READS.items():
        # The rows of this long equation are known without trying all pairs: only their number is printed.
        steps, reason, last, commands, rows = [], "", 0, r.commands, 0
        while commands and (grant := r.grant(reason, last)):
            commands, last = commands - 1, grant
            reason = "short" if r.change == "c" and grant > r.k else "more" if r.change == "e" else ""
            steps.append((grant, reason))
            rows += 0 if reason else grant
        realised = tuple(n for n, reason in steps if not reason)
        end = f"{s.LINE.start}+{rows} {s.LINE.start + rows} more cut\n"
        asked[name, "here"], wants[name, "here"] = r.text("n"), f"{len(realised)} {rows} {len(steps) - len(realised)} {rows} commands {r.grant(reason, last)} rows left; {end}"
        sizes[name, "here"], sizes[name, "CA32O, the same grants"] = (f"{len(realised)} | {refused} | {rows}" for refused in (len(steps) - len(realised), 0))
        if realised:
            asked[name, "CA32O, the same grants"], wants[name, "CA32O, the same grants"] = Sequence(s.LINE, realised).text("n"), f"{len(realised)} {rows} allowed [] {end}"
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

PROOFS: Final = ("CA33O/Right", "CA33O/Controls", *e.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca33o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca33o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        compared(program)
        counts(b.build(root, "ca33o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
