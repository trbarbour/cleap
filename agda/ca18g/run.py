#!/usr/bin/env python3
"""Step CA18G: the search that changes from keeping to restarting, on trees that spread out and stay wide
(doc/reports/REPORT-CA18G.md). Run by hand; the study's check covers agda/clients/CA18G and agda/test/refused/CA18G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca18g/run.py check'                 answers, statuses, transitions, what waits
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18g/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18g/run.py memory'                what waits, live bytes, held roots; not timed
    python3 agda/ca18g/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is built and run, and how its memory is read, is step CA17C's.
"""
import csv
import shutil
import statistics
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
c: Final = landed("ca17c")
f: Final = c.f
NEVER: Final = c.NEVER


def fail(message: str) -> NoReturn:
    sys.exit(f"ca18g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account, by formulas. It builds no tree and makes no search.

@dataclass(frozen=True)
class Shape:
    s: int
    w: int
    t: int

    @property
    def end(self) -> int:
        """The price of every answer, and the last limit."""
        return self.s + self.w + self.t

    def waiting(self, limit: int) -> int:
        """The open choices at this depth, so what waits after that limit."""
        return 0 if limit >= self.end else 2 ** min(max(limit - self.s, 0), self.w)

    def nodes(self, depth: int) -> int:
        """With the leaves that fail beside the stem and the tails."""
        inner = 2 ** min(max(depth - self.s, 0), self.w)
        failing = 0 if depth == 0 or self.s < depth <= self.s + self.w else inner
        return inner + failing

    def upto(self, limit: int) -> int:
        """The transitions of one search with this limit."""
        return sum(self.nodes(d) for d in range(limit + 1))


@dataclass(frozen=True)
class Request:
    engine: str
    member: str
    shape: Shape
    threshold: int
    k: int
    q: int = 100

    def text(self, demand: str) -> str:
        return f"{self.engine}{self.member}{demand} {self.shape.s} {self.shape.w} {self.shape.t} {self.threshold} {self.k} {self.q}"

    def answers(self) -> list[int]:
        width = 2 ** self.shape.w
        every = list(range(width)) if self.member == "a" else [width - 1]
        return every[:self.k] if self.k else every

    def enough(self) -> bool:
        return 0 < self.k <= len(self.answers())

    def rendered(self) -> str:
        """With q = 1 the client stops exactly at the k-th answer."""
        return "; " * self.shape.end + "".join(f"{v} " for v in self.answers()) + ("enough" if self.enough() else "exhausted") + "\n"

    def totals(self) -> str:
        return f"{'enough' if self.enough() else 'exhausted'} {len(self.answers())} {sum(self.answers())}\n"

    def changes_after(self) -> int | None:
        """The limit of the last kept round, if the search changes over."""
        if self.engine in "klc":
            return None
        return next((m for m in range(self.shape.end) if self.engine == "b" or self.shape.waiting(m) > self.threshold), None)

    def transitions(self) -> int:
        """Of the whole run."""
        change = self.changes_after()
        if change is None:
            return self.shape.upto(self.shape.end)
        return self.shape.upto(change) + sum(self.shape.upto(m) for m in range(change + 1, self.shape.end + 1))

    def again(self) -> int:
        """The transitions of nodes that an earlier round had visited."""
        return self.transitions() - self.shape.upto(self.shape.end)


# ---------------------------------------------------------------------------------------------------------------------
# Checking

# Written by hand, from step CA17C's report: four chains of six choices.
BY_HAND: Final = {("w", 3): 217, ("w", 4): 55, ("k", 0): 55}


def thresholds(width: int) -> list[int]:
    return sorted({0, width - 1, width, width + 1})


def small() -> list[Request]:
    shapes = [Shape(s, w, t) for s in (0, 1, 3) for w in (0, 1, 2, 3) for t in (0, 1, 2, 6)]
    return [Request(e, m, x, h, k, 1) for x in shapes for m in "al" for k in (0, 1, 3)
            for e, h in [("k", 0), ("b", 0)] + [(e, h) for e in "wsx" for h in [*thresholds(2 ** x.w), NEVER]]]


def check(program: Path) -> None:
    for (engine, threshold), want in BY_HAND.items():
        if Request(engine, "a", Shape(0, 2, 6), threshold, 0).transitions() != want:
            fail(f"the formula doesn't give {want}")
    work: list[tuple[str, str]] = [("wxr 0 2 6 3 0 1", "not a request\n"), ("war 0 2 6 3 0 0", "not a request\n"), ("lav 0 2 6 0 0 1", "not a request\n")]
    changes = 0
    for r in small():
        work += [(r.text("r"), r.rendered()), (r.text("v"), r.totals())]
        if not r.k:
            changes += r.changes_after() is not None
            work.append((r.text("s"), f"{r.shape.end + 1} {r.transitions()} "))
    for x in {r.shape for r in small()}:
        for m in "al":
            whole = Request("l", m, x, 0, 0)
            for e in "lc":
                work += [(Request(e, m, x, 0, 1, q).text("v"), whole.totals()) for q in (1, 100)]
                work.append((Request(e, m, x, 0, 1).text("1"), f"{whole.answers()[0]}\n"))

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        # `s` also prints the most that is held. `memory` looks at that.
        good = sample is not None and (sample.output == item[1] or item[1].endswith(" ") and sample.output.startswith(item[1]))
        return None if good else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"

    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(differs, work) if bad]
    print(f"compared: {len(work)} requests, {changes} of the counted runs change over; {len(found)} differ", flush=True)
    if found:
        fail("\n".join(found[:5]))
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA18G").glob("*.hs"))
    if own != ["Program", "Workloads"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: of this step {', '.join(own)}, and no proof", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

BASE: Final = Shape(4, 6, 32)
SHAPES: Final = [Shape(4, 0, 32), Shape(4, 3, 32), BASE, Shape(4, 9, 32), Shape(4, 6, 8), Shape(4, 6, 96)]


def policies(x: Shape, member: str, k: int) -> list[Request]:
    return [Request("k", member, x, 0, k), *(Request("w", member, x, h, k) for h in [*thresholds(2 ** x.w), NEVER]), Request("b", member, x, 0, k)]


PLAN: Final = [*(r for x in SHAPES for k in (1, 0) for r in policies(x, "a", k)), *(r for k in (1, 0) for r in policies(BASE, "l", k)),
               *(Request(e, "a", BASE, 63, 0) for e in "sx")]
STORES: Final = [(Request(e, "a", x, 0, 1, 10 ** 9), demand) for x in SHAPES for demand in "1v" for e in "lc"]
JOBS: Final = [*((r, "v") for r in PLAN), *STORES]


def expected(r: Request, demand: str) -> str:
    if r.engine in "lc":
        return "0\n" if demand == "1" else replace(r, k=0).totals()
    # With slices of 100, a client may get more answers at once than it asked for.
    return "enough " if r.k else r.totals()


def same(r: Request, demand: str, output: str) -> bool:
    want = expected(r, demand)
    if not want.endswith(" "):
        return output == want
    # Answers come in the order of the tree, so the first ones have the smallest numbers.
    count, total = (int(n) for n in output.removeprefix(want).split()) if output.startswith(want) else (0, 0)
    every = replace(r, k=0).answers()
    return count >= r.k and total == sum(every[:count])


def measure(program: Path, samples: int, raw: Path) -> None:
    stopped: set[str] = set()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r, demand in JOBS if turn % 2 else reversed(JOBS):
                sample = f.run(program, r.text(demand))
                if sample is None:
                    stopped.add(r.text(demand))
                elif not same(r, demand, sample.output):
                    fail(f"'{r.text(demand)}' prints {sample.output[:200]!r}")
                elif turn:
                    table.writerow([turn, r.text(demand), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}"])
    print(f"measured on {c.machine()}: {len(JOBS)} requests, one warm-up and {samples} rounds, every output compared; "
          f"stopped at {f.TIME_LIMIT} s: {', '.join(sorted(stopped)) or 'none'}")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)

    def figures(request: str) -> tuple[str, float]:
        rows = groups[request]
        return c.g.b.spread([1000 * float(row["elapsed s"]) for row in rows]), statistics.median(float(row["allocated MB"]) for row in rows)
    print("request | elapsed ms, median (range) | allocated MB | transitions, whole run | of nodes visited before")
    for r in PLAN:
        if r.text("v") in groups:
            time, allocated = figures(r.text("v"))
            print(f"{r.text('v')} | {time} | {allocated:.1f} | " + ("|" if r.k else f"{r.transitions()} | {r.again()}"))
    print("CA17D's searches that keep | elapsed ms, median (range) | allocated MB")
    for r, demand in STORES:
        if r.text(demand) in groups:
            time, allocated = figures(r.text(demand))
            print(f"{r.text(demand)} | {time} | {allocated:.1f}")


# ---------------------------------------------------------------------------------------------------------------------
# What waits, and live bytes. A search whose seed is small has as little live at the beginning of its last round as at that
# of its first one from the root. If the root is held, everything that was explored is live there too: at least one heap
# object more, so two words, for each tail and each limit between them.

TWO_WORDS: Final = 16


def roots(marked: Path, r: Request) -> tuple[object, list[int]]:
    """CA17C's look inside, and the live bytes at the beginning of each round from the root."""
    seen = c.inside(marked, r, "v", r.totals())
    done = c.subprocess.run([str(marked), "+RTS", "-T", "-RTS"], input=r.text("v") + "\n", capture_output=True, text=True, timeout=120)
    return seen, [int(line.split()[1]) for line in done.stderr.splitlines() if line.startswith("mark") and " next " in line and line.endswith("root")]


def memory(marked: Path) -> None:
    print("live bytes in MB. `any` is the most that any collection found, a lower bound; the others are exact at the boundary")
    print("request | changes after limit | most that waits | kept rounds: at their end, any | from the root: first and last beginning, any | the root is held")

    def mb(n: int) -> str:
        return f"{n / 1e6:.2f}"
    for x in SHAPES:
        width = 2 ** x.w
        for e, h in dict.fromkeys([("w", NEVER), ("w", width), ("w", width - 1), ("w", 0), ("s", width - 1), ("x", width - 1)]):
            r = Request(e, "a", x, h, 0)
            seen, begins = roots(marked, r)
            change = r.changes_after()
            kept = [x.waiting(m) for m in range(x.end if change is None else change + 1)]
            if seen.changed_at != change or list(seen.waiting) != kept:
                fail(f"{r.text('v')}: {seen}")
            held = len(begins) > 1 and begins[-1] - begins[0] >= TWO_WORDS * width * (len(begins) - 1)
            if held != (e in "sx"):
                fail(f"{r.text('v')}: the control isn't told apart: {begins}")
            print(f"{r.text('v')} | {'never' if change is None else change} | {max(seen.waiting)} | {mb(seen.kept_marks)}, {mb(seen.kept_most)} | " +
                  (f"{mb(begins[0])}, {mb(begins[-1])}, {mb(seen.root_most)} | {'yes' if held else 'no'}" if begins else "|"), flush=True)
    print("CA17D's searches that keep | live MB, the most that any collection found")
    for r, demand in STORES:
        if demand == "v":
            seen = c.inside(marked, r, "v", expected(r, "v"))
            print(f"{r.text('v')} | {mb(seen.kept_most)}", flush=True)


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" as mode]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as mode, number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca18g"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        shutil.copytree(root / "ca18g", root / "ca17c")  # where CA17C's `build` looks for a driver
        if mode == "memory":
            memory(c.build(root, "Marked"))
            return
        program = c.build(root, "Main")
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
