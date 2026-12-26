#!/usr/bin/env python3
"""Step CA21B: a client that puts its search away and saves one number, compiled (doc/trace/CA21B.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21b/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21b/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. Whatever a client puts away and whenever, it prints the pages and numbers that a model written here expects. The client that saves
   the sum of its quotas doesn't.
2. A chain of processes, each given nothing but the number that the one before it printed, prints the same pages. The last number of a
   search is taken, and one past it is refused.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, the transitions of the search, and the answers that are laid out in order. A client
   that puts its search away makes again just the transitions that it saved, and lays out no old answer. One that asks again for all
   answers and leaves out the old ones lays them all out.
5. Time, allocation, the most live data, and what is live between two pages. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

PLENTY: Final = 10 ** 15
Requests = list[tuple[int, int]]        # wanted, quota


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21b: {message}")


def text(client: str, tree: str, n: int, first: int, period: int, requests: Requests) -> str:
    return " ".join([client + tree, str(n), str(first), str(period), *(f"{k} {q}" for k, q in requests)])


def sampled(program: Path, request: str, options: tuple[str, ...] = ()) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request, options)
    if sample is None:
        fail(f"'{request[:80]}' failed or was stopped by a limit")
    return sample


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Tree:
    """`hidden`: one answer, and beside each choice on the way to it a tree of height 40 that only fails. `failing`: such a tree.
    `flood`: a complete tree of answers 1. `again`: a complete tree, and at the end of each path its first choice again."""
    kind: str
    height: int
    value: int = 0
    first: int | None = None        # the side taken at the first choice

    def sides(self) -> "tuple[Tree, Tree]":
        match self.kind:
            case "hidden":
                return Tree("failing", 40), Tree("hidden", self.height - 1)
            case "again":
                left, right = (Tree("again", self.height - 1, 2 * self.value + side, side if self.first is None else self.first) for side in (0, 1))
                return left, right
            case _:
                return (Tree(self.kind, self.height - 1),) * 2

    def leaf(self) -> list[int | None]:
        """What each transition at a leaf gives."""
        match self.kind:
            case "hidden":
                return [0]
            case "flood":
                return [1]
            case "again":
                return [0] if self.first is None else [None, 2 * self.value + self.first]
            case _:
                return [None]


TREES: Final = {"h": "hidden", "c": "flood", "k": "again"}


@dataclass(frozen=True)
class Event:
    """A transition: a step in the tree, perhaps with an answer, or the opening of a round."""
    answer: int | None
    opening: bool = False


def events(root: Tree, first: int) -> Iterator[Event]:
    pending, waiting = [(root, first)], []
    while True:
        while pending:
            tree, fuel = pending.pop()
            if tree.height == 0:
                yield from map(Event, tree.leaf())
                continue
            left, right = tree.sides()
            if fuel:
                pending += [(right, fuel - 1), (left, fuel - 1)]
            else:
                waiting.append((left, right))
            yield Event(None)
        if not waiting:
            return
        pending, waiting = [(side, 0) for left, right in reversed(waiting) for side in (right, left)], []
        yield Event(None, opening=True)


@dataclass(frozen=True)
class Page:
    answers: list[int]
    spent: int            # transitions from the beginning to the end of this page
    advances: int         # those of them that aren't openings


def model(tree: str, n: int, first: int, requests: Requests) -> tuple[list[Page], bool]:
    """The pages, and whether nothing is left."""
    coming, pages, spent, advances = events(Tree(TREES[tree], n), first), [], 0, 0
    held = next(coming, None)
    for wanted, quota in requests:
        given: list[int] = []
        made = 0
        while len(given) < wanted and made < quota and held is not None:
            made += 1
            advances += not held.opening
            if held.answer is not None:
                given.append(held.answer)
            held = next(coming, None)
        spent += made
        pages.append(Page(given, spent, advances))
    return pages, held is None


def one(page: Page) -> str:
    return "".join(f"{v} " for v in page.answers) + f"@{page.spent} ; "


def printed(pages: list[Page]) -> str:
    return "".join(map(one, pages)) + "\n"


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

# Client and period. The first one never puts its search away.
RIGHT: Final = (("p", 0), ("p", 1), ("p", 2), ("p", 5), ("r", 1), ("k", 1))

# Written by hand. The tree k of height 1: the root waits (1), a round opens (2), and each side meets the choice again (3, 5) and
# answers (4, 6).
BY_HAND: Final = {"pk 1 0 1 1 100 1 100 1 100": "0 @4 ; 3 @6 ; @6 ; ", "qk 1 0 1 1 100 1 100 1 100": "0 @100 ; @200 ; @300 ; ", "ok 1 0 4 1 100": "3 @6 ; ", "ok 1 0 6 1 100": "@6 ; ",
                  "ok 1 0 7 1 100": "no such place", "ok 1 0 0 0 9": "@0 ; ", "pk 1 0 1": "", "pk 1 0 1 1": "not a request", "xk 1 0 1 1 1": "not a request"}
HISTORIES: Final[list[Requests]] = [[(1, PLENTY)] * 5, [(1, 5)] * 8, [(1, 1)] * 12, [(2, 7), (1, 1), (0, 3), (1, 2), (3, 0), (3, 11)], [(100, PLENTY), (1, 9), (1, 9)]]


def pages(program: Path) -> None:
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    differ = same = 0
    for tree in TREES:
        for n in range(5):
            for first in range(3):
                for requests in HISTORIES:
                    if tree == "h" and requests[0][1] == PLENTY:
                        requests = [(1, PLENTY)] + [(1, 9)] * 3        # the trees that fail have 2^40 leaves
                    want = printed(model(tree, n, first, requests)[0])
                    # A page of 0 answers ends where the last one ended, but the client k begins anew and stops at its last answer.
                    work += [(text(client, tree, n, first, period, requests), want) for client, period in RIGHT if client != "k" or all(k for k, _ in requests)]
                    if tree == "h" and requests[0][1] == PLENTY:
                        continue        # the client q would go on into them
                    got = re.sub(r"@\d+ ", "", sampled(program, text("q", tree, n, first, 1, requests)).output)
                    if got == re.sub(r"@\d+ ", "", want):
                        same += 1
                    else:
                        differ += 1

    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0][:200]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    for n in range(4):
        for first in range(3):
            outputs = {sampled(program, text(client, "u", n, first, period, [(1, 6)] * 20)).output for client, period in RIGHT}
            if len(outputs) != 1:
                fail(f"u {n} {first}: the clients print {len(outputs)} texts")
    if not differ:
        fail("the client that saves its quotas was never found out")
    print(f"pages: {len(work)} runs printed what the model expects, and {12 * len(RIGHT)} on generated trees agree")
    print(f"the sum of the quotas: other answers in {differ} of {differ + same} histories")


def processes(program: Path) -> None:
    """The number goes from one process to the next, and nothing else does."""
    runs = 0
    for tree, n, requests in (("k", 4, [(3, 20)] * 7), ("c", 4, [(2, PLENTY)] * 9), ("h", 8, [(1, 100)] * 6)):
        expected, over = model(tree, n, 0, requests)
        saved = 0
        for page, request in zip(expected, requests):
            got = sampled(program, text("o", tree, n, 0, saved, [request])).output
            if got != one(page) + "\n":
                fail(f"{tree} {n}, from {saved}: {got[:200]!r}; expected {one(page)[:200]!r}")
            saved = int(got.split("@")[1].split()[0])
            runs += 1
        if over != (tree != "h"):
            fail(f"{tree} {n}: the model isn't where it should be")
        if over and [sampled(program, text("o", tree, n, 0, T, [(1, 9)])).output for T in (saved, saved + 1, 10 * saved)] != [f"@{saved} ; \n", "no such place\n", "no such place\n"]:
            fail(f"{tree} {n}: the last number is {saved}, and it isn't told from later ones")
    print(f"processes: {runs} pages, each by a process that had only the number")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def profiled(program: Path, request: str) -> tuple[str, int, int]:
    """What is printed, the transitions but for openings, and the entries of `onto`: one for each answer laid out, and one for each list."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request[:80]}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()

    def entered(name: str, module: str) -> int:
        found = [re.match(rf"\s*du?_{name}_\d+\s+MAlonzo\.Code\.{module}\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
        return sum(int(m[2]) for m in found if m)
    return done.stdout, entered("advance", r"CA14G\.Machine"), entered("onto", r"CA11F\.Machine")


def saved_after(period: int, count: int) -> list[int]:
    """The pages, from 0, before which the client has to go back."""
    return [i for i in range(1, count) if period and i % period == 0]


NAMES: Final = {("p", 0): "never puts it away", ("p", 1): "after each page", ("p", 8): "after every 8th page", ("r", 1): "after each page, root held", ("k", 1): "asks for all again, leaves out the old"}


def work(program: Path) -> None:
    print("tree | client | transitions that GHC counted | of them made again | answers and lists laid out")
    for tree, n, requests in (("c", 8, [(20, PLENTY)] * 13), ("h", 9, [(1, 100)] * 11)):
        expected, _ = model(tree, n, 0, requests)
        whole = expected[-1].advances
        shown = sum(len(page.answers) for page in expected) + len(expected)
        for (client, period), name in NAMES.items():
            output, advances, onto = profiled(program, text(client, tree, n, 0, period, requests))
            again = sum(expected[i - 1].advances for i in saved_after(period, len(expected)))
            old = sum(len(page.answers) for i in range(1, len(expected)) for page in expected[:i]) if client == "k" else 0
            if output != printed(expected):
                fail(f"{tree} {n}, {name}: prints {output[:300]!r}")
            print(f"{tree} {n} | {name} | {advances} | {again} | {onto}")
            if advances != whole + again or onto != shown + old:
                fail(f"{tree} {n}, {name}: {whole} + {again} transitions and {shown} + {old} laid out are expected")


# 5 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"4,096 equal answers, 100 on a page": ("c", 12, [(100, PLENTY)] * 41), "a gap of 2^15 transitions, 1,000 on a page": ("h", 14, [(1, 1000)] * 33)}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def between(marked: Path, request: str) -> list[int]:
    """Bytes live after each page, when its text was dropped."""
    done = subprocess.run([str(marked), "+RTS", "-T", "-RTS"], input=request + "\n", capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request[:80]}' failed: {done.stderr[-300:]}")
    return [int(line) for line in done.stdout.split()]


def measure(program: Path, marked: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | client | transitions, with those made again | median ms (least to most) | allocated MB | most live MB | most live between two pages, KB"]
    variants = list(NAMES)
    for load, (tree, n, requests) in LOADS.items():
        expected, _ = model(tree, n, 0, requests)
        times: dict[tuple[str, int], list[float]] = {variant: [] for variant in variants}
        allocated: dict[tuple[str, int], float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            shift = round_ % len(variants)
            for variant in variants[shift:] + variants[:shift]:
                sample = sampled(program, text(variant[0], tree, n, 0, variant[1], requests))
                if sample.output != printed(expected):
                    fail(f"{load}, {NAMES[variant]}: prints {sample.output[:200]!r}")
                allocated[variant] = sample.allocated
                rows.append((load, NAMES[variant], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[variant].append(1000 * sample.elapsed)
        for variant in variants:
            request = text(variant[0], tree, n, 0, variant[1], requests)
            made = expected[-1].spent + sum(expected[i - 1].spent for i in saved_after(variant[1], len(expected)))
            live, t = sampled(program, request, FREQUENT).live, times[variant]
            gaps = between(marked, request)
            if len(gaps) != len(requests):
                fail(f"{load}, {NAMES[variant]}: {len(gaps)} pages were marked")
            lines.append(f"{load} | {NAMES[variant]} | {made} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[variant]:.0f} | {live:.2f} | {max(gaps) / 1000:.0f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA21B/Exact", "CA21B/Controls", "CA20I/Exact", "CA20J", "CA19J", "CA18A", "CA11J/RoundsCertified", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, main: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), f"{main}.agda"],
                          cwd=root / "ca21b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / main


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca21b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out", "Main")
        if sys.argv[1] == "measure":
            measure(program, build(root, "marked", "Marked"), Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in PROOFS if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        pages(program)
        processes(program)
        work(build(root, "counted", "Main", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
