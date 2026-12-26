#!/usr/bin/env python3
"""Step CA21A: the counted request with either store, compiled (doc/trace/CA21A.md). Run by hand; the study's check covers the Agda
files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21a/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21a/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. Each client prints the answers and the numbers of transitions that a model written here expects, with either store. The model
   knows of no store. It has trees whose choices are all different, and trees that meet their first choice again on each path.
2. On generated trees the answers are those of CA11J's `more-in`, and both stores print the same numbers.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, how often the search takes a transition, and how often a function of the compressed
   store is entered to read or to change it. A counted request has the same numbers as an uncounted one, whichever parts of the
   reply are printed, and in either order. Three wrong clients print the same text, and the counts tell each of them.
5. Time, allocation and live data beside the uncounted request, with both stores. No threshold.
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
STORES: Final = {"l": "list", "c": "compressed"}
Requests = list[tuple[int, int]]        # wanted, quota


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21a: {message}")


def text(store: str, client: str, tree: str, n: int, first: int, requests: Requests) -> str:
    return " ".join([store + client + tree, str(n), str(first), *(f"{k} {q}" for k, q in requests)])


def sampled(program: Path, request: str, options: tuple[str, ...] = ()) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request, options)
    if sample is None:
        fail(f"'{request[:80]}' failed or was stopped by a limit")
    return sample


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Answer:
    value: int


@dataclass(frozen=True)
class Failing:
    """A complete tree whose leaves all fail."""
    height: int


@dataclass(frozen=True)
class Hidden:
    """One answer, and beside each choice on the way to it a tree of height 40 that only fails."""
    price: int


@dataclass(frozen=True)
class Flood:
    """A complete tree whose leaves are all the answer 1."""
    height: int


@dataclass(frozen=True)
class Broom:
    """A stem whose right sides fail, a complete tree above it, and at the end of each path its first choice again."""
    stem: int
    depth: int
    value: int
    first: int | None        # the side taken at the first choice


@dataclass(frozen=True)
class Again:
    """A choice that was decided on the way here: one side is left, and no price is paid."""
    side: Answer


Tree = Answer | Failing | Hidden | Flood | Broom | Again


def look(tree: Tree) -> "int | None | Again | tuple[Tree, Tree]":
    """An answer, a failure, a choice met again, or the two sides of a new one."""
    match tree:
        case Answer(value):
            return value
        case Again():
            return tree
        case Failing(height):
            return (Failing(height - 1),) * 2 if height else None
        case Hidden(price):
            return (Failing(40), Hidden(price - 1)) if price else 0
        case Flood(height):
            return (Flood(height - 1),) * 2 if height else 1
        case Broom(_, 0, value, first):
            assert first is not None
            return Again(Answer(2 * value + first))
        case Broom(0, depth, value, first):
            left, right = (Broom(0, depth - 1, 2 * value + side, side if first is None else first) for side in (0, 1))
            return left, right
        case Broom(stem, depth, value, first):
            return Broom(stem - 1, depth - 1, value, 0 if first is None else first), Failing(0)


TREES: Final = {"h": Hidden, "c": Flood, "k": lambda n: Broom(0, n, 0, None) if n else Answer(0), "b": lambda n: Broom(n, n + 10, 0, None)}


def events(root: Tree, first: int) -> Iterator[int | None]:
    """One event for each transition: the answer that it gives, or None."""
    pending: list[tuple[Tree, int]] = [(root, first)]
    waiting: list[tuple[Tree, Tree]] = []
    while True:
        while pending:
            tree, fuel = pending.pop()
            match look(tree):
                case None:
                    yield None
                case int(value):
                    yield value
                case Again(side):
                    pending.append((side, fuel))
                    yield None
                case (left, right):
                    if fuel:
                        pending += [(right, fuel - 1), (left, fuel - 1)]
                    else:
                        waiting.append((left, right))
                    yield None
        if not waiting:
            return
        pending = [(side, 0) for left, right in reversed(waiting) for side in (right, left)]
        waiting = []
        yield None                # a round opens


@dataclass(frozen=True)
class Served:
    replies: list[tuple[list[int], int]]
    status: str


def model(root: Tree, first: int, requests: Requests) -> Served:
    coming, replies, over = events(root, first), [], object()
    held = next(coming, over)
    for wanted, quota in requests:
        given: list[int] = []
        made = 0
        while len(given) < wanted and made < quota and held is not over:
            made += 1
            if held is not None:
                given.append(held)      # type: ignore[arg-type]
            held = next(coming, over)
        replies.append((given, made))
    return Served(replies, "exhausted" if held is over else "cut")


def printed(client: str, served: Served) -> str:
    def part(given: list[int], made: int) -> str:
        values = "".join(f"{v} " for v in given)
        match client:
            case "v" | "p":
                return f"{values}; "
            case "t":
                return f"#{made} ; "
            case "r":
                return f"#{made} {values}; "
            case _:
                return f"{values}#{made} ; "
    replies = served.replies if client != "h" else [([v for given, _ in served.replies for v in given], sum(made for _, made in served.replies))]
    return "".join(part(*reply) for reply in replies) + served.status + "\n"


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

CLIENTS: Final = "crvtphsnu"

# Written by hand. A complete tree of height 1 whose first choice is met again: with 0 as the first limit the root waits (1), a round
# opens (2), and each side meets the choice again (3, 5) and answers (4, 6): 0, and twice 1 and one more.
BY_HAND: Final = {"ck 1 0 1 100 1 100 1 100": "0 #4 ; 3 #2 ; #0 ; exhausted", "ck 1 1 2 100": "0 3 #5 ; exhausted", "ck 1 0 1 2 0 9 5 0 1 1": "#2 ; #0 ; #0 ; #1 ; cut",
                  "hk 1 0 1 100 1 100": "0 3 #6 ; exhausted", "ck 0 0 1 9": "0 #1 ; exhausted", "cc 1 0": "cut", "cc 1 0 5": "not a request", "xc 1 0 1 1": "not a request"}


def compared(program: Path, wanted: list[tuple[str, str]]) -> int:
    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0][:200]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, wanted))
    return len(wanted)


def answers(program: Path) -> None:
    work = [(store + request, want + "\n") for request, want in BY_HAND.items() for store in STORES]
    histories: list[Requests] = [[(0, 9), (1, 0)], [(1, PLENTY)], [(1, 5), (1, 5), (1, 5)], [(1, 1)] * 12, [(2, 7), (1, 1), (0, 3), (1, 2), (3, 11)], [(100, PLENTY), (1, 9)]]
    for tree in TREES:
        for n in range(5) if tree != "b" else (1, 3):
            for first in range(3):
                for requests in histories:
                    if tree == "h" and requests[0][0] == 100:
                        continue      # the trees that fail have 2^40 leaves
                    served = model(TREES[tree](n), first, requests)
                    work += [(text(store, client, tree, n, first, requests), printed(client, served)) for store in STORES for client in CLIENTS]
    print(f"answers and transitions: {compared(program, work)} runs printed what the model expects")

    runs = 0
    for tree in "uti":
        for n in range(4 if tree != "i" else 3):
            for first in range(3):
                for quota in (1, 2, 7, PLENTY):
                    requests = [(2, quota)] * 40
                    here, there, plain = (sampled(program, text(store, client, tree, n, first, requests)).output for store, client in (("c", "c"), ("l", "c"), ("c", "p")))
                    if here != there or re.sub(r"#\d+ ", "", here) != plain:
                        fail(f"{tree} {n} {first}, 2 within {quota}: {here[:200]!r}, with the list {there[:200]!r}, uncounted {plain[:200]!r}")
                    runs += 3
    print(f"generated trees: in {runs} runs both stores printed one text, with the answers of `more-in`")


# 4 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Entries:
    advance: int        # transitions of the search
    at: int             # one for each node, or end, that a lookup in a compressed store comes to
    put: int            # the same for an update


def profiled(program: Path, request: str) -> tuple[str, Entries]:
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()

    def entered(name: str, module: str) -> int:
        found = [re.match(rf"\s*du?_{name}_\d+\s+MAlonzo\.Code\.{module}\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
        return sum(int(m[2]) for m in found if m)
    return done.stdout, Entries(entered("advance", r"CA1(?:4G|7D)\.Machine"), entered("at", r"CA11C\.Compressed"), entered("put", r"CA11C\.Compressed"))


WRONG: Final = {"s": "a second walk for the number", "u": "not opaque", "n": "named in a let"}


def work(program: Path) -> None:
    """Exact, with no bound. The numbers of nodes and rounds are written by hand, and don't come from the model."""
    p = 10
    # The trees that fail leave 2^(p+1) - 1 nodes up to the answer. The other tree has 2^p - 1 choices, and at each of its 2^p ends
    # a choice that is met again and an answer.
    loads = (("h", "one answer after failures", [(1, PLENTY)], 2 ** (p + 1) - 1), ("h", "the same, three requests within 700", [(1, 700)] * 3, 2 ** (p + 1) - 1),
             ("k", "first choices met again", [(PLENTY, PLENTY)], 3 * 2 ** p - 1))
    print("tree | store | client | transitions that GHC counted | of them in the tree | steps of lookups | of updates")
    for tree, what, requests, nodes in loads:
        served = model(TREES[tree](p), 0, requests)
        if sum(made for _, made in served.replies) != nodes + p:
            fail(f"the model has {served} for {what}; {nodes} nodes and {p} rounds are expected")
        for store in STORES:
            plain = None
            for client in "p" + CLIENTS.replace("p", ""):
                output, count = profiled(program, text(store, client, tree, p, 0, requests))
                if output != printed(client, served):
                    fail(f"{store}{client}, {what}: prints {output[:300]!r}")
                plain = plain or count
                print(f"{what} | {STORES[store]} | {client}{' (wrong: ' + WRONG[client] + ')' if client in WRONG else ''} | {count.advance} | {nodes} | {count.at} | {count.put}")
                if (count != plain) != (client in WRONG) or plain.advance != nodes or (store == "c") != (plain.at > 0 and plain.put > 0):
                    fail(f"{store}{client}, {what}: {count}; without a number {plain}, and the tree has {nodes} nodes")


# 5 ------------------------------------------------------------------------------------------------------------------------------

TIMED: Final = {"p": "no number", "c": "counted", "s": "wrong: second walk"}
LOADS: Final = {"the only answer after 2^19 nodes": ("h", 18, [(1, PLENTY)]), "the same, 525 requests within 1,000": ("h", 18, [(1, 1000)] * 525),
                "1,024 paths of 210 choices": ("b", 200, [(PLENTY, PLENTY)])}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | store | client | transitions | median ms (least to most) | bytes allocated per transition | most live MB"]
    variants = [(store, client) for store in STORES for client in TIMED]
    for load, (tree, n, requests) in LOADS.items():
        served = model(TREES[tree](n), 0, requests)
        made = sum(m for _, m in served.replies)
        times: dict[tuple[str, str], list[float]] = {variant: [] for variant in variants}
        spent: dict[tuple[str, str], float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            shift = round_ % len(variants)
            for store, client in variants[shift:] + variants[:shift]:
                sample = sampled(program, text(store, client, tree, n, 0, requests))
                if sample.output != printed(client, served):
                    fail(f"{load}, {store}{client}: prints {sample.output[:200]!r}")
                spent[store, client] = 1e6 * sample.allocated / made
                rows.append((load, STORES[store], client, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[store, client].append(1000 * sample.elapsed)
        for store, client in variants:
            live = sampled(program, text(store, client, tree, n, 0, requests), FREQUENT).live
            t = times[store, client]
            lines.append(f"{load} | {STORES[store]} | {TIMED[client]} | {made} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {spent[store, client]:.0f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA21A/Exact", "CA21A/Controls", "CA20I/Exact", "CA20K", "CA19J", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA17D/Same", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca21a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca21a"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in PROOFS if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        answers(program)
        work(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
