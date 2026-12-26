#!/usr/bin/env python3
"""Step CA20I: the counted request, compiled (doc/trace/CA20I.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20i/run.py check'               # parts 1 to 4, three minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20i/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. Each client prints the answers and the numbers of transitions that a model written here expects. It knows trees whose choices
   are all different, and has one event for each transition.
2. On the generated trees, where choices repeat, the answers are those of CA11J's `more`, and the transitions up to the end are the
   same however the requests divide them.
3. No proof is compiled into the client.
4. GHC counts how often the search takes a transition, in a build without its optimiser. A counted request makes as many as an
   uncounted one, whichever parts of the reply are printed, and in either order. The number reported is that count and the rounds
   opened. Three wrong clients print the same text, and the count tells each of them.
5. Time, allocation and live data beside the uncounted request. No threshold.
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
    sys.exit(f"ca20i: {message}")


def text(client: str, tree: str, n: int, first: int, requests: Requests) -> str:
    return " ".join([client + tree, str(n), str(first), *(f"{k} {q}" for k, q in requests)])


def sampled(program: Path, request: str, options: tuple[str, ...] = ()) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request, options)
    if sample is None:
        fail(f"'{request[:80]}' failed or was stopped by a limit")
    return sample


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Tree:
    """A tree whose choices are all different: a failure, an answer or a choice."""
    kind: str
    height: int = 0
    failing: int = 0

    def sides(self) -> "tuple[Tree, Tree]":
        match self.kind:
            case "hidden":        # CA14G.Workloads.hidden: trees that only fail to the left, and one answer
                return Tree("bushy", self.failing), Tree("hidden", self.height - 1, self.failing)
            case _:
                return (Tree(self.kind, self.height - 1),) * 2

    def leaf(self) -> bool:
        return self.height == 0

    def answer(self) -> int | None:
        return {"hidden": 0, "flood": 1, "bushy": None}[self.kind]


TREES: Final = {"h": lambda n: Tree("hidden", n, 40), "c": lambda n: Tree("flood", n)}


def events(root: Tree, first: int) -> Iterator[int | None]:
    """One event for each transition: the answer that it gives, or None."""
    pending, waiting = [(root, first)], []
    while True:
        while pending:
            tree, fuel = pending.pop()
            if tree.leaf():
                yield tree.answer()
                continue
            if fuel:
                pending += [(side, fuel - 1) for side in reversed(tree.sides())]
            else:
                waiting.append(tree)
            yield None
        if not waiting:
            return
        pending, waiting = [(side, 0) for tree in reversed(waiting) for side in reversed(tree.sides())], []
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

ALL: Final = "crvtphasun"

# Written by hand. With 0 as the first limit the root of a complete tree of height 1 waits (1), a round opens (2), and there are two
# answers (3, 4).
BY_HAND: Final = {"cc 1 0 1 100 1 100 1 100": "1 #3 ; 1 #1 ; #0 ; exhausted", "cc 1 0 0 100 3 0": "#0 ; #0 ; cut", "cc 1 0 1 1 1 1 1 1": "#1 ; #1 ; 1 #1 ; cut",
                  "hc 1 0 1 100 1 100 1 100": "1 1 #4 ; exhausted", "cc 1 0": "cut", "hc 1 0": "#0 ; cut", "cc 1 0 5": "not a request", "xc 1 0 1 1": "not a request", "cx 1 0 1 1": "not a request"}


def compared(program: Path, wanted: list[tuple[str, str]]) -> int:
    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0][:200]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, wanted))
    return len(wanted)


def answers(program: Path) -> None:
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    histories: list[Requests] = [[(0, 9), (1, 0)], [(1, PLENTY)], [(1, 5), (1, 5), (1, 5)], [(1, 1)] * 12, [(2, 7), (1, 1), (0, 3), (1, 2), (3, 11)], [(100, PLENTY), (1, 9)]]
    for tree, sizes in (("h", range(5)), ("c", range(5))):
        for n in sizes:
            for first in range(3):
                for requests in histories:
                    if tree == "h" and requests[0][0] == 100:
                        continue      # the trees that fail have 2^40 leaves
                    served = model(TREES[tree](n), first, requests)
                    work += [(text(client, tree, n, first, requests), printed(client, served)) for client in ALL]
    print(f"answers and transitions: {compared(program, work)} runs printed what the model expects, by {len(ALL)} clients")

    runs = 0
    for tree in "uti":
        for n in range(4 if tree != "i" else 3):
            for first in range(3):
                whole = sampled(program, text("h", tree, n, first, [(PLENTY, PLENTY)])).output
                *values, total = whole.split(" ;")[0].split()
                made = int(total[1:])
                for quota in (1, 2, 7):
                    requests = [(2, quota)] * (2 * made + 2)        # a request ends for its quota or its two answers, or nothing is left
                    parts, plain = (sampled(program, text(client, tree, n, first, requests)).output for client in "cp")
                    if re.sub(r"#\d+ ", "", parts) != plain:
                        fail(f"{tree} {n} {first}, 2 within {quota}: the answers aren't those of `more`")
                    each = [int(m) for m in re.findall(r"#(\d+)", parts)]
                    if sum(each) != made or max(each) > quota or plain.replace(";", "").split() != [*values, "exhausted"]:
                        fail(f"{tree} {n} {first}, 2 within {quota}: {sum(each)} transitions, and {made} in one request")
                    runs += 2
    print(f"divided requests on generated trees: {runs} runs gave the answers of `more`, and one total for each tree")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def transitions(program: Path, request: str) -> tuple[str, int]:
    """What a program compiled for profiling prints, and how often it entered `advance`, the transition of CA14G's search."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    entries = [re.match(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA14G\.Machine\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(m[2]) for m in entries if m)


WRONG: Final = {"s": "a second walk for the number", "u": "not opaque", "n": "named in a let"}


def work(program: Path) -> None:
    """Exact, with no bound. The number of nodes and of rounds are written by hand, and don't come from the model."""
    p = 10
    nodes, rounds = 2 ** (p + 1) - 1, p
    histories: list[tuple[str, Requests]] = [("one request", [(1, PLENTY)]), ("three requests within 700", [(1, 700)] * 3)]
    print("history | client | transitions of the search that GHC counted | of a complete tree of that height")
    for what, requests in histories:
        served = model(TREES["h"](p), 0, requests)
        if sum(made for _, made in served.replies) != nodes + rounds:
            fail(f"the model has {served} for {what}; {nodes} nodes and {rounds} rounds are expected")
        for client in ALL:
            output, count = transitions(program, text(client, "h", p, 0, requests))
            if output != printed(client, served):
                fail(f"{client}, {what}: prints {output[:300]!r}")
            print(f"{what} | {client}{' (wrong: ' + WRONG[client] + ')' if client in WRONG else ''} | {count} | {nodes}")
            if (count != nodes) != (client in WRONG):
                fail(f"{client}, {what}: {count} transitions, and the search has {nodes}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

CLIENTS: Final = {"p": "`more`, no number", "v": "counted, number not printed", "c": "counted, both printed", "a": "adds to a counter, both printed", "s": "wrong: second walk"}
LOADS: Final = {"hidden 18, one request": ("h", 18, [(1, PLENTY)]), "hidden 18, requests within 1,000": ("h", 18, [(1, 1000)] * 525), "complete tree of height 17, 1,000 answers": ("c", 17, [(1000, PLENTY)])}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | client | transitions | median ms (least to most) | bytes allocated per transition | most live MB"]
    for load, (tree, n, requests) in LOADS.items():
        served = model(TREES[tree](n), 0, requests)
        made = sum(m for _, m in served.replies)
        times: dict[str, list[float]] = {client: [] for client in CLIENTS}
        spent: dict[str, float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            order = list(CLIENTS)[round_ % len(CLIENTS):] + list(CLIENTS)[:round_ % len(CLIENTS)]
            for client in order:
                sample = sampled(program, text(client, tree, n, 0, requests))
                if sample.output != printed(client, served):
                    fail(f"{load}, {client}: prints {sample.output[:200]!r}")
                spent[client] = 1e6 * sample.allocated / made
                rows.append((load, client, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[client].append(1000 * sample.elapsed)
        for client, what in CLIENTS.items():
            live = sampled(program, text(client, tree, n, 0, requests), FREQUENT).live
            t = times[client]
            lines.append(f"{load} | {what} | {made} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {spent[client]:.0f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA20I/Exact", "CA20I/Controls", "CA19J", "CA11J/RoundsCertified", "CA14G/Demand", "CA14G/Rounds", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca20i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca20i"):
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
