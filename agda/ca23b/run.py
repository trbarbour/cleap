#!/usr/bin/env python3
"""Step CA23B: a stored number checked without keeping the answers, compiled (doc/trace/CA23B.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23b/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23b/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. Each client prints the verdict, the next answer and the number of calls that a model written here expects. The model is CA22A's
   list of the transitions of a tree. One client clamps a number that is too large, and is told from the right ones.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of the search and the answers that are put in order. The clients
   that go on make each transition once, however often they stop. One that begins again makes far more.
4. Time, allocation, the most live data at any time, and the live data at the pauses. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca22a", HERE / "ca22a" / "run.py")
assert spec and spec.loader
m = importlib.util.module_from_spec(spec)
sys.modules["ca22a"] = m
spec.loader.exec_module(m)

CLIENTS: Final = {"s": "keeps no answer", "k": "CA21D's, holds all answers", "q": "counted requests, answers dropped", "c": "wrong: clamps", "a": "wrong: begins again"}
FAR: Final = 10 ** 30


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23b: {message}")


@dataclass(frozen=True)
class Request:
    client: str
    tree: str
    n: int
    first: int
    allowance: int
    calls: int
    number: int

    def text(self) -> str:
        return f"{self.client}{self.tree} {self.n} {self.first} {self.allowance} {self.calls} {self.number}"


@dataclass(frozen=True)
class Expected:
    output: str
    advances: int         # transitions without openings of rounds, with those of the page, if none is made twice


def model(r: Request) -> Expected:
    """From the list of transitions alone. A call is made only while the check is pending."""
    T = r.number
    limit = min(T, r.allowance * r.calls) + 10                                # and the 9 of the page
    seen = list(islice(m.events(r.tree, r.n, r.first), limit))
    whole = len(seen) if len(seen) < limit else None                          # known only if the end is among them

    def after(calls: int) -> Expected | None:
        made = min(T, r.allowance * calls)
        place = made if whole is None else min(made, whole)
        if T == made and (place == T or r.client == "c"):
            given, page = [], seen[place:place + 9]
            for at, event in enumerate(page, 1):
                if event.answer is not None:
                    given, page = [event.answer], page[:at]
                    break
            over = place + len(page) == whole
            text = "success " + "".join(f"{v} " for v in given) + ("exhausted" if over else "cut")
        elif place == whole:
            text, page = "invalid", []
        elif calls == r.calls:
            text, page = "pending", []
        else:
            return None
        return Expected(f"{text}; calls {calls}\n", sum(not e.opening for e in seen[:place] + page))
    return next(found for calls in range(r.calls + 1) if (found := after(calls)))


def whole_of(tree: str, n: int, first: int) -> int:
    return sum(1 for _ in m.events(tree, n, first))


# 1 ------------------------------------------------------------------------------------------------------------------------------

# Written by hand. With 0 as the first limit the root of a complete tree of height 1 waits (1), a round opens (2), and there are two
# answers (3, 4).
BY_HAND: Final = {"sc 1 0 3 5 4": "success exhausted; calls 2", "sc 1 0 3 5 3": "success 1 exhausted; calls 1", "sc 1 0 3 5 5": "invalid; calls 2", "sc 1 0 3 1 5": "pending; calls 1",
                  "sc 1 0 3 5 0": "success 1 cut; calls 0", "sc 1 0 0 2 4": "pending; calls 2", "cc 1 0 9 5 5": "success exhausted; calls 1", "cc 1 0 4 5 5": "invalid; calls 1",
                  "xc 1 0 3 5 4": "not a request", "sx 1 0 3 5 4": "not a request", "sc 1 0 3 5": "not a request"}


def verdicts(program: Path) -> None:
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    told = requests = 0
    for tree, sizes in (("c", (0, 1, 3)), ("k", (1, 3)), ("h", (1, 3))):
        for n in sizes:
            for first in (0, 2):
                N = whole_of(tree, n, first) if tree != "h" else 60           # the trees that fail have 2^40 leaves
                for number in sorted({0, 1, 2, N // 2, N - 1, N, N + 1, N + 5, *([FAR] if tree != "h" else [])}):
                    for allowance, calls in ((0, 3), (1, 0), (1, 7), (3, 100), (N - 1, 2), (N, 1), (1000, 2)):
                        for client in CLIENTS:
                            if client == "a" and allowance * calls > number:
                                continue                                     # its later calls allow more than `calls` would
                            r = Request(client, tree, n, first, allowance, calls, number)
                            work.append((r.text(), model(r).output))
                            if client == "c":
                                requests += 1
                                told += work[-1][1] != model(Request("s", tree, n, first, allowance, calls, number)).output

    def compare(item: tuple[str, str]) -> None:
        if (got := m.sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if not told:
        fail("no request tells the client that clamps")
    print(f"verdicts: {len(work)} runs printed what the model expects, by {len(CLIENTS)} clients; {told} of {requests} requests tell the one that clamps")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counted(program: Path) -> None:
    print("tree | number | allowance | client | transitions that GHC counted | in one go")
    for tree, n, first in (("c", 8, 0), ("k", 7, 7)):
        N = whole_of(tree, n, first)
        for what, number in (("half", N // 2), ("the whole search", N), ("one more", N + 1)):
            for allowance in (1, 50, N + 1):
                for client in "skqa":
                    r = Request(client, tree, n, first, allowance, 10 ** 6, number)
                    want = model(r)
                    output, advances, _ = m.profiled(program, r.text())
                    print(f"{tree} {n} {first} | {what} | {allowance} | {CLIENTS[client]} | {advances} | {want.advances}")
                    if client != "a" and output != want.output:
                        fail(f"{r.text()}: prints {output!r}, and {want.output!r} is expected")
                    if (advances == want.advances) != (client != "a" or allowance > N):
                        fail(f"{r.text()}: {advances} transitions, and {want.advances} in one go")


# 4 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"65,535 different answers, depth first": ("k", 16, 16, 196605), "65,535 different answers, cheapest first": ("k", 16, 0, 196621),
                "65,535 equal answers, depth first": ("c", 16, 16, 131070)}
ROUNDS: Final = 7


def retained(program: Path, request: str) -> list[int]:
    """The bytes in use at each pause, after all garbage is collected."""
    done = subprocess.run([str(program), "weigh", "+RTS", "-T", "-RTS"], input=request + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"'{request}' failed when weighed: {done.stderr[-300:]}")
    return [int(line) for line in done.stderr.split()]


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | calls | client | median ms (least to most) | allocated MB | most live MB | most live MB at a pause, and at the last"]
    for load, (tree, n, first, number) in LOADS.items():
        for calls in (1, 10, 1000):
            requests = {client: Request(client, tree, n, first, -(-number // calls), calls, number) for client in "skq"}
            wanted = {client: model(r).output for client, r in requests.items()}
            if len(set(wanted.values())) != 1 or not wanted["s"].startswith("success"):
                fail(f"{load}: {wanted}")
            times: dict[str, list[float]] = {client: [] for client in requests}
            allocated: dict[str, float] = {}
            for round_ in range(ROUNDS + 1):                    # the first is a warm-up
                at = round_ % len(requests)
                for client in [*requests][at:] + [*requests][:at]:
                    sample = m.sampled(program, requests[client].text())
                    if sample.output != wanted[client]:
                        fail(f"{load}, {client}: prints {sample.output[:200]!r}")
                    allocated[client] = sample.allocated
                    rows.append((load, calls, CLIENTS[client], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                    if round_:
                        times[client].append(1000 * sample.elapsed)
            for client, t in times.items():
                live = m.sampled(program, requests[client].text(), m.FREQUENT).live
                held = retained(program, requests[client].text())
                lines.append(f"{load} | {calls} | {CLIENTS[client]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[client]:.1f} | {live:.2f} | {max(held) / 1e6:.2f}, {held[-1] / 1e6:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "calls", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA23B/Same", "CA23B/Controls", "CA21D/Right", "CA22A/Exact", "CA20I/Exact", "CA20J", "CA19J", "CA11J/RoundsCertified", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca23b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca23b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        verdicts(program)
        counted(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
