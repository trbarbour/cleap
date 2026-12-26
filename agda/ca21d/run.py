#!/usr/bin/env python3
"""Step CA21D: the check in parts, compiled (doc/trace/CA21D.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21d/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21d/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. Each client prints the verdict, the answers and the calls that a model written here expects: CA20I's list of the
   transitions of a tree whose choices are all different.
2. No proof is compiled into the client.
3. GHC counts how often the search takes a transition, in a build without its optimiser. The check in parts takes each of them
   once, however often it stops. One that begins again at each call takes far more.
4. Time, allocation and live data for allowances of different sizes, and for long numbers. No threshold.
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
spec = importlib.util.spec_from_file_location("ca20i", HERE / "ca20i" / "run.py")
assert spec and spec.loader
m = importlib.util.module_from_spec(spec)
sys.modules["ca20i"] = m
spec.loader.exec_module(m)
sys.set_int_max_str_digits(0)

HUGE: Final = 10 ** 1000
DIGITS: Final = 100_000


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21d: {message}")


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
        return f"{self.client}{self.tree} {self.n} {self.first} {self.allowance} {self.calls} {DIGITS} {self.number}"


def model(r: Request) -> str:
    """The verdict from the list of transitions alone. A call is made only while the check is pending."""
    root, T = m.TREES[r.tree](r.n), r.number
    limit = (T if r.client == "j" else min(T, r.allowance * r.calls)) + 1
    limit = min(limit, sys.maxsize)
    seen = list(islice(m.events(root, r.first), limit))          # one more than can be used shows whether anything is left
    whole = len(seen) if len(seen) < limit else None              # known only if the end is among them

    def verdict(allowed: int) -> str:
        if T <= allowed and (whole is None or T <= whole):
            answers = "".join(f"{v} " for v in seen[:T] if v is not None)
            return f"success {answers}{'exhausted' if whole == T else 'cut'}"
        if whole is not None and whole < T and whole <= allowed:
            return "invalid"
        return "pending"

    if r.client == "j":
        return f"{verdict(T)}; calls 1\n"
    for calls in range(r.calls + 1):
        if (what := verdict(r.allowance * calls)) != "pending" or calls == r.calls:
            return f"{what}; calls {calls}\n"
    raise AssertionError


def whole_of(tree: str, n: int, first: int) -> int:
    return sum(1 for _ in m.events(m.TREES[tree](n), first))


# 1 ------------------------------------------------------------------------------------------------------------------------------

# Written by hand. With 0 as the first limit the root of a complete tree of height 1 waits (1), a round opens (2), and there are two
# answers (3, 4).
BY_HAND: Final = {"cc 1 0 3 5 9 4": "success 1 1 exhausted; calls 2", "cc 1 0 3 5 9 3": "success 1 cut; calls 1", "cc 1 0 3 5 9 5": "invalid; calls 2", "cc 1 0 3 1 9 5": "pending; calls 1",
                  "cc 1 0 3 5 9 0": "success cut; calls 0", "cc 1 0 0 2 9 4": "pending; calls 2", "jc 1 0 0 0 9 5": "invalid; calls 1", "cc 1 0 3 5 2 100": "too long", "cc 1 0 3 5 3 -1": "no number",
                  "cc 1 0 3 5 3 ": "no number", "rc 1 0 3 5 3 000": "read 0", "xc 1 0 3 5 9 4": "not a request", "cx 1 0 3 5 9 4": "not a request"}


def verdicts(program: Path) -> None:
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    for tree, sizes in (("c", (0, 1, 3)), ("h", (1, 3))):
        for n in sizes:
            for first in (0, 2):
                N = whole_of(tree, n, first) if tree == "c" else 60       # the trees that fail have 2^40 leaves
                for number in sorted({0, 1, 2, N // 2, N - 1, N, N + 1, *([HUGE] if tree == "c" else [])}):
                    for allowance, calls in ((0, 3), (1, 0), (1, 7), (3, 100), (N - 1, 2), (N, 1), (1000, 2)):
                        for client in "cjaod":
                            # Beginning again allows as much in the k-th call as k calls that go on.
                            r = Request(client, tree, n, first, allowance, calls, number)
                            work.append((r.text(), model(r)))
    print(f"verdicts: {m.compared(program, work)} runs printed what the model expects, by 5 clients")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counted(program: Path) -> None:
    """Exact. The numbers of nodes and rounds are written by hand, and don't come from the model."""
    p = 10
    nodes, rounds = 2 ** (p + 1) - 1, p
    N = nodes + rounds
    if whole_of("c", p, 0) != N:
        fail(f"{whole_of('c', p, 0)} transitions in the model, and {N} are expected")
    print("number | allowance | client | transitions of the search that GHC counted | nodes of the tree")
    for what, number in (("the whole search", N), ("one more", N + 1), ("10^1000", HUGE)):
        for allowance in (1, 50, N):
            for client in "cjaod":
                if client == "a" and allowance == 1:
                    continue
                r = Request(client, "c", p, 0, allowance, 10 ** 6, number)
                output, count = m.transitions(program, r.text())
                if output != model(r):
                    fail(f"{r.text()[:80]}: prints {output[-100:]!r}")
                print(f"{what} | {allowance} | {client} | {count} | {nodes}")
                once = client != "a" or allowance == N
                if (count == nodes) != once:
                    fail(f"{r.text()[:80]}: {count} transitions, and the search has {nodes}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def loads() -> dict[str, tuple[dict[str, str], dict[str, str]]]:
    """For each load: the request of each client, and what it prints. Most numbers are past the end, so that no time goes
    into printing 16,384 answers."""
    n = 14
    N = whole_of("c", n, 0)
    result = {}
    for calls in (1, 10, 100, 1000):
        allowance = -(-N // calls)
        requests = {client: Request(client, "c", n, 0, allowance, 10 ** 6, N + 1) for client in ("cjoa" if calls <= 10 else "co")}
        result[f"N + 1, with N = {N} transitions, up to {calls} calls"] = ({c: r.text() for c, r in requests.items()}, {c: model(r) for c, r in requests.items()})
    for calls in (1, 1000):                     # the work of putting answers in order is only done if they are printed
        requests = {client: Request(client, "c", n, 0, -(-N // calls), 10 ** 6, N) for client in "co"}
        result[f"the same with N, answers printed, up to {calls} calls"] = ({c: r.text() for c, r in requests.items()}, {c: model(r) for c, r in requests.items()})
    for digits in (10, 1000, 10_000):
        requests = {client: Request(client, "c", n, 0, N, 10, 10 ** (digits - 1)) for client in "cd"}
        want = {c: model(r) for c, r in requests.items()}
        texts = {c: r.text() for c, r in requests.items()}
        texts["r"], want["r"] = "r" + texts["c"][1:], "read\n"
        result[f"an overrun of {digits} digits"] = (texts, want)
    return result


CLIENTS: Final = {"c": "goes on", "j": "a copy of CA20J's `resume`", "a": "begins again", "o": "goes on, answers put in order at each pause", "d": "takes one from the number each time", "r": "only reads the number"}


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | client | median ms (least to most) | allocated MB | most live MB"]
    for load, (texts, wanted) in loads().items():
        times: dict[str, list[float]] = {client: [] for client in texts}
        allocated: dict[str, float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            at = round_ % len(texts)
            for client in [*texts][at:] + [*texts][:at]:
                sample = m.sampled(program, texts[client])
                if sample.output != wanted[client]:
                    fail(f"{load}, {client}: prints {sample.output[-200:]!r}")
                allocated[client] = sample.allocated
                rows.append((load, client, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[client].append(1000 * sample.elapsed)
        for client, t in times.items():
            live = m.sampled(program, texts[client], m.FREQUENT).live
            lines.append(f"{load} | {CLIENTS[client]} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[client]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA21D/Right", "CA21D/Controls", "CA11J/RoundsCertified", "CA14G/Rounds", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca21d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca21d"):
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
