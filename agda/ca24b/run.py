#!/usr/bin/env python3
"""Step CA24B: a stored number checked without keeping the answers, on both stores, compiled (doc/trace/CA24B.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24b/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24b/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. Each client prints, on each store, the verdict, the next answer and the number of calls that CA23B's model expects, which is written
   from the list of the transitions of a tree. One client clamps a number that is too large, and is told from the right ones.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of the search, by the store's own machine. The other machine makes none.
4. The bytes in use at the pauses tell the client that keeps the tree, whose verdicts are right.
5. Time, allocation, the most live data at any time, and the live data at the pauses. No threshold.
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
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca23b", HERE / "ca23b" / "run.py")
assert spec and spec.loader
b = importlib.util.module_from_spec(spec)
sys.modules["ca23b"] = b
spec.loader.exec_module(b)

STORES: Final = {"l": "list", "c": "compressed"}
CLIENTS: Final = {"s": "keeps no answer", "q": "counted requests, answers dropped", "c": "wrong: clamps", "t": "wrong: keeps the tree"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24b: {message}")


def line(r: "b.Request", store: str) -> str:                               # type: ignore[name-defined]
    text = r.text()
    return text[0] + store + text[1:]


# 1 ------------------------------------------------------------------------------------------------------------------------------

BAD: Final = ("xlc 1 0 3 5 4", "sxc 1 0 3 5 4", "slx 1 0 3 5 4", "slc 1 0 3 5", "sc 1 0 3 5 4")


def verdicts(program: Path) -> None:
    work = [(request, "not a request\n") for request in BAD]
    work += [(text[0] + store + text[1:], want + "\n") for text, want in b.BY_HAND.items() if want != "not a request" for store in STORES]
    told = requests = 0
    for tree, sizes in (("c", (0, 1, 3)), ("k", (1, 3)), ("h", (1, 3))):
        for n in sizes:
            for first in (0, 2):
                N = b.whole_of(tree, n, first) if tree != "h" else 60         # the trees that fail have 2^40 leaves
                for number in sorted({0, 1, 2, N // 2, N - 1, N, N + 1, N + 5, *([b.FAR] if tree != "h" else [])}):
                    for allowance, calls in ((0, 3), (1, 0), (1, 7), (3, 100), (N - 1, 2), (N, 1), (1000, 2)):
                        right = b.model(b.Request("s", tree, n, first, allowance, calls, number)).output
                        for client in CLIENTS:
                            r = b.Request(client, tree, n, first, allowance, calls, number)
                            want = b.model(r).output
                            work += [(line(r, store), want) for store in STORES]
                            if client == "c":
                                requests += 1
                                told += want != right

    def compare(item: tuple[str, str]) -> None:
        if (got := b.m.sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if not told:
        fail("no request tells the client that clamps")
    print(f"verdicts: {len(work)} runs printed what the model expects, by {len(CLIENTS)} clients on {len(STORES)} stores; {told} of {requests} requests tell the one that clamps")


# 3 ------------------------------------------------------------------------------------------------------------------------------

MACHINES: Final = {"l": r"CA14G\.Machine", "c": r"CA17D\.Machine"}


def advances(program: Path, request: str) -> tuple[str, dict[str, int]]:
    """What is printed, and the transitions but for openings that each machine made."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    return done.stdout, {store: sum(int(found[1]) for text in lines
                                    if (found := re.match(rf"\s*du?_advance_\d+\s+MAlonzo\.Code\.{module}\s.*?\s\d+\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", text)))
                         for store, module in MACHINES.items()}


def counted(program: Path) -> None:
    print("tree | number | allowance | store | client | transitions that GHC counted | in one go")
    for tree, n, first in (("c", 8, 0), ("k", 7, 7)):
        N = b.whole_of(tree, n, first)
        for what, number in (("half", N // 2), ("the whole search", N), ("one more", N + 1)):
            for allowance in (1, 50, N + 1):
                for store in STORES:
                    for client in "sqt":
                        r = b.Request(client, tree, n, first, allowance, 10 ** 6, number)
                        want = b.model(r)
                        output, made = advances(program, line(r, store))
                        print(f"{tree} {n} {first} | {what} | {allowance} | {STORES[store]} | {CLIENTS[client]} | {made[store]} | {want.advances}")
                        if output != want.output or made != {**dict.fromkeys(STORES, 0), store: want.advances}:
                            fail(f"{line(r, store)}: prints {output!r} after {made} transitions; {want} is expected")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def retained(program: Path) -> None:
    """Depth first over many answers next to nothing waits. So a client that keeps nothing needs as little at a late pause as at an early
    one, and one that keeps the tree needs more and more. The threshold is 1 MB, for a tree that takes many times that."""
    print("store | client | MB in use at the first pause, and at the last")
    for store in STORES:
        for client in "sqt":
            r = b.Request(client, "k", 14, 14, 5000, 100, 49149)
            held = b.retained(program, line(r, store))
            print(f"{STORES[store]} | {CLIENTS[client]} | {held[0] / 1e6:.2f} | {held[-1] / 1e6:.2f}")
            if (held[-1] - held[0] > 1e6) != (client == "t"):
                fail(f"{line(r, store)}: {held} bytes in use at the pauses")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | store | calls | client | median ms (least to most) | allocated MB | most live MB | most live MB at a pause, and at the last"]
    for load, (tree, n, first, number) in b.LOADS.items():
        for calls in (1, 10, 1000):
            requests = {(store, client): b.Request(client, tree, n, first, -(-number // calls), calls, number) for store in STORES for client in "sqt"}
            wanted = {b.model(r).output for r in requests.values()}
            if len(wanted) != 1 or not (want := wanted.pop()).startswith("success"):
                fail(f"{load}: {wanted}")
            times: dict[tuple[str, str], list[float]] = {key: [] for key in requests}
            allocated: dict[tuple[str, str], float] = {}
            for round_ in range(ROUNDS + 1):                    # the first is a warm-up
                at = round_ % len(requests)
                for store, client in [*requests][at:] + [*requests][:at]:
                    sample = b.m.sampled(program, line(requests[store, client], store))
                    if sample.output != want:
                        fail(f"{load}, {store}{client}: prints {sample.output[:200]!r}")
                    allocated[store, client] = sample.allocated
                    rows.append((load, STORES[store], calls, CLIENTS[client], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                    if round_:
                        times[store, client].append(1000 * sample.elapsed)
            for (store, client), t in times.items():
                text = line(requests[store, client], store)
                live = b.m.sampled(program, text, b.m.FREQUENT).live
                held = b.retained(program, text)
                lines.append(f"{load} | {STORES[store]} | {calls} | {CLIENTS[client]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[store, client]:.1f} | {live:.2f} | {max(held) / 1e6:.2f}, {held[-1] / 1e6:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "store", "calls", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA24B/Exact", "CA24B/Controls", "CA22M/Exact", *b.PROOFS)


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca24b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca24b"):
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
        retained(program)
        counted(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
