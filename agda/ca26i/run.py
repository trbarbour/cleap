#!/usr/bin/env python3
"""Step CA26I: where a session gives its k-th answer, by probes that only count answers, compiled (doc/trace/CA26I.md). Run by
hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26i/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26i/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. For small searches, both stores, places, numbers of answers and limits, the clients print what a model written here expects. The
   model has one list of transitions, and halves with two ends. A client that is wrong on purpose is told from the right ones.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of both stores' searches: those of the model, for each client.
4. Time, allocation and live data. No threshold.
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
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca21a", HERE / "ca21a" / "run.py")
assert spec and spec.loader
m = importlib.util.module_from_spec(spec)
sys.modules["ca21a"] = m
spec.loader.exec_module(m)          # CA21A's trees, its list of the transitions of a search, and its samples

CLIENTS: Final = {"p": "halving, one session kept", "r": "halving, opened again for each probe", "s": "going on", "c": "one request, cost seen"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26i: {message}")


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Told:
    text: str
    made: int           # transitions of the searches, replays of N included
    requests: int       # that the client makes of a store's search, replays included


Transitions = Sequence[int | None]


def reply(events: Transitions, n: int, k: int, quota: int) -> tuple[int, int]:
    """How many answers a request for k gives, and its transitions."""
    answers = made = 0
    while answers < k and made < quota and n + made < len(events):
        answers += events[n + made] is not None
        made += 1
    return answers, made


def place(e: int | None) -> str:
    return "absent" if e is None else f"at {e}"


def model(client: str, events: Transitions, n: int, k: int, limit: int) -> Told:
    replay = min(n, len(events))
    if client in "sc":
        answers, made = reply(events, n, k, limit)
        at = place(made if answers == k else None)
        return Told(f"{at}\n", replay + made, 1 + (made if k else 0)) if client == "s" else Told(f"{at} | 1 | {made}\n", replay + made, 2)
    probes = [] if k == 0 else [limit]
    low, high = 0, limit
    enough = [events[i] is not None for i in range(n, len(events))]
    found = k == 0 or sum(enough[:limit]) >= k
    if k and found:
        while high - low > 1:
            middle = low + (high - low) // 2
            probes.append(middle)
            low, high = (low, middle) if sum(enough[:middle]) >= k else (middle, high)
    made = sum(reply(events, n, k, w)[1] for w in probes)
    again = client == "r"
    return Told(f"{place(None if not found else 0 if k == 0 else high)} | {len(probes)} | {made + again * n * len(probes)}\n", made + replay * (len(probes) if again else 1 if probes else 0),
                len(probes) * (2 if again else 1) + (not again and bool(probes)))


def first_place(events: Transitions, n: int, k: int, limit: int) -> int | None:
    """From the definition, without halving."""
    return next((w for w in range(limit + 1) if reply(events, n, k, w)[0] >= k), None)


# 1 ------------------------------------------------------------------------------------------------------------------------------

SIZES: Final = {"c": ((0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 3)), "k": ((1, 0), (2, 0), (2, 2), (3, 1)), "h": ((1, 0), (2, 0))}


def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    by_hand = [("plc 1 0 0 1 4", "at 3 | 3 | 8\n"), ("rlc 1 0 1 1 4", "at 2 | 3 | 8\n"), ("scc 1 0 0 2 9", "at 4\n"), ("ccc 1 0 0 2 9", "at 4 | 1 | 4\n"), ("pcc 1 0 0 3 9", "absent | 1 | 4\n"),
               ("pcc 1 0 0 0 9", "at 0 | 0 | 0\n"), ("scc 1 0 0 0 0", "at 0\n"), ("xlc 1 0 0 1 4", "absent | 1 | 4\n"), ("plc 1 0 0 1 x", "not a request\n"), ("qlc 1 0 0 1 4", "not a request\n")]
    asked: list[tuple[str, str]] = []
    wrong: list[tuple[str, str]] = []
    for tree, places in SIZES.items():
        for (size, first), store in product(places, "lc"):
            events = list(m.events(m.TREES[tree](size), first)) if tree in "ck" else [e for e, _ in zip(m.events(m.TREES[tree](size), first), range(60))]
            whole = len(events) if tree in "ck" else 20
            for n, k, limit in product(sorted({0, 1, whole // 2, whole - 1, whole}), range(6), sorted({0, 1, 2, 3, whole // 2, whole - 1, whole, whole + 1, 37})):
                if tree == "h" and n + limit > 60:
                    continue
                request = f"{store}{tree} {size} {first} {n} {k} {limit}"
                wants = {client: model(client, events, n, k, limit).text for client in CLIENTS}
                if any(text.split(" | ")[0].strip() != place(first_place(events, n, k, limit)) for text in wants.values()):
                    fail(f"the model contradicts the definition: {request}, {wants}")
                asked += [(client + request, text) for client, text in wants.items()]
                wrong.append(("x" + request, wants["p"].split(" | ")[0]))

    def output(request: str) -> str:
        return m.sampled(program, request).output
    with ThreadPoolExecutor(4) as pool:
        for (request, want), got in zip(by_hand + asked, pool.map(output, [r for r, _ in by_hand + asked])):
            if got != want:
                fail(f"'{request}' prints {got!r}; expected {want!r}")
        told = sum(got.split(" | ")[0] != want for (_, want), got in zip(wrong, pool.map(output, [r for r, _ in wrong])))
    if not told:
        fail("the wrong client isn't told")
    absent = sum(text.startswith("absent") for _, text in asked)
    print(f"small searches: {len(asked)} requests, {len(asked) // len(CLIENTS)} to each of {len(CLIENTS)} clients, and {len(by_hand)} written by hand printed what is expected; "
          f"{absent} say that the answer is absent; {told} of {len(wrong)} requests tell the wrong client")


# 3 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Load:
    tree: str
    size: int
    first: int
    number: int
    k: int
    limit: int


def transitions(program: Path, request: str) -> tuple[str, int]:
    """What is printed, and how often the searches of both stores were entered: once for each transition and once for each request."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    found = [re.match(r"\s*du?_ask(?:'45'counted\S*)?_\d+\s+MAlonzo\.Code\.(?:CA20I\.Counting|CA21A\.Counting|CA14G\.Machine|CA17D\.Machine)\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(match[2]) for match in found if match)


def counts(program: Path) -> None:
    loads = {"the first of 1,024 answers": Load("k", 10, 0, 0, 1, 5000), "the last of them": Load("k", 10, 0, 0, 1024, 5000), "one more than there are": Load("k", 10, 0, 0, 1025, 5000),
             "the last, from halfway": Load("k", 10, 0, 2048, 1024 - 512, 5000), "one answer after a long gap": Load("h", 9, 0, 0, 1, 5000)}
    print("search | store | client | probes | transitions of the model | that GHC counted")
    for (what, load), store in product(loads.items(), "lc"):
        events = [e for e, _ in zip(m.events(m.TREES[load.tree](load.size), load.first), range(20000))]
        k = load.k if load.number == 0 else sum(e is not None for e in events[load.number:])
        for client, name in CLIENTS.items():
            want = model(client, events, load.number, k, load.limit)
            text, entries = transitions(program, f"{client}{store}{load.tree} {load.size} {load.first} {load.number} {k} {load.limit}")
            fields = text.split(" | ")
            print(f"{what} (k = {k}) | {store} | {name} | {fields[1] if len(fields) > 1 else '-'} | {want.made} | {entries - want.requests}")
            if text != want.text or entries - want.requests != want.made:
                fail(f"{what}, {store}, {name}: {text!r}, {entries} entries; expected {want}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"the 32,768th of 65,536 answers": Load("k", 16, 16, 0, 32768, 1 << 18), "the same, from the stored number 98,000": Load("k", 16, 16, 98000, 100, 1 << 18),
                "one answer after 2^17 nodes": Load("h", 16, 0, 0, 1, 1 << 18), "a 70,000th answer that isn't there": Load("c", 16, 16, 0, 70000, 1 << 18)}
ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | store | client | probes | transitions, with replays | median ms (least to most) | allocated MB | most live MB"]
    for what, load in LOADS.items():
        events = [e for e, _ in zip(m.events(m.TREES[load.tree](load.size), load.first), range(load.number + load.limit + 1))]
        if len(events) < load.limit // 4:
            fail(f"{what}: the search is short")
        asked = {}
        for store, client in product("lc", CLIENTS):
            if client == "r" and load.number == 0:
                continue
            asked[store, client] = f"{client}{store}{load.tree} {load.size} {load.first} {load.number} {load.k} {load.limit}", model(client, events, load.number, load.k, load.limit)
        times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
        allocated: dict[tuple[str, str], float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            at = round_ % len(asked)
            for key in [*asked][at:] + [*asked][:at]:
                request, want = asked[key]
                sample = m.sampled(program, request)
                if sample.output != want.text:
                    fail(f"{what}, {key}: prints {sample.output!r}; expected {want.text!r}")
                allocated[key] = sample.allocated
                rows.append((what, key[0], CLIENTS[key[1]], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[key].append(1000 * sample.elapsed)
        for key, t in times.items():
            request, want = asked[key]
            fields = want.text.split(" | ")
            live = m.sampled(program, request, m.FREQUENT).live
            lines.append(f"{what} | {key[0]} | {CLIENTS[key[1]]} | {fields[1] if len(fields) > 1 else '-'} | {want.made} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f}")
            print(lines[-1], flush=True)
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")



# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA26I/Halving", "CA26I/Reading", "CA26I/Right", "CA26I/Controls", "CA24C", "CA23C", "CA21A/Exact", "CA21B", "CA20J", "CA20K", "CA19J", "CA11J/RoundsCertified",
                 "CA11J/RoundsStoresCertified", "CA11J/RoundsCountedCertified", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca26i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca26i"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        small(program)
        counts(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
