#!/usr/bin/env python3
"""Step CA11J: each search that a client can choose, compiled (doc/trace/CA11J.md). Run by hand, six minutes; the study's check
covers agda/clients/CA11J and agda/test/refused/CA11J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11j/engines.py'

1. Every engine prints what step CA10F's independent account of the answers expects, cuts included.
2. The choice of a `join` is a real one. The types can't tell, so this compares what a program allocates until the first answer
   with what it allocates for the status of the whole run: a strict engine needs as much, and a waiting one next to nothing.
3. No proof is compiled into the client.
4. The search by rounds gives each client what it asks for, in the order of its rounds, by an account that sorts the answers by
   price and makes no search. It finds an answer beside trees of 2^40 leaves that only fail. All this with either store.
5. A request by rounds makes each transition once, whichever part of its result the client uses. GHC counts them, in a build
   without its optimiser, which can merge two searches and so hide a client that asks for both.
6. A stream gives what the engines give, with each store. It gives its first answer early, and a client reads all answers of a
   large triangle, and then the status, in little memory.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import importlib.util
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

STORES: Final = "ltc"
ENGINES: Final = ("==", *(store + join for store in STORES for join in "swa"))     # `==` is the reference; `a` is a stream

# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {"ur 2 2": "exhausted 2 1 0", "ur 2 1": "cut 2", "ur 2 0": "cut", "u1 2 0": "none", "u1 2 1": "2", "us 2 1": "cut", "us 0 0": "exhausted", "uc 2 1": "3 cut",
                  "tr 1 2": "exhausted (1,1) (1,0) (0,0)", "ux 1 1": "not a request", "xr 1 1": "not a request", "ur 1": "not a request"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11j: {message}")


def sampled(program: Path, request: str) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' failed or was stopped by a limit")
    return sample


def checksum(answers: "list[f.Answer]") -> int:      # type: ignore[name-defined]
    """CA13A.Demands.mix: one number that depends on every number of every answer, and on their order."""
    found = 0
    for number in (n for answer in answers for n in answer):
        found = (31 * found + number + 1) % 1000003
    return found


def expected(member: str, demand: str, n: int, fuel: int) -> str:
    status, answers = f.predicted(member, n, fuel)
    match demand:
        case "r":
            return f.rendered(status, answers)
        case "s":
            return status + "\n"
        case "c":
            return f"{checksum(answers)} {status}\n"
        case _:
            return f.rendered("", answers[:1]).strip() + "\n" if answers else "none\n"


def check(program: Path) -> None:
    cases = [(member, n, fuel) for member in "uti" for n in range(5) for fuel in range(f.enough(member, n) + 2)]
    work = [(engine + request, want + "\n") for request, want in BY_HAND.items() for engine in ENGINES]
    work += [(f"{engine}{member}{demand} {n} {fuel}", expected(member, demand, n, fuel))
             for member, n, fuel in cases for demand in "rs1c" for engine in ENGINES]
    work += [(f"{engine}ur 1 1", "not a request\n") for engine in ("ll", "xs", "=s", "l=")]

    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:300]!r}; expected {item[1][:300]!r}")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"answers: {len(work)} runs printed what was expected, on {len(ENGINES)} names of engines and streams")


PLENTY: Final = 10 ** 15
LIVE: Final = 2.0             # megabytes; seen: 1.01 and 0.12, where the strict search has 10.6 and 4.5
BYTES: Final = 600            # seen: 473 when a request runs once, 1,113 when the program runs it three times

# The search by rounds with the list and with compressed paths, and the most bytes that each may allocate for a transition.
KEPT: Final = {"by": BYTES, "bc": 1000}         # seen: 473 and 854

# Written by hand from the meaning of the requests.
ROUNDS_BY_HAND: Final = {"byur 2 0 1 100 2": "2 ; 1 ; cut", "byur 2 0 9 100 1": "2 1 0 ; exhausted", "byur 2 0 9 1 1": "; cut", "byur 2 0 0 100 2": "; ; cut",
                         "byur 2 0 1 100 0": "cut", "byxr 2 0 1 100 1": "not a request", "byur 2 0 1 100": "not a request", "byus 2 0 1 100 1": "not a request", "byua 2 0 1 100 2": "cut 2 1", "byua 2 0 1 100 4": "exhausted 2 1 0"}


def in_rounds(member: str, n: int, first: int) -> list[str]:
    """Every answer, in the order in which the rounds give them. The first round has all that cost at most `first`, and each later
    one has one price. Python's sort keeps the order of the tree within a round."""
    return [f.rendered("", [answer]).strip() for answer, cost in sorted(f.priced(member, n), key=lambda one: max(one[1], first))]


def rounds(program: Path) -> None:
    """With both stores. The account knows of none, so what it expects is the same."""
    count = 0

    def batches(request: str) -> tuple[list[list[str]], str]:
        nonlocal count
        count += 1
        *found, status = sampled(program, request).output.rstrip("\n").split("; ")
        return [batch.split() for batch in found], status

    for request, want in [(store + request[2:], want) for request, want in ROUNDS_BY_HAND.items() for store in KEPT]:
        count += 1
        if (got := sampled(program, request).output) != want + "\n":
            fail(f"'{request}' prints {got[:300]!r}; expected {want!r}")
    for by, member, n in [(by, member, n) for by in KEPT for member in "uti" for n in range(4 if member != "i" else 3)]:
        for first in range(f.enough(member, n) + 2):
            every = in_rounds(member, n, first)
            for k in (1, 2, 3, len(every) + 1):
                want = [every[i:i + k] for i in range(0, len(every), k)]
                got, status = batches(f"{by}{member}r {n} {first} {k} {PLENTY} {PLENTY}")
                # Where the last answer fills a request, one more request may be needed to see that nothing is left.
                if got not in (want, [*want, []]) or status != "exhausted":
                    fail(f"{by}{member}r {n} {first}, {k} at a time: {got} {status}; expected {want}")
                if len(every) > k and batches(f"{by}{member}r {n} {first} {k} {PLENTY} 1") != (want[:1], "cut"):
                    fail(f"{by}{member}r {n} {first}, {k} once: not the first {k} and `cut`")
            for quota in (1, 2, 7):
                got, status = batches(f"{by}{member}r {n} {first} 2 {quota} {PLENTY}")
                if [a for batch in got for a in batch] != every or status != "exhausted" or max(map(len, got)) > 2:
                    fail(f"{by}{member}r {n} {first}, within {quota} transitions: {got} {status}")
                if (got_all := sampled(program, f"{by}{member}a {n} {first} 2 {quota} 60").output) != f.rendered("exhausted", []).replace("\n", "".join(f" {a}" for a in every) + "\n"):
                    fail(f"{by}{member}a {n} {first}, 60 requests within {quota} transitions: {got_all}; expected {every}")
                count += 1
    print(f"by rounds: {count} runs gave what was expected")

    # An answer of price p, beside trees of 2^40 leaves that only fail. A search with limit p makes 2^(p+1) - 1 transitions.
    # Results that are right can still have been computed several times over: `more` says how. Hence the bound.
    p = 16
    for by, most in KEPT.items():
        request = f"{by}hr {p} 0 1 {PLENTY} 1"
        sample = sampled(program, request)
        each = 1e6 * sample.allocated / (2 ** (p + 1) - 1)
        if sample.output != "0 ; cut\n" or each > most:
            fail(f"'{request}' prints {sample.output[:300]!r} and allocates {each:.0f} bytes for each transition; at most {most} are expected")
        print(f"{by}: an answer of price {p}, beside trees of 2^40 leaves that only fail: {1000 * sample.elapsed:.0f} ms, {each:.0f} bytes allocated for each transition")


def stores(program: Path) -> None:
    """What the choice of a store costs a client, where paths are long: time, and the most live data at frequent collections. Only
    the outputs are checked, since times differ from run to run. CA17D has the measurements."""
    n = 400
    broom = "".join(f"{2 * i} " for i in range(1024))       # each path reads its first choice again, which was decided to the left
    triangle = "".join(f"{answer} " for answer in in_rounds("t", 96, 0))
    print("by rounds, all answers in one request | list: ms, live MB | compressed: ms, live MB")
    for what, request, want in (("triangle 96", f"tr 96 0 {PLENTY} {PLENTY} 2", triangle), (f"1,024 paths of {n + 10} choices", f"br {n} 0 {PLENTY} {PLENTY} 2", broom)):
        row = []
        for by in KEPT:
            sample, live = sampled(program, by + request), f.run(program, by + request, ("-G1", "-A256k", "-F0.1"))
            if live is None or not sample.output == live.output == want + "; exhausted\n":
                fail(f"'{by}{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")
            row.append(f"{1000 * sample.elapsed:.0f}, {live.live:.2f}")
        print(f"{what} | {' | '.join(row)}")


def transitions(program: Path, request: str) -> tuple[str, int]:
    """What a program compiled for profiling prints, and how often it entered `advance`, the transition of the kept search: CA14G's
    with the list, and CA17D's with compressed paths."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    # Name, module, source, number, entries: one line for each place in the call tree.
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    entries = [re.match(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA1(?:4G|7D)\.Machine\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(m[2]) for m in entries if m)


def work(program: Path) -> None:
    """Results and types are the same however often a search is run, and a bound on bytes holds for one workload. This counts,
    exactly. The last two clients are wrong on purpose. The number for each is how often Agda copies the search into it."""
    p = 10
    once = 2 ** (p + 1) - 1           # every node of a complete tree of height p, by hand
    for demand, what, want, times in (("r", "answers and session", "0 ; cut\n", 1), ("f", "answers alone", "cut 0\n", 1), ("l", "session alone", "cut\n", 1),
                                       ("w", "both, not opaque", "cut 0\n", 3), ("n", "both, named in a let", "cut 0\n", 2)):
        for by in KEPT if times == 1 else ("by",):
            output, count = transitions(program, f"{by}h{demand} {p} 0 1 {PLENTY} 1")
            if output != want or count != times * once:
                fail(f"{by}, a client that uses {what}: prints {output[:300]!r}, with {count} transitions; {times * once} are expected")
            print(f"{by}, one request, {what}: {count} transitions, and the search has {once}")


def joins(program: Path) -> None:
    print("engine | MB allocated until the first answer of triangle 128 | for the status alone")
    for engine in ENGINES:
        first, whole = (sampled(program, f"{engine}t{demand} 128 129").allocated for demand in "1s")
        print(f"{engine} | {first:.2f} | {whole:.2f}")
        if engine[1] in "wa" and first > whole / 20 or engine[1] not in "wa" and first < whole * 0.9:
            fail(f"{engine}: its join isn't the one that its name says")


def streams(program: Path) -> None:
    """Most live data, seen at frequent collections, while every answer is read and then the status."""
    print("search | most live MB while the answers of triangle 128 are read, then the status | of upTo 600")
    for engine in ("cs", "cw", "ca"):
        live = []
        for member, n in (("t", 128), ("u", 600)):
            sample = f.run(program, f"{engine}{member}c {n} {n + 1}", ("-G1", "-A256k", "-F0.1"))
            if sample is None or sample.output != expected(member, "c", n, n + 1):
                fail(f"{engine}{member}c {n}: {sample.output if sample else 'stopped'!r}")
            live.append(sample.live)
        print(f"{engine} | {live[0]:.2f} | {live[1]:.2f}")
        if engine == "ca" and max(live) > LIVE:
            fail(f"the stream holds more than {LIVE} MB")


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11j"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"],
                              cwd=root / "ca11j", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in ("CA11J/Certified", "CA10J/Agreement", "CA10A/Answers", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA11J/StreamsCertified", "CA17A/Served", "CA17D/Same", "CA13A/Agreement", "CA14G/Demand", "CA14G/Rounds", "Cubical") if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        check(root / "out" / "Main")
        joins(root / "out" / "Main")
        rounds(root / "out" / "Main")
        stores(root / "out" / "Main")
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'counted'}", "--ghc-flag=-rtsopts", "--ghc-flag=-O0", "--ghc-flag=-prof", "--ghc-flag=-fprof-auto-top", "Main.agda"],
                              cwd=root / "ca11j", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled for profiling: {done.stdout[-3000:]}{done.stderr}")
        work(root / "counted" / "Main")
        streams(root / "out" / "Main")


if __name__ == "__main__":
    main()
