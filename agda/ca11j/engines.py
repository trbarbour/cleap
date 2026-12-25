#!/usr/bin/env python3
"""Step CA11J: each engine that a client can choose, compiled (doc/trace/CA11J.md). Run by hand, two minutes; the study's check
covers agda/clients/CA11J and agda/test/refused/CA11J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11j/engines.py'

1. Every engine prints what step CA10F's independent account of the answers expects, cuts included.
2. The choice of a `join` is a real one. The types can't tell, so this compares what a program allocates until the first answer
   with what it allocates for the status of the whole run: a strict engine needs as much, and a waiting one next to nothing.
3. No proof is compiled into the client.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import importlib.util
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
ENGINES: Final = ("==", *(store + join for store in STORES for join in "sw"))      # `==` is the reference

# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {"ur 2 2": "exhausted 2 1 0", "ur 2 1": "cut 2", "ur 2 0": "cut", "u1 2 0": "none", "u1 2 1": "2", "us 2 1": "cut", "us 0 0": "exhausted",
                  "tr 1 2": "exhausted (1,1) (1,0) (0,0)", "ux 1 1": "not a request", "xr 1 1": "not a request", "ur 1": "not a request"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11j: {message}")


def sampled(program: Path, request: str) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' failed or was stopped by a limit")
    return sample


def expected(member: str, demand: str, n: int, fuel: int) -> str:
    status, answers = f.predicted(member, n, fuel)
    match demand:
        case "r":
            return f.rendered(status, answers)
        case "s":
            return status + "\n"
        case _:
            return f.rendered("", answers[:1]).strip() + "\n" if answers else "none\n"


def check(program: Path) -> None:
    cases = [(member, n, fuel) for member in "uti" for n in range(5) for fuel in range(f.enough(member, n) + 2)]
    work = [(engine + request, want + "\n") for request, want in BY_HAND.items() for engine in ENGINES]
    work += [(f"{engine}{member}{demand} {n} {fuel}", expected(member, demand, n, fuel))
             for member, n, fuel in cases for demand in "rs1" for engine in ENGINES]
    work += [(f"{engine}ur 1 1", "not a request\n") for engine in ("ll", "xs", "=s", "l=")]

    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:300]!r}; expected {item[1][:300]!r}")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"answers: {len(work)} runs printed what was expected, on {len(ENGINES)} names of engines")


def joins(program: Path) -> None:
    print("engine | MB allocated until the first answer of triangle 128 | for the status alone")
    for engine in ENGINES:
        first, whole = (sampled(program, f"{engine}t{demand} 128 129").allocated for demand in "1s")
        print(f"{engine} | {first:.2f} | {whole:.2f}")
        if engine[1] == "w" and first > whole / 20 or engine[1] != "w" and first < whole * 0.9:
            fail(f"{engine}: its join isn't the one that its name says")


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
        if proofs := [m for m in ("CA11J/Certified", "CA10J/Agreement", "CA10A/Answers", "Cubical") if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        check(root / "out" / "Main")
        joins(root / "out" / "Main")


if __name__ == "__main__":
    main()
