#!/usr/bin/env python3
"""Step CA11D: the position client and both ways round the square, compiled and compared with an account that shares no code
with them (doc/reports/REPORT-CA11D.md). Run by hand, for about two minutes; the study's check covers agda/clients/CA11D and
agda/test/refused/CA11D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11d/run.py'

Needs `agda` of the study's pin on the PATH, and works on a copy. The account is step CA10F's (agda/ca10f/run.py): it lists
every occurrence with the fuel that it costs. Here an occurrence is its number in that list, so equal answers are told apart.
"""
import importlib.util
import shutil
import subprocess
import sys
import tempfile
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


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11d: {message}")


@dataclass(frozen=True)
class Listed:
    """One run: its status, and its occurrences by their number in the full left-first list."""
    status: str
    numbers: tuple[int, ...]


Occurrences = list[tuple[tuple[int, ...], int]]


def occurrences(member: str, n: int) -> Occurrences:
    return [((0, 0), 1), ((0, 0), 1)] if member == "z" else f.priced(member, n)


def listed(every: Occurrences, fuel: int, right_first: bool) -> Listed:
    found = tuple(k for k, (_, cost) in enumerate(every) if cost <= fuel)
    return Listed("exhausted" if len(found) == len(every) else "cut", found[::-1] if right_first else found)


def expected(route: str, member: str, n: int, fuel: int, extra: int) -> str:
    every = occurrences(member, n)
    source, target = listed(every, fuel, route == "b"), listed(every, fuel + extra, route != "b")
    shown = "".join(f.rendered(run.status, [every[k][0] for k in run.numbers]) for run in (source, target))
    places = " ".join(["at", *(str(target.numbers.index(k)) for k in source.numbers)]) + "\n"
    if route == "q":
        return shown + places + places
    return shown + (places if target.status == "exhausted" else "no places: the second is cut\n")


def main() -> None:
    if len(sys.argv) != 1:
        fail("takes no arguments")
    by_hand = [[part.strip() for part in line.split("|")] for line in (HERE / "ca11d" / "vectors.txt").read_text().splitlines() if line[0] != "#"]
    if not by_hand:
        fail("vectors.txt is empty")
    work = [(request, "\n".join(want) + "\n") for request, *want in by_hand]
    cut_to_finished = cut_to_cut = 0
    for member, sizes in (("u", range(5)), ("z", range(1)), ("t", range(4)), ("i", range(3))):
        for n in sizes:
            every = occurrences(member, n)
            enough = max(cost for _, cost in every)
            for fuel in range(enough + 2):
                for extra in sorted({0, 1, enough}):
                    status = [listed(every, k, False).status for k in (fuel, fuel + extra)]
                    cut_to_finished += status == ["cut", "exhausted"]
                    cut_to_cut += status == ["cut", "cut"]
                    work += [(f"{route} {member} {n} {fuel} {extra}", expected(route, member, n, fuel, extra)) for route in "onbsq"]
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11d"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"],
                              cwd=root / "ca11d", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")

        def compare(item: tuple[str, str]) -> None:
            request, want = item
            sample = f.run(root / "out" / "Main", request)
            if sample is None:
                fail(f"'{request}' failed or was stopped by a limit")
            if sample.output != want:
                fail(f"'{request}' prints {sample.output!r}; expected {want!r}")

        with ThreadPoolExecutor(4) as pool:
            list(pool.map(compare, work))
    print(f"ca11d: {len(work)} runs printed what was expected: {len(by_hand)} requests written by hand, and {(len(work) - len(by_hand)) // 5} "
          f"cases on 5 routes, of which {cut_to_finished} place a cut run in a finished one and {cut_to_cut} a cut run in a cut one")


if __name__ == "__main__":
    main()
