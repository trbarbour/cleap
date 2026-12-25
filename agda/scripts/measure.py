#!/usr/bin/env python3
"""Costs of the routes of step CA8 (doc/reports/REPORT-CA8.md, section 6). Run by hand; it isn't part of the check.

    nix-shell agda/toolchain.nix --run 'python3 agda/scripts/measure.py [repeats]'

Needs `agda` of the study's pin on the PATH. Each route starts from a copy with no interface files of ours; those of the
Cubical library come with the toolchain. Prints one line for each measurement: median and range of the repeats.

Memory (step CA11I, doc/reports/REPORT-CA11I.md): the kernel's peak for a program is never below this script's own peak at the
time when it starts the program. Where it isn't above that, it is printed as `at most`. A run also asks GHC's runtime what
it held and what it allocated. These are three different amounts. For the most data live at once see agda/ca11i/run.sh.
"""
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
WORKLOADS = ["u 2 2", "u 600 600", "u 1500 1500"]


def own_peak() -> int:
    """This script's own peak resident memory, in KiB."""
    return next(int(line.split()[1]) for line in Path("/proc/self/status").read_text().splitlines() if line.startswith("VmHWM:"))


def timed(command: list[str], cwd: Path, given: str = "") -> tuple[float, tuple[float, bool], str]:
    """Seconds; peak resident MiB of the largest process, and whether that is sure to be the program's own; and what it printed."""
    with tempfile.TemporaryFile("w+") as inp, tempfile.TemporaryFile("w+") as out:
        inp.write(given)
        inp.seek(0)
        start = time.monotonic()
        process = subprocess.Popen(command, cwd=cwd, stdin=inp, stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(process.pid, 0)
        seconds = time.monotonic() - start
        out.seek(0)
        text = out.read()
    if status != 0:
        sys.exit(f"{command} failed: {text}")
    return seconds, (usage.ru_maxrss / 1024, usage.ru_maxrss > own_peak()), text


def asked(program: str, cwd: Path, given: str) -> str:
    """What GHC's runtime says of one more run, which isn't timed."""
    with tempfile.TemporaryDirectory() as name:
        report = Path(name) / "rts"
        timed([program, "+RTS", f"-t{report}", "--machine-readable", "-RTS"], cwd, given)
        said = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', report.read_text()))
    return (f"runtime held {int(said['max_mem_in_use_bytes']) / 1e6:.1f} MB at its peak; "
            f"{int(said['allocated_bytes']) / 1e6:.2f} MB allocated in all")


def show(what: str, seconds: list[float], memory: list[tuple[float, bool]]) -> None:
    print(f"{what:58} {statistics.median(seconds):7.2f} s ({min(seconds):.2f} to {max(seconds):.2f})"
          f"  process peak {'' if all(own for _, own in memory) else 'at most '}{max(peak for peak, _ in memory):.1f} MiB", flush=True)


def fresh(root: Path) -> Path:
    shutil.rmtree(root, ignore_errors=True)
    root.mkdir()
    for part in ("src", "clients"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build"))
    return root / "clients"


def main() -> None:
    repeats = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    with tempfile.TemporaryDirectory() as name:
        root = Path(name) / "copy"
        checked = {"plain client": "main/MainSearchPlain.agda", "core proof and consumer": "../src/Search/Consumer.agda",
                   "certified client in the core": "main/MainSearchCertified.agda",
                   "separate proof": "SearchProof.agda", "client with evidence": "main/MainSearchWithEvidence.agda"}
        for what, path in checked.items():
            runs = [timed(["agda", path], fresh(root)) for _ in range(repeats)]
            show(f"check: {what}", [r[0] for r in runs], [r[1] for r in runs])
        for program in ("MainSearchPlain", "MainSearchCertified", "MainSearchWithEvidence"):
            clients = fresh(root)
            timed(["agda", f"main/{program}.agda"], clients)
            generate, build = [], []
            for _ in range(repeats):
                shutil.rmtree(root / "out", ignore_errors=True)
                compile_ = ["agda", "--compile", "--compile-dir=../out", f"main/{program}.agda"]
                generate.append(timed([*compile_, "--ghc-dont-call-ghc"], clients))
                build.append(timed(compile_, clients))
            show(f"generate Haskell: {program}", [r[0] for r in generate], [r[1] for r in generate])
            show(f"GHC and linking: {program}", [r[0] for r in build], [r[1] for r in build])
            sources = sorted((root / "out" / "MAlonzo").rglob("*.hs"))
            size = sum(s.stat().st_size for s in sources)
            print(f"{program}: {len(sources)} modules, {size} bytes of Haskell, "
                  f"{(root / 'out' / program).stat().st_size} bytes of program")
            print("  " + " ".join(str(s.relative_to(root / "out/MAlonzo/Code"))[:-3].replace("/", ".")
                                  for s in sources if "Code" in s.parts))
            for given in WORKLOADS:
                runs = [timed([f"../out/{program}"], clients, given + "\n") for _ in range(2 * repeats + 1)]
                show(f"run {given}: {program}", [r[0] for r in runs], [r[1] for r in runs])
            # Linked once more, so that the runtime answers; what was timed above is the program as a user would build it.
            timed([*compile_, "--ghc-flag=-rtsopts"], clients)
            for given in WORKLOADS:
                print(f"run {given}: {program}: {asked(f'../out/{program}', clients, given + chr(10))}", flush=True)


if __name__ == "__main__":
    main()
