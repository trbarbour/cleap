#!/usr/bin/env python3
"""Step CA11J: does every program that compares a strict search with a waiting one stay strict when the runtime's `join`
doesn't? (doc/trace/CA11J.md). Run by hand, 10 minutes; the study's check doesn't run it.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11j/frozen.py'

All the joins are equal by `refl` and print the same, so neither a type nor an answer can tell. What a program allocates
until it has the first answer can: a strict search has finished by then. Each program is compiled on a copy with the runtime's
`join` as it is and once more with one that waits, and asked for the first answer both times. A strict engine must allocate
the same. The engines `lr` and `tr` of CA11B use the runtime's own `join`, so they must change, or the test shows nothing.
Allocation is a property of the program and not of the machine, so the limits below aren't tuned to one.
Needs `agda` of the study's pin on the PATH.
"""
import importlib.util
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

OLD: Final = "join (outcome xs p) (outcome ys q) = outcome (xs ++ ys) (both p q)\n"
NEW: Final = "join a b = outcome (answers a ++ answers b) (both (status a) (status b))\n"

# Program: requests for the first answer with a strict engine, each beside the same with the waiting engine.
STRICT: Final[dict[str, dict[str, str]]] = {
    "ca10j": {"lst1 128 129": "lwt1 128 129", "tst1 128 129": "twt1 128 129"},
    "ca11b": {"ls f 1 t 128 129": "lw f 1 t 128 129", "ts f 1 t 128 129": "tw f 1 t 128 129"},
    "ca11c": {f"{s}st1 128 0 129": f"{s}wt1 128 0 129" for s in "ltc"},
    "ca11f": {"st1 128 129 1": "wt1 128 129 1"},
    "ca11j": {"==t1 128 129": "lwt1 128 129", "lst1 128 129": "lwt1 128 129", "tst1 128 129": "twt1 128 129",
              "cst1 128 129": "cwt1 128 129"},
    "ca11h": {f"{s}st1 60 60 60 120": f"{s}wt1 60 60 60 120" for s in "lt"},
    "ca12i": {f"{w}st1 128 129": f"{w}wt1 128 129" for w in "ipb"}}
RUNTIMES: Final = ("lr f 1 t 128 129", "tr f 1 t 128 129")      # of ca11b


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11j: {message}")


def first_answer(root: Path, out: str) -> dict[tuple[str, str], tuple[str, float]]:
    """What each program prints and allocates, by program and request."""
    seen: dict[tuple[str, str], tuple[str, float]] = {}
    for program, pairs in STRICT.items():
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / out / program}", "--ghc-flag=-rtsopts", "Main.agda"],
                              cwd=root / program, capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"{program} is not compiled: {done.stdout[-3000:]}{done.stderr}")
        for request in (*pairs.keys(), *pairs.values(), *(RUNTIMES if program == "ca11b" else ())):
            sample = f.run(root / out / program / "Main", request)
            if sample is None:
                fail(f"{program}, '{request}' was stopped by a limit")
            if sample.output.startswith(("not", "none")):
                fail(f"{program}, '{request}' prints {sample.output!r}, and not an answer")
            seen[program, request] = sample.output, sample.allocated
    return seen


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        f.copy(root)
        for part in STRICT:
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        runtime = root / "src" / "Kics" / "Runtime.agda"
        text = runtime.read_text()
        if text.count(OLD) != 1:
            fail("the runtime's join isn't the one that the test replaces")
        before = first_answer(root, "before")
        runtime.write_text(text.replace(OLD, NEW))
        after = first_answer(root, "after")
    wrong: list[str] = []
    print("program, request | MB allocated until the first answer: with the runtime's join as it is, and waiting")
    for key, (output, was) in before.items():
        same, now = after[key]
        print(f"{key[0]}, {key[1]} | {was:.2f} -> {now:.2f}")
        if output != same:
            wrong.append(f"{key}: another answer")
    for program, pairs in STRICT.items():
        for strict, waiting in pairs.items():
            was, now, less = before[program, strict][1], after[program, strict][1], before[program, waiting][1]
            if less > was / 2:
                wrong.append(f"{program}, '{strict}': the request can't tell a strict search from a waiting one")
            if abs(now - was) > was / 100:
                wrong.append(f"{program}, '{strict}': no longer strict")
    for request in RUNTIMES:
        if after["ca11b", request][1] > before["ca11b", request][1] / 2:
            wrong.append(f"ca11b, '{request}': the replacement isn't seen, so this shows nothing")
    if wrong:
        fail("; ".join(wrong))
    print(f"frozen: {sum(map(len, STRICT.values()))} strict engines are as strict as before; the {len(RUNTIMES)} that use the runtime's join are not")


if __name__ == "__main__":
    main()
