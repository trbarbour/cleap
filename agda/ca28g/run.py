#!/usr/bin/env python3
"""Step CA28G: one recursive result for each power of two, in the compiled program and in Agda's checker. The printed numbers
are compared with Python's, and the additions and times of both powers are measured (doc/reports/REPORT-CA28G.md).
Run by hand; the study's check covers agda/clients/CA28G and agda/test/refused/CA28G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py check'     compare, count and read the generated code, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py record'    the same, but write agda/ca28g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py compiled'  write agda/ca28g/compiled.txt and .csv: times of the program; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28g/run.py checker'   write agda/ca28g/checker.txt and .csv: times of Agda's checker; the same

The checker's files are made in a temporary directory, so the large numbers in them are never kept. Each run of the checker or
the program has a time limit. The reader of GHC's counts is that of agda/ca23f/run.py. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import importlib.util
import csv
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca28g"
ROUNDS: Final = 7
LIMIT: Final = 10.0                         # seconds for one run
MALFORMED: Final = ("o", "o 1 2", "q 3", "7", "t x")

spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert spec and spec.loader
earlier = importlib.util.module_from_spec(spec)
sys.modules["ca23f_run"] = earlier
spec.loader.exec_module(earlier)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28g: {message}")


def build(root: Path, counting: bool):
    copied(root)
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc" if counting else "--ghc-flag=-rtsopts", "Main.agda"],
                          cwd=root / "ca28g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca28g" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def expected(letter: str, n: int) -> int:
    return {"o": 2 ** n, "t": 2 ** n, "n": 2 ** n, "m": 2 ** n, "c": 2 ** n, "d": 2 ** n, "e": 2, "f": 2, "z": 0}[letter]


def compared(program) -> list[str]:
    asked = [("o", n) for n in (*range(65), 100, 1000, 4096)] + [(e, n) for e in "td" for n in range(17)] + [("n", 4096)] + [(e, n) for e in "cefmnz" for n in (*range(33), 64)]
    for (letter, n), got in zip(asked, program.ask([f"{e} {n}" for e, n in asked]), strict=True):
        if got != str(expected(letter, n)):
            fail(f"{letter} {n}: {got}")
    if [line for line in program.ask(list(MALFORMED)) if line != "not a request"]:
        fail("a malformed request is answered")
    return [f"compared with Python's powers: {len(asked)} requests, exponents to 4096 with one call and to 16 with two; {len(MALFORMED)} malformed requests refused"]


def counted(program) -> list[str]:
    lines = ["calls in the compiled program, by GHC's own counting", "request | calls of power-of | of twice^ (n, m) | of the power with two calls (t, d, f)"]
    cases = [(e, n) for e in "ot" for n in (0, 1, 8, 16)] + [("o", 64), ("o", 4096), ("n", 16), ("n", 4096), ("m", 16), ("m", 64), ("c", 16), ("d", 16), ("c", 64), ("e", 64), ("f", 64), ("z", 64)]
    for letter, n in cases:
        answer, counts = program.work(f"{letter} {n}")
        if answer != str(expected(letter, n)):
            fail(f"{letter} {n}: {answer}")
        seen = tuple(program.functions(counts, module)[name] for module, name in (("CA27F.Union", "power'45'of"), ("CA15B.Count", "twice'94'"), ("CA28G.Before", "two'45'calls'94'")))
        classes = {"e": 1, "f": 1, "z": None}.get(letter, n)
        want = (0, 0, 0) if classes is None else (classes + 1, 0, 0) if letter in "oce" else (0, classes + 1, 0) if letter in "mn" else (0, 0, 2 ** (classes + 1) - 1)
        if seen != want:
            fail(f"{letter} {n}: calls {seen}; expected {want}")
        lines.append(f"{letter} {n} | " + " | ".join(map(str, seen)))
    return lines


def body(root: Path, module: str, name: str) -> str:
    text = (root / "out" / "MAlonzo" / "Code" / Path(*module.split("."))).with_suffix(".hs").read_text()
    found = re.search(rf"^(d_{re.escape(name)}_\d+) ::.*?(?=^-- |\Z)", text, re.S | re.M)
    if not found:
        fail(f"{module} has no {name}")
    return found[0]


def generated(root: Path) -> list[str]:
    """How often each function names itself in the code that Agda gives to GHC, after its type and left side"""
    lines = ["the Haskell code that Agda generates, without the numbers of the names and most of the coercions"]
    for module, name, want in (("CA27F.Union", "power'45'of", 1), ("CA15B.Count", "twice'94'", 1), ("CA28G.Before", "two'45'calls'94'", 2)):
        code = body(root, module, name)
        own = code.split(" ", 1)[0]
        if (calls := code.count(own) - 2) != want:
            fail(f"{name} calls itself {calls} times")
        lines += [f"{module}: {want} recursive call{'s' if want > 1 else ''}", *("  " + re.sub(r"_\d+", "", line.replace("coe ", "")).rstrip() for line in code.splitlines() if line.strip())]
    return lines


# ---------------------------------------------------------------------------------------------------------------------

def compiled(program) -> tuple[list[str], list[tuple[str, int, int, float]]]:
    cases = [("o", n) for n in (0, 16, 20, 24, 1024, 4096)] + [("t", n) for n in (0, 16, 20, 24)] + [("c", 16), ("c", 20), ("c", 24), ("c", 64), ("m", 24), ("m", 64), ("n", 24), ("n", 4096), ("d", 16), ("d", 20), ("d", 24), ("e", 64), ("f", 64)]
    raw: list[tuple[str, int, int, float]] = []
    for number in range(-1, ROUNDS):
        for letter, n in random.Random(number).sample(cases, len(cases)):
            begin = time.perf_counter()
            done = subprocess.run([str(program.path)], input=f"{letter} {n}", capture_output=True, text=True, check=True, timeout=LIMIT)
            taken = 1000 * (time.perf_counter() - begin)
            if done.stdout.strip() != str(expected(letter, n)):
                fail(f"{letter} {n}: {done.stdout}")
            if number >= 0:
                raw.append((letter, n, number, taken))
    lines = [f"compiled: milliseconds for one request in a new process, median (least to most) of {ROUNDS} rounds after a warm-up, the order mixed in each round",
             "request | time | allocated | live"]
    for letter, n in cases:
        times = [t for e, m, _, t in raw if (e, m) == (letter, n)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input=f"{letter} {n}", capture_output=True, text=True, check=True, timeout=LIMIT)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{letter} {n} | {shown(times)} | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
    try:
        subprocess.run([str(program.path)], input="d 64", capture_output=True, text=True, timeout=LIMIT)
        fail("the count with two calls ends for 64 names")
    except subprocess.TimeoutExpired:
        lines.append(f"d 64 | stopped after {LIMIT:.0f} s | |")
    return lines, raw


def shown(times: list[float]) -> str:
    return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f})"


TERMS: Final = {"o": "power-of {}", "t": "two-calls^ {}", "n": "twice^ {}", "m": "most-tuples 0 {0} {0} (oldest-first {0}) []", "c": "most-tuples-once 0 {0} {0} (oldest-first {0}) []", "d": "most-tuples-before 0 {0} {0} (oldest-first {0}) []"}


def question(letter: str, n: int) -> str:
    return "\n".join(["{-# OPTIONS --safe --cubical-compatible #-}", "module Question where", "open import Kics.Base", "open import CA15B.Count using (twice^)",
                      "open import CA24K.Classes using (most-tuples)", "open import CA24K.Controls using (oldest-first)", "open import CA28G.Before", "open import CA28G.Once",
                      f"answer : {TERMS[letter].format(n)} ≡ {expected(letter, n)}", "answer = refl", ""])


def checker(root: Path) -> tuple[list[str], list[tuple[str, int, int, float]]]:
    """The time to accept one equation, with everything that it imports already checked"""
    cases = [("o", n) for n in (0, 12, 16, 18, 1024, 4096)] + [("t", n) for n in (12, 16, 18)] + [("c", 12), ("c", 16), ("c", 64), ("m", 64), ("n", 4096), ("d", 12), ("d", 16)]
    place = root / "ca28g" / "Question.agda"

    def ask(letter: str, n: int) -> float | None:
        place.write_text(question(letter, n))
        begin = time.perf_counter()
        try:
            done = subprocess.run(["agda", "-v0", "Question.agda"], cwd=place.parent, capture_output=True, text=True, timeout=LIMIT)
        except subprocess.TimeoutExpired:
            return None
        if done.returncode != 0:
            fail(f"the checker refuses {letter} {n}: {done.stdout[:400]}")
        return 1000 * (time.perf_counter() - begin)

    place.write_text(question("o", 0))
    if subprocess.run(["agda", "Question.agda"], cwd=place.parent, capture_output=True).returncode != 0:
        fail("the checker's file is refused")
    place.write_text(question("o", 3).replace("≡ 8", "≡ 9"))
    if "UnequalTerms" not in subprocess.run(["agda", "Question.agda"], cwd=place.parent, capture_output=True, text=True).stdout:
        fail("the checker accepts a wrong number")
    raw: list[tuple[str, int, int, float]] = []
    for number in range(-1, ROUNDS):
        for letter, n in random.Random(number).sample(cases, len(cases)):
            if (taken := ask(letter, n)) is None:
                fail(f"the checker needs more than {LIMIT} s for {letter} {n}")
            if number >= 0:
                raw.append((letter, n, number, taken))
    lines = [f"checker: milliseconds for `agda` to accept one equation with its number, everything imported being checked before; median (least to most) of {ROUNDS} rounds after a warm-up",
             "term | time", *(f"{e} {n} | {shown([t for x, m, _, t in raw if (x, m) == (e, n)])}" for e, n in cases)]
    for letter, n in (("t", 30), ("d", 30)):
        if ask(letter, n) is not None:
            fail(f"the checker ends for {letter} {n}")
        lines.append(f"{letter} {n} | stopped after {LIMIT:.0f} s")
    return lines, raw


def copied(root: Path) -> None:
    for part in ("src", "clients", "ca28g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "compiled" | "checker" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        if command in ("compiled", "checker"):
            if command == "compiled":
                program = build(root, False)
                load = os.getloadavg()[0]
                lines, raw = compiled(program)
            else:
                copied(root)
                load = os.getloadavg()[0]
                lines, raw = checker(root)
            text = "\n".join([f"processors {os.cpu_count()}, load before {load:.2f}", *lines]) + "\n"
            (STUDY / f"{command}.txt").write_text(text)
            with (STUDY / f"{command}.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("request", "number", "round", "milliseconds"), *raw])
            print(text, end="")
            return
        program = build(root, True)
        report = "\n".join([*compared(program), *counted(program), *generated(root)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
