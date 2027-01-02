#!/usr/bin/env python3
"""Step CA38O: a check of the input before any number is made of it, compiled (doc/reports/REPORT-CA38O.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38o/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38o/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The model splits a line with Python's `split` and asks Python's integers whether a numeral is 10^D or more. It has no count of digits, and no
notion of zeros in front. What CA37O's client says to a line comes from the model of ca37o/run.py.

1. Drawn lines, right and wrong, with drawn limits: the verdict is the model's. Each line that is fine gets the same answer as without a check.
2. Requests for CA37O's client: with limits that are just enough the answer is the expected one, also with zeros in front of the numerals.
   With one character or one digit less it is refused.
3. Very long zeros, a huge numeral that nothing reads, and a very long line.
4. No proof is compiled in. GHC counts the characters that the check looks at, the digits that are turned into numbers, and the policy's steps.
5. Time, allocation and live data, beside the same client without a check. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import contextlib
import csv
import importlib.util
import io
import random
import re
import shutil
import statistics
import sys
import tempfile
from collections import Counter
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


z: Final = loaded("ca37o")
a, b, l, m = z.a, z.b, z.l, z.m
sys.set_int_max_str_digits(0)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38o: {message}")


def verdict(longest: int, most: int, line: str) -> str:
    numerals = line.split(" ")[1:]
    if len(line) > longest:
        return "too long"
    if not all(re.fullmatch("[0-9]+", w) for w in numerals):
        return "malformed"
    return "too many digits" if any(int(w) >= 10**most for w in numerals) else "fine"


def asked(task: str, longest: int, most: int, line: str) -> str:
    return f"{task} {longest} {most}\n{line}"


def limits(line: str) -> tuple[int, int]:
    """The smallest that this line needs"""
    return len(line), max((len(w.lstrip("0")) for w in line.split(" ")[1:]), default=0)


# 1 ------------------------------------------------------------------------------------------------------------------------------

def verdicts(program: Path) -> None:
    rng, work, seen = random.Random(127), dict[str, str](), Counter[str]()
    for _ in range(60000):
        words = ["".join(rng.choices("0000123456789" if rng.random() < 0.93 else "0 9x-+/:é٣\t", k=rng.choice((0, 1, 1, 2, 3, 5, 9)) if rng.random() < 0.1 else rng.randrange(1, 7))) for _ in range(rng.randrange(5))]
        line = " ".join([rng.choice(("e", "", "ag", "x9é")), *words])
        longest, most = max(0, len(line) + rng.choice((-3, -1, 0, 0, 1, 50))), max(0, limits(line)[1] + rng.choice((-2, -1, 0, 0, 1, 9)))
        want = verdict(longest, most, line)
        work[asked("v", longest, most, line)] = want + "\n"
        seen[want] += 1
        if want == "fine":
            seen["fine with zeros in front"] += " 0" in line and most < max(map(len, line.split(" ")[1:]), default=0)
        if want == "too many digits" and verdict(longest, most + 1, line) == "fine":
            seen["one digit more would do"] += 1
        if want == "too long" and verdict(10**6, 10**3, line) == "malformed":
            seen["too long, and also malformed"] += 1
        if want == "malformed" and any(re.fullmatch("[0-9]+", w) and int(w) >= 10**most for w in line.split(" ")[1:]):
            seen["malformed, and a numeral is too large, too"] += 1
    a.run(program, list(work.items()))
    if min(seen.values()) < 200:
        fail(f"some case is rare: {seen}")
    for header in ("g 9", "g 9 x", "g 1000000 9", "g 9 1000000", "h 9 9", "g  9 9", "", "gg 9 9", "g 9 9 9", "g 00000000000000009 9"):
        if (got := m.sampled(program, f"{header}\ne 1").output) != "no limits\n":
            fail(f"{header!r}: {got!r}")
    print(f"verdicts: {len(work)} lines, each as the model says; {dict(sorted(seen.items()))}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def requests(before: Path) -> list[tuple[str, str]]:
    """Of CA37O's own comparison, with what its model expects"""
    kept, real = list[tuple[str, str]](), a.run
    a.run = lambda _, work: kept.extend(work)
    try:
        with contextlib.redirect_stdout(io.StringIO()):         # it would say that its comparison was made
            z.programs(before)
            z.compared(before)
    finally:
        a.run = real
    return kept


def padded(rng: random.Random, line: str) -> str:
    task, *numerals = line.split(" ")
    return " ".join([task, *("0" * rng.choice((0, 0, 0, 1, 3, 20)) + w for w in numerals)])


def clients(program: Path, before: Path) -> None:
    rng, work, seen = random.Random(131), list[tuple[str, str]](), Counter[str]()
    for line, want in random.Random(137).sample(requests(before), 20000):
        longest, most = limits(line)
        zeros = padded(rng, line)
        work += [(asked("g", longest, most, line), want), (asked("g", len(zeros), most, zeros), want), (f"n\n{line}", want),
                 (asked("g", longest - 1, most, line), "too long\n"), (asked("g", longest, most - 1, line), "too many digits\n")]
        seen[want.split()[0] if want.startswith(("too", "undecided")) else "too large, in a reader" if "too large" in want else "undecided, in a reader" if "undecided" in want else "other"] += 1
    a.run(program, work)
    if min(seen.values()) < 100:
        fail(f"some case is rare: {seen}")
    print(f"requests: {len(work)} for 20,000 lines of CA37O's comparison. With limits that are just enough, with zeros in front and without a check all answers are "
          f"the expected ones, and one less is refused; {dict(sorted(seen.items()))}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def policy(numeral: str, largest: int = 9) -> str:
    """Grants the numeral, in one step"""
    return f"e 9 9 9 9 0 1 {largest} 2 0 {numeral} 0"


def unused(numeral: str) -> str:
    """Grants the rows that are left, which are 9. The numeral is behind that, and nothing reads it."""
    return f"e 9 9 9 9 0 1 9 2 1 1 2 0 {numeral} 0"


def extremes(program: Path) -> None:
    zeros, huge = "0" * 500000 + "9", "9" * 100000
    for name, request, want in (
            ("500,000 zeros and a 9, one digit allowed", asked("g", 999999, 1, policy(zeros)), "9 0 1+0"),
            ("the same, and 500,000 characters allowed", asked("g", 500000, 1, policy(zeros)), "too long"),
            ("100,000 digits that nothing reads, 99,999 allowed", asked("g", 999999, 99999, unused(huge)), "too many digits"),
            ("the same, 100,000 allowed", asked("g", 999999, 100000, unused(huge)), "9 0 1+0"),
            ("the same without a check", f"n\n{unused(huge)}", "9 0 1+0"),
            ("100,000 digits that are read, 100,000 allowed", asked("g", 999999, 100000, policy(huge)), "too large 0 1+0"),
            ("100,000 digits for the steps, 20 allowed", asked("g", 999999, 20, f"e 9 9 9 9 0 {huge} 9 2 1 1 0"), "too many digits"),
            ("100,000 digits for the largest number, 20 allowed", asked("g", 999999, 20, f"e 9 9 9 9 0 1 {huge} 2 1 1 0"), "too many digits"),
            ("the same, and an x at the end", asked("g", 999999, 20, f"e 9 9 9 9 0 1 {huge} 2 1 1 0x"), "malformed"),
            ("5,000,000 characters, 200 allowed", asked("g", 200, 20, "e " + "1" * 5000000), "too long")):
        if (got := m.sampled(program, request).output) != want + "\n":
            fail(f"{name}: {got!r}; expected {want!r}")
        print(f"  {name}: {want}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("line; longest, most | answer | characters looked at, digits made into numbers, steps of the policy, as GHC counted")
    small, ninety = policy("9"), policy("0" * 80 + "9" * 10)
    for name, longest, most, line, answer, converted, steps in (
            ("fine", 99, 2, small, "9 0 1+0", True, 1),
            ("ten digits, 80 zeros in front", 200, 10, ninety, "too large 0 1+0", True, 1),
            ("the same, nine allowed", 200, 9, ninety, "too many digits", False, 0),
            ("the same, 50 characters allowed", 50, 10, ninety, "too long", False, 0),
            ("the same with an x at the end", 200, 10, ninety + "x", "malformed", False, 0),
            ("nothing reads the ten digits", 200, 10, unused("9" * 10), "9 0 1+0", True, 1)):
        text, count = l.entered(program, asked("g", longest, most, line))
        header = asked("g", longest, most, "").rstrip("\n")
        digits_of = lambda text: sum(len(w) for w in text.split(" ")[1:])
        want = (len(header) + min(len(line), longest), digits_of(header) + converted * digits_of(line), steps)
        got = (count("step", r"CA38O\.Check"), count("digits", "Asking"), count("exec", r"CA37O\.Bounded"))
        if text != answer + "\n" or got != want:
            fail(f"{name}: {text!r} and {got}; expected {answer!r} and {want}")
        print(f"{name}; {longest}, {most} | {answer} | {got[0] - len(header)}, {got[1] - digits_of(header)}, {got[2]}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    work = dict[tuple[str, str], str]()
    def add(name: str, line: str, *ways: tuple[str, int, int]) -> None:
        work[name, "no check"] = f"n\n{line}"
        for way, longest, most in ways:
            work[name, way] = asked("v" if way == "verdict only" else "g", longest, most, line)
    L = 999999
    add("2,000 pages of 10 rows", z.READS["2,000 of 10, granted at once"].text("n"), ("200 characters, 20 digits", 200, 20))
    for n in (1000, 4000, 16000):
        add(f"a numeral of {n:,} digits", policy("7" * n), ("20 digits", L, 20), (f"{n:,} digits", L, n), ("verdict only", L, n))
    add("100,000 digits that nothing reads", unused("7" * 100000), ("20 digits", L, 20))
    add("100,000 zeros and a 9", policy("0" * 100000 + "9"), ("1 digit", L, 1), ("verdict only", L, 1))
    add("5,000,000 characters", policy("7" * 5000000), ("200 characters, 20 digits", 200, 20))
    del work["5,000,000 characters", "no check"]                # it would take long, and say nothing new
    for each in (16, 1000, 16000, 64000):                       # always as many digits: what a limit for a single numeral does
        n = 64000 // each
        line = f"e 9 9 9 9 0 {n + 1} {'9' * each} " + " ".join([f"1 0 0 {'7' * each} 1 0 0"] * n) + " 2 0 1 0"         # x is each of them, and then it grants 1
        add(f"64,000 digits in numerals of {each:,}, all used", line, (f"{each:,} digits", L, each), ("verdict only", L, each))
    times: dict[tuple[str, str], list[float]] = {key: [] for key in work}
    allocated, outputs, rows = dict[tuple[str, str], float](), dict[tuple[str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(work)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, work[key])
            if outputs.setdefault(key, sample.output) != sample.output:
                fail(f"{key}: prints {sample.output!r}")
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for (name, way), text in outputs.items():
        if way not in ("no check", "verdict only") and text not in ("too long\n", "too many digits\n") and text != outputs[name, "no check"]:
            fail(f"{name}: {text!r}, and without a check {outputs[name, 'no check']!r}")
    start = [1000 * m.sampled(program, "n\nx").elapsed for _ in range(ROUNDS)]
    shown = [f"the start of a process takes {statistics.median(start):.1f} ms ({min(start):.1f} to {max(start):.1f})", "line | way | answer | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, work[key], b.FREQUENT).live
        shown.append(f"{key[0]} | {key[1]} | {outputs[key].strip()} | {statistics.median(t):.1f} ({min(t):.1f} to {max(t):.1f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("line", "way", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA38O/Right", "CA38O/Means", "CA38O/Controls", "CA38O/Lines", *z.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca37o", "ca38o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca38o", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        verdicts(program)
        clients(program, b.build(root, "ca37o", "before"))
        print("extremes:")
        extremes(program)
        counts(b.build(root, "ca38o", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
