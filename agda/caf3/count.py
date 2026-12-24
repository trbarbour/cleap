#!/usr/bin/env python3
"""Step CAF3: what the class `support` is for, compiled and run. This is no part of the audit, and proves nothing about it.

    nix-shell agda/toolchain.nix --run 'python3 agda/caf3/count.py'

`CA10F.Program.totals` counts and adds the answers of a search, and brings both numbers to a value at each step with
`primForce`. Both compiled programs that use it are compared with sums that share no code with them: a few written by hand
here, the others found by step CA10F's filtering of a grid (agda/ca10f/run.py).

Then the demand is observed. GHC's coverage counts how often each function is entered. A request for the first answer must
never enter `totals`, for any engine, and a request for the sum must, once for each answer and once for the end. The second
half shows that the count sees what it is asked about.
"""
import importlib.util
import re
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

MODULE: Final = "MAlonzo.Code.CA10F.Program"
ENGINES: Final = ("ls", "lw", "ts", "tw")       # list or trie, strict or waiting join
# Member, n, fuel, then the status, how many answers there are and their sum. `t` gives the pairs y <= x <= n, `f` gives n
# down to 0. A draw from m costs one unit of fuel for each open choice: 1 for m, 2 for m - 1, up to m for both 1 and 0.
BY_HAND: Final[tuple[tuple[str, int, int, str], ...]] = (
    ("t", 0, 0, "exhausted 1 0"),               # (0,0)
    ("t", 2, 4, "exhausted 6 12"),              # (2,2) (2,1) (2,0) (1,1) (1,0) (0,0)
    ("t", 2, 0, "cut 0 0"),                     # no answer at all: the empty result
    ("t", 2, 2, "cut 2 4"),                     # (2,2) costs 2, (0,0) costs 2, the others 3 or 4
    ("f", 3, 3, "exhausted 4 6"),               # 3 2 1 0
    ("f", 3, 1, "cut 1 3"),                     # 3
    ("f", 100, 100, "exhausted 101 5050"),
)


def fail(message: str) -> NoReturn:
    sys.exit(f"caf3 count: {message}")


def build(root: Path, step: str) -> Path:
    out = root / f"out-{step}"
    command = ["agda", "--compile", f"--compile-dir={out}", "--ghc-flag=-fhpc", "--ghc-flag=-hpcdir", f"--ghc-flag={out / 'mix'}", "Main.agda"]
    done = subprocess.run(command, cwd=root / step, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{step} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return out / "Main"


def boxes(program: Path) -> list[int]:
    """Where the functions compiled from `totals` stand in the counts of its module."""
    mixes = list((program.parent / "mix").rglob(f"{MODULE}.mix"))
    if len(mixes) != 1:
        fail(f"{len(mixes)} descriptions of {MODULE}")
    entries = re.findall(r'\(\d+:\d+-\d+:\d+,(ExpBox \w+|TopLevelBox \[[^]]*\]|LocalBox \[[^]]*\]|BinBox \w+ \w+)\)', mixes[0].read_text())
    found = [k for k, entry in enumerate(entries) if re.fullmatch(r'TopLevelBox \["du?_totals_\d+"\]', entry)]
    if not found:
        fail("no function compiled from `totals` is described")
    return found


def ask(program: Path, request: str) -> tuple[str, int]:
    """What is printed, and how often `totals` was entered."""
    with tempfile.TemporaryDirectory() as name:
        done = subprocess.run([str(program)], input=request + "\n", cwd=name, capture_output=True, text=True, timeout=60)
        if done.returncode != 0:
            fail(f"'{request}' ends with {done.returncode}: {done.stderr}")
        tix = (Path(name) / "Main.tix").read_text()
    counts = re.findall(rf'TixModule "{re.escape(MODULE)}" \d+ (\d+) \[([\d,]*)\]', tix)
    if len(counts) != 1:
        fail(f"{len(counts)} counts for {MODULE}")
    entered = [int(x) for x in counts[0][1].split(",")]
    if len(entered) != int(counts[0][0]):
        fail("the counts aren't whole")
    return done.stdout, sum(entered[k] for k in boxes(program))


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        f.copy(root)
        f.shutil.copytree(HERE / "ca10j", root / "ca10j", ignore=f.shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        plain, joined = build(root, "ca10f"), build(root, "ca10j")
        by_grid = [(m, n, fuel, f.totals(*f.predicted(m, n, fuel)).strip()) for m in "tfsmiu" for n in range(4) for fuel in range(f.enough(m, n) + 2)]
        for member, n, fuel, want in BY_HAND:
            if f.totals(*f.predicted(member, n, fuel)).strip() != want:
                fail(f"the two accounts differ at {member} {n} {fuel}")
        summed = 0
        for member, n, fuel, want in (*BY_HAND, *by_grid):
            answers = int(want.split()[1])
            requests = [(plain, f"{member} v {n} {fuel}")] + [(joined, f"{e}{member}v {n} {fuel}") for e in (ENGINES if (member, n, fuel, want) in BY_HAND else ENGINES[:1])]
            for program, request in requests:
                printed, entered = ask(program, request)
                if printed != want + "\n":
                    fail(f"'{request}' prints {printed!r}; expected {want!r}")
                if entered != answers + 1:
                    fail(f"'{request}' enters `totals` {entered} times for {answers} answers")
                summed += 1
        print(f"sums: {summed} requests print the expected status, count and sum, and enter `totals` once for each answer and once for the end")
        for member, n, fuel, want in BY_HAND:
            print(f"  {member} {n} {fuel}: {want}")
        first = 0
        for member, n, fuel, _ in BY_HAND:
            _, found = f.predicted(member, n, fuel)
            want = f.rendered("", found[:1]).strip() if found else "none"
            for engine in ENGINES:
                request = f"{engine}{member}1 {n} {fuel}"
                printed, entered = ask(joined, request)
                if printed != want + "\n":
                    fail(f"'{request}' prints {printed!r}; expected {want!r}")
                if entered:
                    fail(f"'{request}' enters `totals` {entered} times")
                first += 1
        print(f"first answers: {first} requests print the expected first answer, or none, and never enter `totals`")


if __name__ == "__main__":
    main()
