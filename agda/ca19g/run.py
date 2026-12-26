#!/usr/bin/env python3
"""Step CA19G: CA18B's payment search with an index of its keys and with kept ranges, compiled, compared and measured
(doc/reports/REPORT-CA19G.md). Run by hand; the study's check covers agda/clients/CA19G and agda/test/refused/CA19G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19g/run.py check'                 every answer and status, all six searches
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19g/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19g/run.py memory'                live megabytes, with a small nursery; not timed
    python3 agda/ca19g/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected answers and statuses are those of step CA11H's account, which solves the equation and prices each path. How a
program is run, and what is read of it, is step CA10F's.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
h: Final = landed("ca11h")
ENGINES: Final = {"r": "reference", "o": "CA18B as landed", "p": "today's discovery", "i": "index", "s": "kept ranges", "b": "both"}
PLENTY: Final = 10 ** 6              # a budget that no check spends


def fail(message: str) -> NoReturn:
    sys.exit(f"ca19g: {message}")


@dataclass(frozen=True)
class Case:
    name: str
    t: int
    b: int
    c: int
    fuel: int

    def text(self, engine: str, demand: str, budget: int = PLENTY) -> str:
        return f"{engine}{demand} {self.t} {self.b} {self.c} {budget} {self.fuel}"

    def expected(self, demand: str) -> str:
        status, found = h.predicted("t", self.t, self.b, self.c, self.fuel)
        if demand == "l":
            return "".join(f"{x},{y} " for x, y in found) + status + "\n"
        return f"{len(found)} {sum(x + y for x, y in found)} " + ("" if demand == "a" else status) + "\n"


CASES: Final = [
    Case("many ways", 120, 120, 60, 180), Case("one way", 240, 120, 60, 180), Case("no way", 241, 120, 60, 180),
    Case("many ways, cut", 120, 120, 60, 90), Case("no way, cut", 241, 120, 60, 90),
    Case("small", 4, 4, 2, 6), Case("weak guard", 120, 120, 1, 121), Case("construction and root hint", 120, 120, 60, 0),
]


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca19g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca19g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# ---------------------------------------------------------------------------------------------------------------------

def check(program: Path) -> None:
    small = [Case("", t, b, c, fuel) for b in range(4) for c in range(3) for t in range(b + 2 * c + 2) for fuel in range(b + c + 2)]
    work = [(x.text(e, "l", budget), x.expected("l")) for x in small for e in ENGINES for budget in ((PLENTY,) if e == "r" else (0, 1, PLENTY))]
    work += [(x.text(e, "l"), x.expected("l")) for x in CASES for e in ENGINES]
    work += [("bx 1 1 1 1 1", "not a request\n"), ("zl 1 1 1 1 1", "not a request\n"), ("bl 1 1 1 1", "not a request\n")]

    def differs(item: tuple[str, str]) -> str | None:
        sample = h.run(program, item[0])
        return None if sample and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(differs, work) if bad]
    print(f"compared: {len(work)} requests, {len(small)} small payments and {len(CASES)} measured ones, each with every search; {len(found)} differ", flush=True)
    if found:
        fail("\n".join(found[:5]))


JOBS: Final = [(x, e, d) for x in CASES for d in "av" for e in ENGINES]


def machine() -> str:
    return next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")


def measure(program: Path, samples: int, raw: Path) -> None:
    stopped: set[str] = set()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for x, e, d in JOBS if turn % 2 else reversed(JOBS):
                sample = h.run(program, x.text(e, d))
                if sample is None:
                    stopped.add(x.text(e, d))
                elif sample.output != x.expected(d):
                    fail(f"'{x.text(e, d)}' prints {sample.output[:200]!r}")
                elif turn:
                    table.writerow([turn, x.text(e, d), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}"])
    print(f"measured on {machine()}: {len(JOBS)} requests, one warm-up and {samples} rounds, every output compared; stopped: {', '.join(sorted(stopped)) or 'none'}")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    for d, what in (("a", "the answers alone"), ("v", "the answers and the settled status")):
        for figure in ("elapsed ms, median (range)", "allocated MB, median"):
            print(f"{what}: {figure}\npayment t b c fuel | " + " | ".join(ENGINES.values()))
            for x in CASES:
                cells = []
                for e in ENGINES:
                    rows = groups.get(x.text(e, d), [])
                    times = [1000 * float(row["elapsed s"]) for row in rows]
                    cells.append("stopped" if not rows else f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f})" if figure.startswith("elapsed")
                                 else f"{statistics.median(float(row['allocated MB']) for row in rows):.1f}")
                print(f"{x.name}: {x.t} {x.b} {x.c} {x.fuel} | " + " | ".join(cells))


def memory(program: Path) -> None:
    """The most that a major collection found in use. Every collection is a major one. They come after each megabyte of
    allocation in the runs that allocate hundreds of them, and after each 64 kB in the others."""
    def live(job: tuple[Case, str, str]) -> str:
        x, e, d = job
        long = x.c == 60 and x.fuel > 0 and (x.t == 120 or e == "r")
        sample = h.run(program, x.text(e, d), ("-G1", "-A1m" if long else "-A64k"))
        if sample is not None and sample.output != x.expected(d):
            fail(f"'{x.text(e, d)}' prints {sample.output[:200]!r}")
        return "stopped" if sample is None else f"{sample.live:.2f}"
    with ThreadPoolExecutor(4) as pool:                  # nothing is timed here
        found = dict(zip(JOBS, pool.map(live, JOBS)))
    print("live MB, the most that any collection found: answers alone / with the settled status\npayment t b c fuel | " + " | ".join(ENGINES.values()))
    for x in CASES:
        print(f"{x.name}: {x.t} {x.b} {x.c} {x.fuel} | " + " | ".join(f"{found[x, e, 'a']} / {found[x, e, 'v']}" for e in ENGINES))


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" as mode]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as mode, number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        if mode == "memory":
            memory(program)
            return
        check(program)
        if samples:
            measure(program, samples, raw)


if __name__ == "__main__":
    main()
