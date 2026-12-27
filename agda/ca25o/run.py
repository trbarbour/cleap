#!/usr/bin/env python3
"""Step CA25O: a client that prepares nothing before its first answer is seen, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA25O.md). Run by hand; the study's check covers
agda/clients/CA25O and agda/test/refused/CA25O only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca25o/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run is step CA10F's, how its memory is read is CA13B's, and the ways of the two draws are listed by CA22N's account.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
b: Final = landed("ca13b")
f: Final = b.f
d: Final = landed("ca22n")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25o: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # g, a, A, o, O, e, E, T, 2 or 8
    query: str         # l, b, c or t
    more: str          # c, f or r
    p: int
    n: int
    j: int             # the client goes on only from first numbers up to this one
    demand: str = "s"  # 1, 2, s, l or v
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.more}{self.demand} {self.p} {self.n} {self.j} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA22N's lists the ways of the two draws from the declarations in the source. Here they are joined, and what goes on
# from a pair is counted. Nothing is searched. A way without an answer has a price as well.

Answer = tuple[int, int]


@cache
def account(query: str, more: str, p: int, n: int, j: int) -> tuple[str, list[list[Answer]]]:
    """The status, and the answers below each success of the first tree"""
    first, second = d.fields(query, p)
    below: list[list[Answer]] = []
    cut = False
    for way in first:
        after = d.joined(way, {})
        if len(after) > n:
            cut = True
            continue
        below.append([])
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            x, y, left = way[1], other[1], n - len(end)
            if left < 0:
                cut = True
            elif x <= j and more == "f" and y == p:
                below[-1].append((x + y, 0))
            elif x <= j and more == "r":
                below[-1].append((2 * x, 2 * y))         # the pair again, under its own decisions: no cost, one answer
            elif x <= j and more == "c":
                if left:
                    below[-1] += [(x + y, 0), (x + y, 1)]
                else:
                    cut = True
    return "cut" if cut else "exhausted", below


def events(engine: str, how: str, below: list[list[Answer]]) -> str:
    said, ready = "", False
    for place, answers in enumerate(below):
        said += ("?r" if ready else "") + "." * len(answers)
        ready = ready or (engine == "a" and place == 0) or bool(answers)
    return f"{said} {how}\n"


YES: Final = "lb"      # the queries whose fields share no draw


def expected(r: Request) -> str:
    how, below = account(r.query, r.more, r.p, r.n, r.j)
    if r.demand == "v":
        return events(r.engine, how, below) * r.times if r.engine in "aA" else "not a request\n"
    answers = [x for xs in below for x in xs]
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y in answers) + how + "\n") * r.times
        case "1" | "2":
            how, answers = "exhausted", answers[:int(r.demand)]
    return f"{how} {r.times * len(answers)} {r.times * sum(x for x, _ in answers)} {r.times * sum(y for _, y in answers)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca25o", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca25o"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "Olrl 1 2 1 1": "2,0 0,0 cut\n", "Ocrl 1 3 1 1": "2,2 2,0 0,2 0,0 0,0 exhausted\n",
    "Alcl 1 3 1 1": "1,0 1,1 0,0 0,1 cut\n", "Alfl 1 3 1 1": "2,0 1,0 exhausted\n", "Alfv 1 3 1 1": ".?r. exhausted\n", "alfv 1 3 1 1": ".?r. exhausted\n",
    "Alfv 1 3 0 1": ". exhausted\n", "alfv 1 3 0 1": "?r. exhausted\n", "Olfl 1 3 0 1": "1,0 exhausted\n", "Olf2 1 3 1 2": "exhausted 4 6 0\n", "Olf1 1 3 0 3": "exhausted 3 3 0\n",
    "Alfv 2 9 1 1": ".?r. exhausted\n", "alfv 2 9 1 1": "?r.?r. exhausted\n", "Alfv 2 9 0 1": ". exhausted\n", "alfv 2 9 0 1": "?r?r. exhausted\n", "Alfs 1 0 1 1": "cut 0 0 0\n", "Etfl 1 9 0 1": "exhausted\n", "Etfl 1 9 1 1": "2,0 exhausted\n",
    "Olfv 1 3 1 1": "not a request\n", "Oxfs 1 3 1 1": "not a request\n", "Olxs 1 3 1 1": "not a request\n", "xlfs 1 3 1 1": "not a request\n", "Olfx 1 3 1 1": "not a request\n", "Olfs 1 3 1": "not a request\n"}


ENGINES: Final = "gaAoOeET28"


def fits(engine: str, query: str) -> bool:
    """A record without a question is right only if the fields share no draw."""
    return engine not in "aA" or query in YES


def small() -> list[Request]:
    sizes = [(p, n) for p in range(4) for n in (0, 1, 2, 3, 4, 6, 9, 15)] + [(5, 5), (5, 8), (5, 30)]
    return [Request(e, q, m, p, n, j, demand, 2 if demand == "s" else 1) for p, n in sizes for q in "lbct" for m in "cfr" for j in range(p + 1) for e in ENGINES if fits(e, q)
            for demand in ("s12l" + ("v" if e in "aA" else ""))]


def wrong(program: Path, engines: str = ENGINES) -> list[str]:
    work = {r.text(): expected(r) for r in small() if r.engine in engines} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    found = wrong(program)
    if found:
        fail(f"{len(found)} differ, first {found[0]}")
    print(f"compared: {len({r.text() for r in small()} | set(BY_HAND))} requests, {len(BY_HAND)} of them with results written by hand; none differs", flush=True)


# Each replaces a line of a copy of the sources: the module, the line and what is put there. The proofs are taken out, since they
# would refuse most of these.
CLIENT: Final = "    waiting w (afresh δ u) (λ x → either (allow (made x)) δ u r x) (successes n [] δ t exhausted done) exhausted"
FAULTS: Final = (
    ("CA23R's order: only the first success is waited for", "Program", "engine 'A' t u k n = just λ δ → Delayed.apart (going-on k) always n δ t u\n", "engine 'A' t u k n = just λ δ → Delayed.apart (going-on k) (only 1) n δ t u\n"),
    ("the notes are made with a patience of one", "Program", "Delayed.noted (going-on k) always", "Delayed.noted (going-on k) (only 1)"),
    ("the client gets the caller's decisions only", "Program", "engine 'O' t u k n = just λ δ → Delayed.unknown (going-on k)", "engine 'O' t u k n = just λ δ → Delayed.unknown (λ m ε a b → going-on k m δ a b)"),
    ("the record is used whatever the check says", "Program", "engine 'O' t u k n = just λ δ → Delayed.unknown (going-on k) always one-check n δ t u", "engine 'O' t u k n = just λ δ → Delayed.apart (going-on k) always n δ t u"))


def fault(name: str, module: str, line: str, instead: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA25O" / f"{module}.agda"
        text = source.read_text()
        if text.count(line) != 1:
            fail(f"the place to change isn't there once: {line}")
        source.write_text(text.replace(line, instead))
        found = wrong(build(root), "AO")           # the other engines aren't changed
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def asking(engines: str, query: str, more: str, p: int, n: int, j: int, first: int, every: int) -> list[Request]:
    """The first answer and the first two, `first` times, and all answers, `every` times"""
    return [R(e, query, more, p, n, j, demand, times) for demand, times in (("1", first), ("2", first), ("s", every)) for e in engines]


CHECKS: Final = "gaAoOeET28"
PLAN: Final = [
    *asking(CHECKS, "l", "f", 40, 200, 40, 40, 4),       # the first success gives an answer, and each one gives one
    *asking(CHECKS, "l", "f", 40, 200, 39, 40, 4),       # the first one gives none
    *asking(CHECKS, "l", "f", 40, 200, 30, 10, 4),       # ten give none
    *asking(CHECKS, "l", "f", 40, 200, 0, 4, 4),         # only the last one does
    *asking(CHECKS, "l", "c", 40, 200, 39, 40, 1),       # many answers below each success
    *asking("goOeET28", "c", "c", 40, 200, 39, 40, 2)]   # a shared draw: the check says no
MEMORY: Final = [R(e, "l", "c", 40, 200, 39) for e in "gaAoO"]


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {r: expected(r) for r in PLAN}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = f.run(program, r.text())
                if sample is None or sample.output != wanted[r]:
                    fail(f"'{r.text()}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {wanted[r]!r}")
                if turn:
                    table.writerow([turn, r.text(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(PLAN)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text(), groups[r.text()]) for r in PLAN):
        print(f"{request} | {b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(program: Path) -> None:
    print("request | resident MiB, default flags | live MB, sampled | collections in that run")
    for r in MEMORY:
        resident, _ = b.peak(program, r.text(), expected(r))
        _, seen = b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        print(f"{r.text()} | {resident:.1f} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting calls in the compiled program

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",), "CA13I.Keys": ("known",), "CA23R.Streams": ("through", "successes"), "CA25O.Delay": ("waiting", "until")}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca25o" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [R(e, "l", "f", 12, 60, j, demand) for j in (12, 11, 0) for demand in "12s" for e in ENGINES]:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            ticks = {m: [int(x) for x in xs.split(",")] for m, xs in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())}
        print(f"{r.text()} | " + " | ".join(str(ticks[m][k] if m in ticks else 0) for (m, _), k in places.items()))


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["fault"]:
            with ThreadPoolExecutor(3) as pool:
                print("\n".join(pool.map(lambda x: fault(*x), FAULTS)))
            return
        case ["check" | "memory" | "count"] | ["measure", _, _]:
            pass
        case _:
            fail("check, measure <rounds> <raw.csv>, memory, count, fault or table <raw.csv>")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        if sys.argv[1] == "count":
            count(root)
            return
        program = build(root)
        match sys.argv[1:]:
            case ["check"]:
                check(program)
            case ["memory"]:
                memory(program)
            case ["measure", rounds, raw]:
                check(program)
                measure(program, int(rounds), Path(raw))


if __name__ == "__main__":
    main()
