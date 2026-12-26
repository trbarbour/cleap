#!/usr/bin/env python3
"""Step CA23R: a product of two draws with a third search below every pair, compiled, checked against an account that shares no
code with the program, and measured (doc/reports/REPORT-CA23R.md). Run by hand; the study's check covers
agda/clients/CA23R and agda/test/refused/CA23R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py check'                 every engine, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py count'                 calls in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py fault'                 wrong programs; the check must see them
    python3 agda/ca23r/run.py table <raw.csv>                                            the summary, from the raw samples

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
    sys.exit(f"ca23r: {message}")


@dataclass(frozen=True)
class Request:
    engine: str        # f, g, p, s, o, e, O, E or T
    query: str         # l, b, c, t, o or u
    more: str          # c or d
    p: int
    n: int
    before: str = "n"  # n, 0 or 1
    demand: str = "s"  # s, l, 1, h or t
    times: int = 1

    def text(self) -> str:
        return f"{self.engine}{self.query}{self.more}{self.before}{self.demand} {self.p} {self.n} {self.times}"


# ---------------------------------------------------------------------------------------------------------------------
# The account. CA22N's lists the ways of the two draws from the declarations in the source. Here they are joined, the third draw's
# ways are joined to them, and what a way costs is counted. Nothing is searched. A way without an answer has a price as well.

Pair = tuple[int, int, int, str]


@cache
def account(query: str, more: str, p: int, n: int, before: str) -> tuple[str, list[Pair], str, list[tuple[int, int]]]:
    """The status of the pair alone, the pairs with their spare fuel and decisions, the status of the whole and its answers"""
    first, second = d.fields(query, p)
    past = {} if before == "n" or not first[0][0] else {first[0][0][0][0]: before == "1"}
    pairs: list[Pair] = []
    answers: list[tuple[int, int]] = []
    cut = whole = False
    for way in first:
        after = d.joined(way, past)
        if after is None:
            continue
        for other in second:
            end = d.joined(other, after)
            if end is None:
                continue
            left = n - (len(end) - len(past))
            if left < 0:
                # The way ends before the pair does, so a third search isn't reached.
                cut = whole = True
                continue
            pairs.append((way[1], other[1], left, "".join(str(int(bit)) for bit in reversed(list(end.values())[len(past):]))))
            total = way[1] + other[1]
            match more, total:
                case "c", _:
                    third = [(1, 0), (1, 1)]
                case "d", 0:
                    third = []
                case _:
                    third = [(len(steps), v) for steps, v in d.draw(total - 1, "third")]
            for cost, v in third:
                if cost > left:
                    whole = True
                else:
                    answers.append((total, v))
    return "cut" if cut else "exhausted", pairs, "cut" if whole else "exhausted", answers


YES: Final = "lbo"      # the queries whose fields share no draw


def expected(r: Request) -> str:
    if (r.demand == "t") and r.engine not in "soeOE":
        return "not a request\n"
    alone, pairs, how, answers = account(r.query, r.more, r.p, r.n, r.before)
    match r.demand:
        case "l":
            return ("".join(f"{x},{y} " for x, y in answers) + how + "\n") * r.times
        case "t":     # the caller's decisions are at the end: the one that no tree has, and `before`
            theirs = "1" if r.before == "n" or not d.fields(r.query, r.p)[0][0][0] else f"1{r.before}"
            return ("".join(f"{x},{y}:{left}:{bits}{theirs} " for x, y, left, bits in pairs) + alone + "\n") * r.times
        case "1" | "h":
            how, answers = "exhausted", answers[:1 if r.demand == "1" else 2000]
    return f"{how} {r.times * len(answers)} {r.times * sum(x for x, _ in answers)} {r.times * sum(y for _, y in answers)}\n"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca23r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def copy(root: Path) -> None:
    for part in ("src", "clients", "ca23r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


# Written by hand from the meaning of the requests, not from a run
BY_HAND: Final = {
    "slcnt 1 2 1": "1,0:0:101 0,0:0:111 cut\n", "otcnt 1 2 1": "1,1:0:001 1,0:0:101 0,0:1:11 exhausted\n", "stc0t 1 2 1": "1,1:1:010 1,0:1:110 exhausted\n",
    "sbcnl 1 3 1": "2,0 2,1 1,0 1,1 1,0 1,1 0,0 0,1 exhausted\n", "sbdnl 1 3 1": "2,1 2,0 1,0 1,0 exhausted\n", "sbdnl 1 2 1": "1,0 1,0 cut\n",
    "etdnl 1 3 1": "2,1 2,0 1,0 exhausted\n", "ocd0l 1 2 1": "1,0 1,0 cut\n", "sbdn1 1 3 1": "exhausted 1 2 1\n", "sbdnh 1 3 1": "exhausted 4 6 1\n", "sbdns 1 3 2": "exhausted 8 12 2\n",
    "fbcnt 1 3 1": "not a request\n", "sxcns 1 9 1": "not a request\n", "slxns 1 9 1": "not a request\n", "slcxs 1 9 1": "not a request\n", "slcnx 1 9 1": "not a request\n", "slcns 1 9": "not a request\n"}


ENGINES: Final = "fgpsoeOET"


def fits(engine: str, query: str) -> bool:
    """CA22J's product is right only if the fields share no draw."""
    return engine != "p" or query in YES


def small() -> list[Request]:
    sizes = [(p, n) for p in range(3) for n in (0, 1, 2, 3, 4, 6, 9, 15)] + [(3, 5), (3, 8)]
    return [Request(e, q, m, p, n, before, demand) for p, n in sizes for q in "lbctou" if p < 3 or q in "bct" for m in "cd" for before in "n01" for e in ENGINES if fits(e, q)
            for demand in ("s1" if e in "fg" else "l1t" if m == "c" and e in "soeOE" else "l1")]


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


# Each is put in the place of the client that the program calls, so that no proof stands in the way.
CALL: Final = "  routes yes c t r = just λ δ → by-one (Joined.routed (going-on (below-sum r)) (yes δ) c n δ t)"
FAULTS: Final = (
    ("the third search gets the limit of the whole", "Joined.routed (λ m ε a b → going-on (below-sum r) n ε a b) (yes δ) c n δ t"),
    ("the third search forgets what the pair has decided", "Joined.routed (λ m ε a b → going-on (below-sum r) m δ a b) (yes δ) c n δ t"),
    ("a cut before a pair is forgotten", "Joined.routed (λ m ε a b _ next → going-on (below-sum r) m ε a b exhausted next) (yes δ) c n δ t"),
    ("the record is used whatever the source and the checks say", "Joined.routed (going-on (below-sum r)) true c n δ t"))


def fault(name: str, ways: str) -> str:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        copy(root)
        source = root / "clients" / "CA23R" / "Program.agda"
        text = source.read_text()
        if text.count(CALL) != 1:
            fail(f"the place to change isn't there once: {CALL}")
        source.write_text(text.replace(CALL, f"  routes yes c t r = just λ δ → by-one ({ways})"))
        found = wrong(build(root), "soeOE")        # the other engines aren't changed
    if not found:
        fail(f"not noticed: {name}")
    return f"{name}: {len(found)} requests differ, first {found[0]}"


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def asking(engines: str, query: str, more: str, p: int, n: int, first: int, every: int, before: str = "n") -> list[Request]:
    """The first answer, `first` times (the search as an outcome and the check at once are dear there), and all answers, `every` times"""
    return [R(e, query, more, p, n, before, "1", 5 if e in "fT" else first) for e in engines] + [R(e, query, more, p, n, before, "s", every) for e in engines]


ROUTES: Final = "fgsoe"
PLAN: Final = [
    *asking(ENGINES, "l", "c", 40, 200, 1000, 1),                                    # a cheap third search; the source says yes
    *asking(ENGINES, "l", "d", 10, 80, 1000, 4),                                     # a dear one
    *(R(e, "l", "c", 40, 200, demand="h", times=5) for e in ENGINES),                # two thousand answers: more than the first success has
    *asking(ENGINES, "l", "c", 40, 30, 1000, 5),                                     # a limit that cuts
    *asking("fgpsOE", "o", "c", 4, 60, 100, 40),                                     # an open term, two arguments
    *asking(ROUTES, "u", "c", 4, 60, 100, 40),                                       # the same with one argument
    *asking(ROUTES, "c", "c", 40, 200, 200, 2),                                      # a shared draw
    *asking(ROUTES, "c", "c", 40, 200, 200, 20, "0"),                                # the same, decided by the caller
    *asking(ROUTES, "t", "c", 60, 200, 200, 5)]                                      # a dependent draw
MEMORY: Final = [R(e, "l", "c", 40, 200) for e in ENGINES]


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

COUNTED: Final = {"Kics.Runtime": ("sameID",), "CA13A.Stream": ("walk",), "CA20L.Priced": ("gather",), "CA22K.Condition": ("trimmed",), "CA13I.Keys": ("known",), "CA23R.Streams": ("through", "successes"), "CA21N.Split": ("split",)}


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    places: dict[tuple[str, str], int] = {}
    for module, names in COUNTED.items():
        mix = (root / "ca23r" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text()
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
        for name in names:
            tops = {m[1]: k for k, box in enumerate(boxes) if (m := re.fullmatch(rf'TopLevelBox \["(du?)_{name.replace("-", "'45'")}_\d+"\]', box))}
            if not tops:
                fail(f"{module}.{name} isn't in the generated code")
            places[module, name] = tops.get("du", tops.get("d", -1))
    print("request | " + " | ".join(f"{module.split('.')[0]} {name}" for module, name in places))
    for r in [*(R(e, "l", "c", 12, 60, demand=k) for k in "1s" for e in ENGINES), *(R(e, "c", "c", 12, 60, before, k) for before in "n0" for k in "1s" for e in ROUTES)]:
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
