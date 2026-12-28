#!/usr/bin/env python3
"""Step CA30Q: one caller with a page of mixed questions, answered by CA19F.Certified, by CA29Q's client, by CA30C's and by the ordinary
search. Compiled, compared with an account in Python, counted and measured (doc/reports/REPORT-CA30Q.md). Run by hand; the study's check
covers agda/clients/CA30Q and agda/test/refused/CA30Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py check'                 replies, pages and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py record'                the same, but write agda/ca30q/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py fault'                 wrong desks; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca30q/run.py table <raw.csv>                                            the summary, from the raw samples

The accounts of the searches, of a path and of the query without a package are those of steps CA28O, CA29S, CA30C and CA29Q. What each
policy does with them is told here. How often a function was entered is GHC's own count (`-fhpc`), and the times are of a build without
it. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30q" / "recorded" / "check.txt"
MALFORMED: Final = ("c", "ca", "ca 9 1 1 1 1", "ca/ 9 1 1 1", "ca/ 9 1 1 1 1 1", "yc/ 9 1 1 1 1", "cy/ 9 1 1 1 1", "ca3/ 9 1 1 1 1", "ca/3 9 1 1 1 1", "ca000/ 9 1 1 1 1", "ca/000 9 1 1 1 1", "ca/ 9 x 1 1 1")
Key = tuple[bool, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30q: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
paths: Final = landed("ca30c")                           # is a named path a witness?
base, wide, dependent, pruning = paths.base, paths.wide, paths.dependent, paths.pruning
plain: Final = landed("ca29q")                           # the query without a package
clock: Final = landed("ca13b")                           # live memory


# ---------------------------------------------------------------------------------------------------------------------
# The account

NAMES: Final = {"c": "change, a chain", "d": "weighed, a computed number", "b": "bundle, a dependent draw", "x": "crossed, two draws that exclude each other",
                "r": "kept-and-read, a draw that may be hidden", "k": "kept-only, the same", "a": "area, no package"}
POLICIES: Final = {"c": "certified", "a": "asking", "i": "indexed", "o": "ordinary"}


@dataclass(frozen=True)
class Ask:
    name: str
    t: int
    b: int
    c: int
    budget: int
    fuel: int
    preset: str = ""                                     # a digit for each key: open, first side, second side
    path: str = ""

    def text(self, way: str) -> str:
        return f"{self.name}{way}{self.preset}/{self.path} {self.t} {self.b} {self.c} {self.budget} {self.fuel}"

    @property
    def query(self) -> base.Query:
        return base.Query(self.name, self.t, 0, self.b, self.c, self.preset)

    @property
    def fresh(self) -> bool:
        return not self.preset.strip("0")


@cache
def keys_of(name: str, t: int, b: int, c: int) -> int:
    return len(plain.keys_of(plain.Query("a", t, 0, b, c))) if name == "a" else len(dependent.lists(base.bare_guard(base.Query(name, t, 0, b, c)))[0])


def truth(a: Ask) -> tuple[str, str]:
    """The ordinary search: status and answers."""
    if a.name == "a":
        found = plain.reference(plain.Query("a", a.t, 0, a.b, a.c, a.preset), a.fuel)
        return found.status, "".join(f" ({x},{y})" for x, y in found.found)
    found = base.reference(a.query, a.fuel)
    return found.status, found.found


def evidence(a: Ask) -> bool:
    return a.name == "c"


def asking_path(a: Ask) -> str:
    return "h" if a.name == "a" else "g" if base.seen(a.query).certifies(None) else "r"


def witness(a: Ask) -> bool:
    return a.name == "a" or paths.witness(a.query, a.path)


def first_known(a: Ask, policy: str) -> str:
    """The status after the first search, where u is unknown."""
    status, _ = truth(a)
    if a.name == "a" or policy == "o":
        return status
    if policy == "c":                                    # the installed default judges by the keys of all draws, and takes no decisions
        return status if evidence(a) or not a.fresh else base.pruned(a.query, a.budget, a.fuel, True).status
    said = base.pruned(a.query, a.budget, a.fuel).status
    if said == "u" and (asking_path(a) == "g" if policy == "a" else witness(a)):
        if status != "c":
            fail(f"{a}: {policy} accepts its path, and the search ends")
        return "c"
    return said


def printed(a: Ask, way: str) -> str:
    if way == "w":
        return ("e" if evidence(a) else "-") + asking_path(a) + ("y" if witness(a) else "n")
    status, found = truth(a)
    return (status if way in POLICIES else first_known(a, way.lower())) + found


def total(page: tuple[Ask, ...]) -> str:
    replies = [truth(a) for a in page]
    return f"{sum(found.count('(') for _, found in replies)} {'c' if any(status == 'c' for status, _ in replies) else 'e'}"


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

def questions() -> Iterator[tuple[str, int, int, int]]:
    yield from (("c", t, b, c) for b, c in product(range(4), range(3)) for t in range(b + 2 * c + 2))
    yield from (("d", t, b, 0) for b in range(4) for t in range(4 * b + 5))
    yield from (("b", t, b, c) for b, c, t in product(range(3), range(2), range(9)))
    yield from (("x", t, 0, 0) for t in range(5))
    yield from ((name, t, b, 0) for name in "rk" for b in range(4) for t in range(3 * b + 2))
    yield from (("a", t, b, c) for b, c in product(range(4), range(3)) for t in range(b * c + 2))


SMALL: Final = (*(("c", t, 2, 1) for t in range(6)), *(("d", t, 2, 0) for t in range(0, 12, 2)), *(("b", t, 2, 0) for t in range(8)), *(("x", t, 0, 0) for t in range(4)),
                *((name, t, 2, 0) for name in "rk" for t in range(8)), *(("a", t, 2, 2) for t in range(0, 5, 2)))
BUDGETS: Final = (0, 2, 20)
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def named_paths(keys: int) -> Iterator[str]:
    """Nothing said, and each path that says no once"""
    yield ""
    yield from ("0" * i + "1" for i in range(keys))


@cache
def asks() -> tuple[Ask, ...]:
    found = [Ask(*q, k, fuel, "", path) for q in questions() for k in BUDGETS for fuel in range(keys_of(*q) + 2) for path in named_paths(keys_of(*q))]
    found += [Ask(*q, k, fuel, "".join(digits)) for q in SMALL for digits in product("012", repeat=keys_of(*q)) for k in BUDGETS[1:] for fuel in range(min(keys_of(*q), 4) + 1)]
    return tuple(found)


def ways(a: Ask) -> str:
    """The path is for one policy only, so the others aren't asked again."""
    return "iI" + ("w" if (a.budget, a.fuel) == (2, 0) else "") if a.path else "caioCAI" + ("w" if (a.budget, a.fuel) == (2, 0) else "")


def pages() -> list[tuple[Ask, ...]]:
    draw = random.Random(30)
    return [tuple(draw.choice(asks()) for _ in range(draw.randrange(9))) for _ in range(300)]


def differing(program: object) -> list[tuple[str, str, str]]:
    """The request, what is printed and what the account has. Single requests first, then the pages with each policy."""
    single = [(a.text(way), printed(a, way)) for a in asks() for way in ways(a)]

    def part(n: int) -> list[tuple[str, str, str]]:
        mine = single[n::PARTS]
        got = program.ask([text for text, _ in mine], program.path.parent / f"part-{n}.tix")
        return [(text, line, want) for (text, want), line in zip(mine, got, strict=True) if line != want]

    def paged(job: tuple[int, tuple[Ask, ...], str]) -> list[tuple[str, str, str]]:
        n, page, policy = job
        lines = "\n".join([f"={policy}", *(a.text("o") for a in page)])
        done = subprocess.run([str(program.path)], input=lines, capture_output=True, text=True, timeout=600, env={"HPCTIXFILE": str(program.path.parent / f"page-{n}{policy}.tix")})
        return [] if done.stdout == total(page) + "\n" else [(lines, done.stdout.strip(), total(page))]
    with ThreadPoolExecutor(4) as pool:
        return [bad for some in (*pool.map(part, range(PARTS)), *pool.map(paged, [(n, page, policy) for n, page in enumerate(pages()) for policy in POLICIES])) for bad in some]


def compared(program: object) -> Iterator[str]:
    if bad := differing(program):
        fail(f"{len(bad)} replies differ, the first for {bad[0][0]!r}: {bad[0][1]!r}, expected {bad[0][2]!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    single = [(a, way) for a in asks() for way in ways(a)]
    yield f"compared: {len(single)} requests, {sum(not a.fresh for a, _ in single)} of them after decisions; {len(pages())} pages with each of the four policies; {len(MALFORMED)} malformed requests refused"
    yield "How often the status is unknown after the first search, and how often the search ends then. In the last column the best of the named paths is taken"
    yield "question | choices of arguments, decisions, budget and fuel | certified | asking | indexed | indexed, path named"
    rows: dict[tuple[str, bool], Counter[str]] = {}
    for a in asks():
        if a.path:
            continue
        row = rows.setdefault((a.name, a.fresh), Counter())
        row["all"] += 1
        ends = truth(a)[0] == "e"
        for policy in "cai":
            if first_known(a, policy) == "u":
                row[policy] += 1
                row[policy + "ends"] += ends
        if first_known(a, "i") == "u" and all(first_known(replace(a, path=path), "i") == "u" for path in named_paths(keys_of(a.name, a.t, a.b, a.c))):
            row["n"] += 1
            row["nends"] += ends
    for (name, fresh), row in rows.items():
        yield f"{NAMES[name]}{'' if fresh else ', after decisions'} | {row['all']} | " + " | ".join(f"{row[p]}, {row[p + 'ends']} end" for p in "cain")
    yield "Without evidence the certified policy asks CA19F.Client, and after decisions the ordinary search, which always knows"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "chain, long, cut": Ask("c", 999, 120, 60, 8, 60),
    "chain, some answers, cut": Ask("c", 60, 40, 20, 8, 30),
    "chain, enough fuel": Ask("c", 300, 40, 20, 8, 60),
    "chain, 30 of 60 decisions made, cut": Ask("c", 999, 40, 20, 8, 10, "2" * 20 + "0" * 20 + "2" * 10),
    "computed, up to 40, cut": Ask("d", 999, 40, 0, 8, 20),
    "computed, up to 120, cut": Ask("d", 999, 120, 0, 8, 60),
    "may be hidden, cut": Ask("r", 999, 120, 0, 8, 60),
    "dependent, ends, path refused": Ask("b", 999, 20, 10, 8, 32),
    "dependent, some answers, ends": Ask("b", 40, 20, 10, 8, 32),
    "dependent, cut, path refused": Ask("b", 999, 20, 10, 8, 16),
    "dependent, cut, path to be named": Ask("b", 999, 1, 150, 8, 100),
    "the same with the path named": Ask("b", 999, 1, 150, 8, 100, "", "1"),
    "no package": Ask("a", 99, 20, 20, 8, 50)}
SHOWN: Final = "CcAaIio"
TITLES: Final = {"C": "certified, first", "c": "certified", "A": "asking, first", "a": "asking", "I": "indexed, first", "i": "indexed", "o": "ordinary"}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "ordinary": ("Kics.Runtime", "search")}


def counted(program: object) -> Iterator[str]:
    jobs = [(case, way) for case in CASES for way in SHOWN]

    def one(job: tuple[str, str]) -> dict[str, int]:
        a, way = CASES[job[0]], job[1]
        file = program.path.parent / f"{list(CASES).index(job[0])}{way}.tix"
        if (got := program.ask([a.text(way)], file)[0]) != printed(a, way):
            fail(f"{a.text(way)}: the program prints {got[:200]!r}; expected {printed(a, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "calls of the search with a solver / calls of the ordinary search; before them the status after the first search"
    yield "case | the search | evidence, CA29Q's path, named path | " + " | ".join(TITLES[w] for w in SHOWN)
    for case, a in CASES.items():
        cells = []
        for way in SHOWN:
            work, policy = done[case, way], way.lower()
            unknown = first_known(a, policy) == "u"
            # CA29Q's client and the installed default settle what the first search skipped, and that runs in the ordinary search too.
            only_ordinary = a.name == "a" or policy == "o" or (policy == "c" and not evidence(a) and not a.fresh)
            second = policy == "i" and way == "i" and unknown
            if (only_ordinary or second) and not work["ordinary"] or only_ordinary != (work["nodes"] == 0) or (way in "CAI" and not only_ordinary and work["ordinary"]):
                fail(f"{case}, {way}: counted {work}")
            cells.append(f"{first_known(a, policy)} {work['nodes']} / {work['ordinary']}")
        yield f"{case} | {truth(a)[0]} | {printed(a, 'w')} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Wrong desks. Only definitions are changed.

FAULTS: Final = (
    ("a refused path is taken for cut", "settle (xs , unknown _) again = again", "settle (xs , unknown _) again = outcome xs cut"),
    ("the second search forgets the decisions", "settle (Indexed.ask-path k m offer [] args δ ρ) (search m δ its-tree)", "settle (Indexed.ask-path k m offer [] args δ ρ) (search m [] its-tree)"),
    ("the installed client is asked although decisions were made", "installed δ@(_ ∷ _) = search m δ its-tree", "installed δ@(_ ∷ _) = Installed.ask k m offer [] args"),
    ("the named path isn't used: only the first reply shows it", "as-told (Indexed.ask-path k m offer [] args δ ρ)", "as-told (Indexed.ask-path k m offer [] args δ [])"),
    ("the page has the status of its first reply", "both s s′", "s"),
)


def faults() -> None:
    with tempfile.TemporaryDirectory() as name:
        first = Path(name) / "right"
        print(f"nothing is changed | {len(differing(program_of(first)))}", flush=True)

        def one(n: int) -> str:
            what, part, instead = FAULTS[n]
            root = Path(name) / str(n)
            shutil.copytree(first, root)
            desk = root / "clients/CA30Q/Desk.agda"
            if desk.read_text().count(part) != 1:
                fail(f"the desk doesn't have this once: {part}")
            desk.write_text(desk.read_text().replace(part, instead))
            bad = differing(program_of(root))
            return f"{what} | {len(bad)} | " + (" // ".join(bad[0]).replace("\n", "; ") if bad else "NOT SEEN")
        with ThreadPoolExecutor(3) as pool:
            for line in pool.map(one, range(len(FAULTS))):
                print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

PAGE: Final = "the page: all but the unnamed one"


def page_text(policy: str) -> str:
    return "\n".join([f"={policy}", *(a.text("o") for case, a in CASES.items() if "to be named" not in case)])


TIMED: Final = [("startup", ""), *((case, way) for case in CASES for way in SHOWN), *((PAGE, policy) for policy in POLICIES)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    case, way = job
    if case == "startup":
        return "xo/ 0 0 0 0 0", printed(Ask("x", 0, 0, 0, 0, 0), "o") + "\n"
    if case == PAGE:
        return page_text(way), total(tuple(a for name, a in CASES.items() if "to be named" not in name)) + "\n"
    return CASES[case].text(way), printed(CASES[case], way) + "\n"


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {job: job_of(job) for job in TIMED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job in TIMED if turn % 2 else reversed(TIMED):
                sample = wide.timing.run(program, wanted[job][0])
                if sample is None or sample.output != wanted[job][1]:
                    fail(f"{job}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, *job, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)

    def cell(rows: list[dict[str, str]]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in rows]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}"
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(TITLES[w] for w in SHOWN))
    for case in (*CASES, PAGE):
        print(f"{case} | " + " | ".join(cell(timed[case, w]) if (case, w) in timed else "" for w in SHOWN))


def memory(program: Path) -> None:
    print("live MB, sampled at small collections (-G1 -A256k -F0.1), and the number of collections\ncase | " + " | ".join(TITLES[w] for w in "caio"))
    for case in (*CASES, PAGE):
        cells = []
        for policy in POLICIES:
            _, seen = clock.peak(program, *job_of((case, policy)), "-G1", "-A256k", "-F0.1")
            cells.append(f"{float(seen['max_bytes_used']) / 1e6:.2f}, {seen['num_GCs']}")
        print(f"{case} | " + " | ".join(cells), flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    if not root.exists() or not (root / "src").exists():
        for part in ("src", "clients", "ca30q"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca30q", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def program_of(root: Path, *flags: str) -> object:
    return wide.counting.Program(build(root, *flags), root / "ca30q" / ".hpc")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["fault"]:
            faults()
        case ["memory"] | ["measure", _, _]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-rtsopts")
                if sys.argv[1] == "memory":
                    memory(program)
                else:
                    measure(program, int(sys.argv[2]), Path(sys.argv[3]).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = program_of(Path(name), "-fhpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.parent.mkdir(exist_ok=True)
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
