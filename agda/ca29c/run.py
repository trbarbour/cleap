#!/usr/bin/env python3
"""Step CA29C: two ways to tell the solver about keys, inside a reader of whole plans, compiled. The answers and the steps
along names are compared with an account that tries every row and describes the index by the set of its names. What the
program does is counted and timed (doc/reports/REPORT-CA29C.md). Run by hand; the study's check covers agda/clients/CA29C
and agda/test/refused/CA29C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29c/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29c/run.py record'    the same, but write agda/ca29c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29c/run.py time'      write agda/ca29c/times.txt and raw.csv; needs an idle machine

The guards and the reader of GHC's counts are those of agda/ca23f/run.py, the account of plans that of agda/ca28a/run.py,
and the account of the index that of agda/ca27d/run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterator
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca29c"
ROUNDS: Final = 7


def loaded(code: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{code}_run", HERE / code / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{code}_run"] = module
    spec.loader.exec_module(module)
    return module


plans, index = loaded("ca28a"), loaded("ca27d")
Guard, Block, Split, Query = plans.Guard, plans.Block, plans.Split, plans.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29c: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account of the steps along names. A step compares one bit of two words, or finds that one of them ends.

type Known = tuple[tuple[int, int], ...]             # the newest first


def by_list(known: Known, keys: tuple[int, ...]) -> int:
    """The newer names are passed first. A key that was decided is entered once more, at its first position."""
    names = [index.bits_of(k) for k, _ in known]
    drawn: set[str] = set()
    steps = 0
    for name in map(index.bits_of, keys):
        passed = names[:names.index(name) + 1] if name in names else names
        steps += sum(len(index.shared(name, other)) + 1 for other in passed)
        if name not in drawn:
            drawn.add(name)
            names.insert(0, name)
    return steps


def by_index(known: Known, keys: tuple[int, ...]) -> int:
    trie, steps = index.Names(), 0
    for name in (index.bits_of(k) for k, _ in reversed(known)):
        way, copied, _ = trie.way(name)
        steps += way + copied
        trie.names.add(name)
    for name in map(index.bits_of, keys):
        way, copied, _ = trie.way(name)
        steps += way
        if name not in trie.names:
            steps += way + copied
            trie.names.add(name)
    return steps


def entered(plan, known: Known, route: str = "", paid: int = 0) -> Iterator[tuple[str, Known, int, "Block"] | None]:
    """The blocks in order, each with its route and what is decided there; None if the route is against a decision"""
    if isinstance(plan, Block):
        yield route, known, paid, plan
        return
    now = dict(reversed(known))
    for bit, side in enumerate((plan.left, plan.right)):
        if plan.key not in now:
            yield from entered(side, ((plan.key, bit), *known), route + str(bit), paid + 1)
        elif now[plan.key] == bit:
            yield from entered(side, known, route + str(bit), paid)
        else:
            yield from (None for _ in range(blocks(side)))


def blocks(plan) -> int:
    return 1 if isinstance(plan, Block) else blocks(plan.left) + blocks(plan.right)


def steps(q: Query) -> list[str]:
    return ["-" if b is None else f"{by_list(b[1], b[3].keys)}/{by_index(b[1], b[3].keys)}" for b in entered(q.plan, q.given)]


def bill(q: Query, rows: int | None = None) -> str:
    """The blocks up to the one that has the last answer, or all if there are too few. No answer wanted: nothing.
    `rows` is given for wide blocks: how many each has, or the ones that count"""
    here = [b for b in entered(q.plan, q.given) if b is not None and b[2] + len(set(b[3].keys) - {k for k, _ in b[1]}) <= q.fuel]
    left, one, other = q.most, 0, 0
    for route, known, paid, block in here:
        if left <= 0:
            break
        one, other = one + by_list(known, block.keys), other + by_index(known, block.keys)
        left -= rows if rows is not None else sum(1 for _ in plans.Reached(route, dict(reversed(known)), paid, block).rows())
    return f"{one}/{other}"


def bits(q: Query) -> str:
    return str(sum(len(index.bits_of(k)) for b in entered(q.plan, q.given) if b is not None for k in b[3].keys))


def places(q: Query) -> tuple[int, int, int, int]:
    """Conditions; and the sums of the places in them, by the index, by the list, and with one key for all"""
    told = sums = listed = alone = 0
    for b in entered(q.plan, q.given):
        if b is None:
            continue
        _, known, _, block = b
        decided, keys = {k for k, _ in known}, block.keys
        alone += sum(range(len(keys)))
        for x, key in enumerate(keys):
            first = keys.index(key)
            if key in decided or first < x:
                told += 1
                sums += x + (0 if key in decided else first)
                listed += x + first if first < x else x
    return told, sums, listed, alone


def small(rng: random.Random) -> Iterator[Query]:
    """Plans with up to three splits on a path, and blocks of up to six positions. The names are small, or share many bits, or begin one another."""
    pools = [[0, 1, 2, 3, 4], [k << 20 for k in range(1, 7)], [1, 3, 7, 15, 31], [0, 1, 2 ** 40, 2 ** 40 + 1, 3 * 2 ** 40]]
    for n in range(2400):
        pool = pools[n % 4]

        def block() -> "Block":
            keys = tuple(rng.choice(pool) for _ in range(rng.randrange(7)))
            term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
            return Block(keys, tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.choice((0, 0, 1, 1, 2)))))

        def plan(depth: int):
            return block() if depth == 0 or rng.random() < .3 else Split(rng.choice(pool), plan(depth - 1), plan(depth - 1))

        yield Query(rng.choice((0, 1, 2, 5, 1000)), rng.randrange(7), tuple((rng.choice(pool), rng.randrange(2)) for _ in range(rng.choice((0, 0, 1, 2, 3)))), plan(rng.randrange(4)))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca29c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca29c", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return plans.earlier.Program(root / "out" / "Main", root / "ca29c" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(29)))
    every = program.path.parent / "all.tix"
    want = [plans.answers(q) for q in queries]
    rows, there = [w.rows for w in want], [places(q) for q in queries]
    wants = {"r": rows, "o": rows, "l": rows, "e": [w.status for w in want], "n": [" ".join(steps(q)) for q in queries], "b": [bill(q) for q in queries],
             "c": [str(p[0]) for p in there], "d": [str(p[0]) for p in there], "v": [str(p[1]) for p in there], "w": [str(p[2]) for p in there], "p": [str(p[3]) for p in there], "k": [bits(q) for q in queries]}
    for engine, expected in wants.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got.strip() != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    wrong = sum(got.strip() != w for w, got in zip(rows, program.ask([q.text("x") for q in queries], every), strict=True))
    if refused := [line for line in program.ask(["r", "r 1", "r 1 1 0", "r 1 1 0 0 0 0 0", "z 1 1 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    each = [tuple(map(int, s.split("/"))) for w in wants["n"] for s in w.split() if s != "-"]
    whole = [tuple(sum(int(s.split("/")[k]) for s in w.split() if s != "-") for k in (0, 1)) for w in wants["n"]]
    seen = {"with a split": sum(isinstance(q.plan, Split) for q in queries), "with an earlier decision": sum(bool(q.given) for q in queries), "cut": sum(w.status == "cut" for w in want), "no answer": sum(not w for w in rows),
            "the reader stops before the last block that costs something": sum(b != f"{a[0]}/{a[1]}" for a, b in zip(whole, wants["b"])),
            "blocks where the list looks at fewer bits": sum(a < b for a, b in each), "the same": sum(a == b for a, b in each), "the index looks at fewer": sum(a > b for a, b in each),
            "the two bind other places": sum(p[1] != p[2] for p in there)}
    if not (wrong and all(seen.values())):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(queries)} requests: the first answers by the reader with the index, with CA19B's conditions and by CA23G's, the status, the steps along names for each block and up to the last answer, the conditions and their places",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: conditions without the decisions, other answers at {wrong} requests", "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans. The names 1, 2, … have L zeros in front, lowest bit first.

def named(shared: int, first: int, count: int) -> tuple[int, ...]:
    return tuple(k << shared for k in range(first, first + count))


FUEL: Final = 1000
WIDE: Final = 64


def one_block(keys: tuple[int, ...], given: Known = ()) -> Query:
    return Query(1, FUEL, given, Block(keys, ()))


FUEL: Final = 1000
REPEATED: Final = 20
CROSSING: Final = tuple((shared, count) for shared in (0, 64) for count in (2, 4, 6, 8, 16, 64))
PLACES: Final[dict[str, tuple[int, ...]]] = {"the empty name, 64 times": (0,) * 64, "one name of 65 bits, 64 times": named(64, 1, 1) * 64, "the 64 names behind 64 bits": named(64, 1, 64)}


def whole_plans() -> Iterator[tuple[str, Query]]:
    """Eight blocks of 32 positions, one behind the other, so that the last ones know up to seven decisions. Each has one row left."""
    one_row = tuple(Guard(False, 2 + x, 0) for x in range(32))
    for shared in (0, 64):
        for what, keys in {"32 names": named(shared, 1, 32), "4 names in turns": named(shared, 1, 4) * 8, "one name": named(shared, 1, 1) * 32}.items():
            plan = Block(keys, one_row)
            for key in reversed(named(shared, 1000, 7)):
                plan = Split(key, Block(keys, one_row), plan)
            for wanted in (1, 8):
                yield f"8 blocks: {what}, {shared} bits shared, answers wanted: {wanted}", Query(wanted, FUEL, (), plan)
        given = tuple((k, 0) for k in named(shared, 1, 32))
        for what, keys in {"32 other names": named(shared, 101, 32), "the newest decided name": named(shared, 1, 1), "all decided names": named(shared, 1, 32)}.items():
            yield f"32 decisions and one block: {what}, {shared} bits shared", one_block(keys, given)


def cases() -> Iterator[tuple[str, str, Query, str]]:
    """Name, engine, request, and the answer by the account"""
    def told(q: Query) -> dict[str, str]:
        sums = places(q)
        return dict(zip("cdvwpk", (str(sums[0]), str(sums[0]), *map(str, sums[1:]), bits(q))))

    for shared, count in CROSSING:
        q = one_block(named(shared, 1, count))
        yield from ((f"{count} names, {shared} bits shared", engine, q, told(q)[engine]) for engine in "kcd")
    for what, keys in PLACES.items():
        q = one_block(keys)
        yield from ((what, engine, q, told(q)[engine]) for engine in "kcdpvw")
    for what, q in whole_plans():
        yield from ((what, engine, q, first_rows(q)) for engine in "rol")


def first_rows(q: Query) -> str:
    """By hand: a block with a guard for each position leaves zeros. One without guards starts with zeros too."""
    if isinstance(q.plan, Block):
        return ":" + "0" * len(q.plan.keys)
    return " ".join([*(f"{'1' * k}0:{'0' * 32}" for k in range(7)), f"{'1' * 7}:{'0' * 32}"][:q.most])


COUNTED: Final = (("Kics.Runtime", "sameID"), ("CA11C.Compressed", "meet"), ("CA11C.Compressed", "common"), ("CA11C.Compressed", "put"), ("CA15A.Solve", "store"), ("CA13H.Store", "meet"))


def counted(program) -> list[str]:
    lines = ["the crossing, by the definitions: names, bits shared | steps by the list | by the index, all of its writes made"]
    lines += [f"{count}, {shared} | {by_list((), named(shared, 1, count))} | {by_index((), named(shared, 1, count))}" for shared in (0, 8, 64) for count in (1, 2, 3, 4, 5, 6, 8, 16, 64)]
    lines += ["whole plans, by the definitions, up to the last answer: plan | by the list / by the index"]
    for what, q in whole_plans():
        if (got := program.ask([q.text("b")])[0]) != (want := bill(q, 1)):
            fail(f"{what}: {got} steps; expected {want}")
        lines.append(f"{what} | {want}")
    lines += ["what one request enters: steps that compare two names (Kics.Runtime.sameID), steps along a label (CA11C.Compressed.meet), steps that copy a part of one (its common), writes (its put), solver starts",
              "(CA15A.Solve.store), steps along the store (CA13H.Store.meet). Engines as in the program", "case, engine | sameID | label | copy | put | solver | store"]
    for what, engine, q, want in cases():
        answer, counts = program.work(q.text(engine))
        if answer.strip() != want:
            fail(f"{what}, {engine}: {answer}; expected {want}")
        if engine in "cdrol":
            lines.append(f"{what}, {engine} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((what, engine, q.text(engine), want) for what, engine, q, want in cases()), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if {line.strip() for line in done.stdout.split("\n")[:-1]} != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for what, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((what, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "case, engine | time | allocated | live"]
    for what, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{what}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(program)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("case", "engine", "round", "milliseconds"), *raw])
            print(text, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
