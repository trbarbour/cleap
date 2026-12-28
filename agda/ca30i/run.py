#!/usr/bin/env python3
"""Step CA30I: one index of names for the splits, prices and conditions of a plan, compiled. The answers, prices and steps
along names are compared with an account that tries every row and describes the index by the set of its names. What the
program does is counted and timed (doc/reports/REPORT-CA30I.md). Run by hand; the study's check covers agda/clients/CA30I
and agda/test/refused/CA30I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30i/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30i/run.py record'    the same, but write agda/ca30i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30i/run.py time'      write agda/ca30i/times.txt and raw.csv; needs an idle machine

The small plans, the account of their rows and that of the index are those of agda/ca29c/run.py and what it loads. Needs
`agda` of the study's pin on the PATH, and works on a copy.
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
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca30i"
ROUNDS: Final = 7
REPEATED: Final = 20

_spec = importlib.util.spec_from_file_location("ca29c_run", HERE / "ca29c" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca29c_run"] = before
_spec.loader.exec_module(before)
plans, index = before.plans, before.index
Guard, Block, Split, Query = plans.Guard, plans.Block, plans.Split, plans.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account of prices and steps

def price(known: before.Known, block) -> int:
    return len(set(block.keys) - {k for k, _ in known})


def prices(q) -> str:
    return " ".join(f"{b[2]}+{price(b[1], b[3])}" for b in before.entered(q.plan, q.given) if b is not None)


def tried(names: list[str]):
    trie = index.Names()
    trie.names.update(names)
    return trie


def written(names: list[str], name: str) -> int:
    way, copied, _ = tried(names).way(name)
    return way + copied


def anew(names: list[str]) -> int:
    """To write these names, the newest first in the list"""
    return sum(written(names[k + 1:], name) for k, name in enumerate(names))


def steps(q) -> tuple[int, int, int, int]:
    """To write the history anew for each block, and handed down; the questions at splits; and those in the blocks, with their writes"""
    given = [index.bits_of(k) for k, _ in q.given]
    now = dict(reversed(q.given))

    def go(plan, names: list[str], now: dict[int, int]) -> tuple[int, int, int, int]:
        if isinstance(plan, Block):
            known = tuple((k, now[k]) for k in now)
            here = tuple((k, b) for k, b in known)
            return anew(names), 0, 0, before.by_index(here, plan.keys) - before.by_index(here, ())
        name = index.bits_of(plan.key)
        asked = tried(names).way(name)[0]
        if plan.key in now:
            a, b, c, d = go((plan.left, plan.right)[now[plan.key]], names, now)
            return a, b, c + asked, d
        sides = [go(side, [name, *names], now | {plan.key: bit}) for bit, side in enumerate((plan.left, plan.right))]
        a, b, c, d = map(sum, zip(*sides))
        return a, b + 2 * written(names, name), c + asked, d

    a, b, c, d = go(q.plan, given, now)
    return a, anew(given) + b, c, d


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca30i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca30i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return plans.earlier.Program(root / "out" / "Main", root / "ca30i" / ".hpc")


def repeats_a_split(plan, above: frozenset[int] = frozenset()) -> bool:
    return not isinstance(plan, Block) and (plan.key in above or any(repeats_a_split(side, above | {plan.key}) for side in (plan.left, plan.right)))


def compared(program) -> list[str]:
    queries = list(before.small(random.Random(30)))
    every = program.path.parent / "all.tix"
    want = [plans.answers(q) for q in queries]
    rows, there = [w.rows for w in want], [steps(q) for q in queries]
    wants = {**{engine: rows for engine in "kail"}, **{engine: [w.status for w in want] for engine in "ef"}, "p": [prices(q) for q in queries], "n": [" ".join(map(str, s)) for s in there]}
    for engine, expected in wants.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got.strip() != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    wrong = sum(got.strip() != w for w, got in zip(rows, program.ask([q.text("x") for q in queries], every), strict=True))
    if refused := [line for line in program.ask(["k", "k 1", "k 1 1 0", "k 1 1 0 0 0 0 0", "z 1 1 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if any(s[1] > s[0] for s in there):
        fail("an index that is handed down writes more")
    seen = {"with a split": sum(isinstance(q.plan, Split) for q in queries), "with an earlier decision": sum(bool(q.given) for q in queries), "a name decided twice": sum(len(dict(q.given)) < len(q.given) for q in queries),
            "a split behind another one on the same name": sum(repeats_a_split(q.plan) for q in queries), "a name repeated in a block": sum(any(b and len(set(b[3].keys)) < len(b[3].keys) for b in before.entered(q.plan, q.given)) for q in queries),
            "cut": sum(w.status == "cut" for w in want), "no answer": sum(not w for w in rows), "fewer steps for the history if it is handed down": sum(s[1] < s[0] for s in there), "as many": sum(s[1] == s[0] for s in there)}
    if not (wrong and all(seen.values())):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(queries)} requests: the first answers by the index handed down, by one made anew for each block, by CA29C's reader and by CA23G's, the status by the first and the last, the price of each block, and the steps along names",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: the index of the first side of a split used on both, other answers at {wrong} requests", "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans. The names 1, 2, … have L zeros in front, lowest bit first. Each block has a guard for each position, which leaves zeros.

FUEL: Final = 1000
ENGINES: Final = "kail"


def block(keys: tuple[int, ...]):
    return Block(keys, tuple(Guard(False, 2 + x, 0) for x in range(len(keys))))


def chain(splits: tuple[int, ...], keys: tuple[int, ...]):
    plan = block(keys)
    for key in reversed(splits):
        plan = Split(key, block(keys), plan)
    return plan


def tree(splits: tuple[int, ...], keys: tuple[int, ...]):
    return Split(splits[0], tree(splits[1:], keys), tree(splits[1:], keys)) if splits else block(keys)


def larger() -> Iterator[tuple[str, object]]:
    """Short histories have at most 7 decisions, and long ones 32."""
    for shared in (0, 64):
        name = lambda first, count: before.named(shared, first, count)
        given = tuple((k, 0) for k in name(1, 32))
        shapes = {"one block of 2 names": (block(name(101, 2)), ()), "one block of 32 names": (block(name(101, 32)), ()),
                  "8 blocks of 32 names in a chain": (chain(name(1000, 7), name(101, 32)), ()), "8 blocks of 2 names in a chain": (chain(name(1000, 7), name(101, 2)), ()),
                  "33 blocks of 2 names in a chain": (chain(name(1000, 32), name(101, 2)), ()), "32 blocks of 2 names in a full tree": (tree(name(1000, 5), name(101, 2)), ()),
                  "32 decisions, one block of 2 names": (block(name(101, 2)), given), "32 decisions, one block of the newest decided name": (block(name(32, 1)), given[::-1]),
                  "32 decisions, 8 blocks of 2 names in a chain": (chain(name(1000, 7), name(101, 2)), given),
                  "32 decisions, 8 blocks of the newest decided name": (chain(name(1000, 7), name(32, 1)), given[::-1])}
        for what, (plan, known) in shapes.items():
            yield f"{what}, {shared} bits shared", Query(1000, FUEL, known, plan)
    long = before.named(64, 1000, 32)
    yield "33 blocks of 2 names in a chain, 64 bits shared, one answer wanted", Query(1, FUEL, (), chain(long, before.named(64, 101, 2)))


def rows(q) -> str:
    return " ".join([f"{b[0]}:{'0' * len(b[3].keys)}" for b in before.entered(q.plan, q.given) if b is not None][:q.most])


COUNTED: Final = (("Kics.Runtime", "sameID"), ("CA11C.Compressed", "meet"), ("CA11C.Compressed", "common"), ("CA11C.Compressed", "put"), ("CA30I.Known", "retyped"), ("CA15A.Solve", "store"))


def counted(program) -> list[str]:
    lines = ["steps along names, by the definitions: plan | to write the history anew for each block | handed down | questions at the splits | questions and writes in the blocks"]
    for what, q in larger():
        if (got := program.ask([q.text("n")])[0].split()) != (want := list(map(str, steps(q)))):
            fail(f"{what}: {got} steps; expected {want}")
        lines.append(f"{what} | " + " | ".join(want))
    lines += ["what one request enters: steps that compare two names (Kics.Runtime.sameID), steps along a label (CA11C.Compressed.meet), steps that copy a part of one (its common), writes (its put), nodes of the history seen by",
              "a block (CA30I.Known.retyped), solver starts (CA15A.Solve.store). Engines: k handed down, a anew for each block, i price by the list and conditions by an index, l the list for both", "case, engine | sameID | label | copy | put | nodes | solver"]
    for what, q in larger():
        for engine in ENGINES:
            answer, counts = program.work(q.text(engine))
            if answer.strip() != rows(q):
                fail(f"{what}, {engine}: {answer}; expected {rows(q)}")
            lines.append(f"{what}, {engine} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((what, engine, q.text(engine), rows(q)) for what, q in larger() for engine in ENGINES), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if [line.strip() for line in done.stdout.split("\n")[:-1]] != ([want] * REPEATED if text else []):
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
