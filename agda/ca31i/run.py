#!/usr/bin/env python3
"""Step CA31I: an indexed reader that is kept between two pages, or made again from a place, compiled. The answers, the
status of what is left and the steps to write an index again are compared with an account that tries every row and
describes the index by the set of its names. What the program does is counted and timed (doc/reports/REPORT-CA31I.md). Run
by hand; the study's check covers agda/clients/CA31I and agda/test/refused/CA31I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31i/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31i/run.py record'    the same, but write agda/ca31i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31i/run.py time'      write agda/ca31i/times.txt and raw.csv; needs an idle machine

The plans and the accounts are those of agda/ca30i/run.py and what it loads. Needs `agda` of the study's pin on the PATH,
and works on a copy.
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
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca31i"
ROUNDS: Final = 7
REPEATED: Final = 10

_spec = importlib.util.spec_from_file_location("ca30i_run", HERE / "ca30i" / "run.py")
assert _spec and _spec.loader
index = importlib.util.module_from_spec(_spec)
sys.modules["ca30i_run"] = index
_spec.loader.exec_module(index)
before, plans = index.before, index.plans
Block, Split, Query = plans.Block, plans.Split, plans.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Answer:
    row: str
    names: tuple[str, ...]                           # decided at its block, the newest first
    cut_later: bool                                  # is a block behind this one not paid?


def rows(route: str, known: before.Known, paid: int, block) -> list[str]:
    zeros = tuple(index.Guard(False, 2 + x, 0) for x in range(len(block.keys)))
    if block.keys and block.guards == zeros:         # wide blocks: one row, and not two to the width
        decided = dict(reversed(known))
        return [f"{route}:{'0' * len(block.keys)}"] if all(decided.get(k, 0) == 0 for k in block.keys) else []
    return list(plans.Reached(route, dict(reversed(known)), paid, block).rows())


def answers(q) -> list[Answer]:
    here = [b for b in before.entered(q.plan, q.given) if b is not None]
    cut = [paid + index.price(known, block) > q.fuel for _, known, paid, block in here]
    return [Answer(row, tuple(index.index.bits_of(k) for k, _ in b[1]), any(cut[n + 1:])) for n, b in enumerate(here) if not cut[n] for row in rows(*b)]


def text(engine: str, page: int, q) -> str:
    return f"{engine} {page} {q.text('')[1:]}"


def flipped(q):
    return Query(q.most, q.fuel, ((q.given[0][0], 1 - q.given[0][1]), *q.given[1:]), q.plan) if q.given else q


def wants(page: int, q) -> dict[str, str]:
    every = answers(q)[:q.most]
    back = every[page::page]
    whole = " ".join(a.row for a in every)
    seen = " ".join(a.row for a in reversed(back))
    return {**dict.fromkeys("krslz", whole), **dict.fromkeys("mno", seen), "t": " ".join(("c" if a.cut_later else "e") * 2 for a in back),
            "w": " ".join(str(index.anew(list(a.names))) for a in back), "u": " ".join("yn" if q.given else "yy" for _ in back)}


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca31i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca31i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return plans.earlier.Program(root / "out" / "Main", root / "ca31i" / ".hpc")


def compared(program) -> list[str]:
    rng = random.Random(31)
    cases = [(rng.choice((1, 1, 2, 3)), q) for q in before.small(random.Random(3131))]
    every = program.path.parent / "all.tix"
    want = [wants(*c) for c in cases]
    for engine in "krslztwumno":
        for (page, q), w, got in zip(cases, want, program.ask([text(engine, page, q) for page, q in cases], every), strict=True):
            if got.strip() != w[engine]:
                fail(f"{text(engine, page, q)}: the program prints {got!r}; expected {w[engine]!r}")
    wrong = sum(got.strip() != w["k"] for w, got in zip(want, program.ask([text("x", page, q) for page, q in cases], every), strict=True))
    whole_cut = [any(b is not None and b[2] + index.price(b[1], b[3]) > q.fuel for b in before.entered(q.plan, q.given)) for _, q in cases]
    if refused := [line for line in program.ask(["k", "k 1", "k 1 1 1 0", "k 0 1 1 0 0 0 0", "k 1 1 1 0 0 0 0 0", "z 1 1 1 0 0 0", "y 1 1 1 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"with a return": sum(bool(w["w"]) for w in want), "returns": sum(len(w["w"].split()) for w in want), "with a return and an earlier decision": sum(bool(w["w"]) and bool(q.given) for (_, q), w in zip(cases, want)),
            "with a return and a name decided twice": sum(bool(w["w"]) and len(dict(q.given)) < len(q.given) for (_, q), w in zip(cases, want)),
            "with returns to different blocks": sum(len({a.split(":")[0] for a in w["m"].split()}) > 1 for w in want), "a return after which a block is cut": sum("c" in w["t"] for w in want),
            "a return after the last block that is cut": sum(c and "e" in w["t"] for c, w in zip(whole_cut, want))}
    if not (wrong and all(seen.values())):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(cases)} requests in pages of 1 to 3: the answers by five readers, the status of what is left at each return, the steps to write each index again, the slips, and all readers collected and then asked",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: a place used under other decisions, other answers at {wrong} requests", "refused: 7 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans, with 64 equal bits in front of each name. A free block has no guard, so it has all rows.

FUEL: Final = 1000
ENGINES: Final = "krslz"


def free(keys: tuple[int, ...]):
    return Block(keys, ())


def chain(splits: tuple[int, ...], last):
    plan = last
    for key in reversed(splits):
        plan = Split(key, last, plan)
    return plan


def larger() -> Iterator[tuple[str, int, object]]:
    name = lambda first, count: before.named(64, first, count)
    given = tuple((k, 0) for k in name(1, 32))[::-1]
    shapes = {"one block of 2 names": (free(name(101, 2)), ()), "one block of 8 names": (free(name(101, 8)), ()),
              "32 decisions, one block of 2 names": (free(name(101, 2)), given), "32 decisions, one block of 8 names": (free(name(101, 8)), given),
              "33 blocks of 2 names in a chain": (chain(name(1000, 32), free(name(101, 2))), ()),
              "32 decisions, 8 blocks of 4 names in a chain": (chain(name(1000, 7), free(name(101, 4))), given),
              "8 blocks of 32 names in a chain": (chain(name(1000, 7), index.block(name(101, 32))), ())}
    for what, (plan, known) in shapes.items():
        q = Query(1000, FUEL, known, plan)
        for page in (1, 16) if len(answers(q)) > 16 else (1,):
            yield f"{what}, pages of {page}", page, q


def many() -> Iterator[tuple[str, int, object]]:
    """All readers of these are kept at the same time."""
    name = lambda first, count: before.named(64, first, count)
    given = tuple((k, 0) for k in name(1, 32))[::-1]
    yield "one block of 10 names, 1023 readers", 1, Query(5000, FUEL, (), free(name(101, 10)))
    yield "32 decisions, one block of 10 names, 1023 readers", 1, Query(5000, FUEL, given, free(name(101, 10)))
    yield "65 blocks of 4 names in a chain, 1039 readers", 1, Query(5000, FUEL, (), chain(name(1000, 64), free(name(101, 4))))


COUNTED: Final = (("Kics.Runtime", "sameID"), ("CA11C.Compressed", "meet"), ("CA11C.Compressed", "put"), ("CA30I.Known", "pass⁺"), ("CA15A.Solve", "store"))


def counted(program) -> list[str]:
    lines = ["what one request enters: steps that compare two names (Kics.Runtime.sameID), steps along a label (CA11C.Compressed.meet), writes (its put), names told and priced (CA30I.Known.pass⁺), solver starts (CA15A.Solve.store).",
             "Engines: k kept, r made again from its place, s from its slip, l kept with the landed list, z back at the first state, which is kept", "case, engine | returns | steps to write the indexes again, by the definitions | sameID | label | put | names | solver"]
    for what, page, q in larger():
        want = wants(page, q)
        if (got := program.ask([text("w", page, q)])[0].strip()) != want["w"]:
            fail(f"{what}: {got} steps; expected {want['w']}")
        for engine in ENGINES:
            answer, counts = program.work(text(engine, page, q))
            if answer.strip() != want[engine]:
                fail(f"{what}, {engine}: {answer}; expected {want[engine]}")
            writes = sum(map(int, want["w"].split())) if engine in "rs" else 0
            lines.append(f"{what}, {engine} | {len(want['w'].split())} | {writes} | " + " | ".join(str(entered(program, counts, module, name)) for module, name in COUNTED))
    return lines


def entered(program, counts: str, module: str, name: str) -> int:
    """`pass⁺` has another name in the generated code."""
    found = program.functions(counts, module)
    if name in found:
        return found[name]
    ours = [n for f, n in found.items() if f.startswith("pass") and "C" not in f]
    if len(ours) != 1:
        fail(f"{module}.{name} isn't counted: {sorted(found)}")
    return ours[0]


def run(program, requests: list[str], flags: list[str]) -> tuple[list[str], dict[str, str]]:
    done = subprocess.run([str(program.path), "+RTS", *flags, "-t", "--machine-readable", "-RTS"], input="\n".join(requests), capture_output=True, text=True, check=True, timeout=600)
    return done.stdout.split("\n")[:-1], dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((what, engine, text(engine, page, q), wants(page, q)[engine]) for what, page, q in larger() for engine in ENGINES), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(request: str, want: str) -> float:
        requests = "\n".join([request] * REPEATED) if request else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if [line.strip() for line in done.stdout.split("\n")[:-1]] != ([want] * REPEATED if request else []):
            fail(f"{request}: {done.stdout[:2000]}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for what, engine, request, want in random.Random(number).sample(every, len(every)):
            taken = once(request, want)
            if number >= 0:
                raw.append((what, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated", "case, engine | time | allocated"]
    for what, engine, request, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, engine)]
        found = run(program, [request] * REPEATED, [])[1]
        lines.append(f"{what}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']}")
    lines += ["the most live data, all readers collected and then asked for one answer each, in one request; the copying collector with one generation, so that each collection sees all, and an allocation area of 64 kB",
              "case, engine (m kept, n places, o kept with the landed list) | live bytes | collections"]
    for what, page, q in many():
        want = wants(page, q)
        for engine in "mno":
            got, found = run(program, [text(engine, page, q)], ["-G1", "-A64k"])
            if [line.strip() for line in got] != [want[engine]]:
                fail(f"{what}, {engine}: {got}")
            lines.append(f"{what}, {engine} | {found['max_bytes_used']} | {found['num_GCs']}")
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
            shown, raw = timed(program)
            shown = f"processors {os.cpu_count()}, load before {load:.2f}\n{shown}"
            (STUDY / "times.txt").write_text(shown)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("case", "engine", "round", "milliseconds"), *raw])
            print(shown, end="")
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
