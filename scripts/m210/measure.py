#!/usr/bin/env python3
"""Step M210: when can the second search of `#logic_neg_find (changing := x)` not help? PROTOCOL.md has the rules.

    git worktree add COPY 9e46dd615 && git -C COPY apply scripts/m210/trace.patch   # the command that prints its questions
    python3 scripts/m210/measure.py trace COPY DIR    # every question of steps M189A, M199, M180A and M188A
    python3 scripts/m210/measure.py held DIR          # the held-out questions
    python3 scripts/m210/measure.py ask DIR           # both searches and the rule, for all of them
    python3 scripts/m210/measure.py pack DIR          # the records, compressed, into data/
    python3 scripts/m210/measure.py tables DIR        # without Lean; DIR may be scripts/m210/data

Build `Cleap.Bridge.NegFind`, `Cleap.Bridge.M188Client`, `Cleap.Bridge.M180Client` and `Cleap.Bridge.M171Client` in COPY first, and `Cleap.Bridge.M210Same` here. If the package `z3-solver` is there, `tables` compares every answer with it."""

from __future__ import annotations

import ast
import importlib.util
import json
import lzma
import os
import random
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOBS = os.cpu_count() or 1
FAMILIES = ("eq", "band", "two", "mix")
DIVISORS = (1301, 2203, 4507, 7919, 9973, 12007)
LEAN = """import Cleap.Bridge.M210Same
open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M210Same
def says : NegFind.Found → String
  | .no _ => "no" | .yes y => s!"yes {y}" | .stopped _ => "stopped"
def bar : M135Miss.Barrier → String
  | .divisor l => s!"{if l.cause = .skipped then "stopped trying" else "none allowed"} at {match l.first.fact with | .row i => s!"guard {i}" | .line i => s!"line {i}" | .unknown i => s!"unknown {i}"} by {l.first.divisor}"
  | .rounds => "rounds" | .steps => "steps" | .facts => "facts" | .archive => "archive" | .table _ => "table" | .sum _ => "sum" | .final _ => "last sum" | .replay _ => "replay" | .error _ => "error"
def ask (i n : Nat) (gs : List Con) : IO Unit := do
  let lim := NegFind.commandLimits
  let (first, bs) := M174Divide.look n gs lim ()
  if says first == "stopped" && M182Retry.missed bs then
    let second := M175Order.runBy M182Retry.order n gs (M182Retry.small lim)
    let rule := quiet gs lim bs
    let long := if rule then says (M144Stops.foundOf (M175Order.runBy M182Retry.order n gs (M145Equal.wider lim 1024 1024))) else ""
    IO.println s!"ASK\\t{i}\\tstopped\\t{", ".intercalate (bs.map bar)}\\t{says (M144Stops.foundOf second)}\\t{", ".intercalate (second.barriers.map bar)}\\t{rule}\\t{long}"
  else IO.println s!"ASK\\t{i}\\t{says first}\\t{", ".intercalate (bs.map bar)}\\t\\t\\t\\t"
"""


class Question(NamedTuple):
    """Rows `coefficients · y + constant ≤ 0` over `n` whole numbers. `keys` are the requests that ask it."""

    n: int
    rows: list[tuple[list[int], int]]
    keys: list[str]


class Reply(NamedTuple):
    first: str
    barriers: str
    second: str
    later: str
    rule: str
    long: str


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def read(directory: Path, name: str) -> list[Any]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def write(path: Path, rows: Iterable[Any]) -> None:
    path.write_text("".join(json.dumps(r) + "\n" for r in rows))


def questions(directory: Path, name: str) -> list[Question]:
    return [Question(n, [(cs, k) for cs, k in rows], keys) for n, rows, keys in read(directory, name)]


# The questions that the command asks

def commands() -> Iterator[tuple[str, str, list[tuple[str, str]]]]:
    """The cohort, what stands before the commands of one process, and the commands, each after its key."""
    m199 = load("m210_m199", HERE.parent / "m199" / "measure.py")
    for name, m in m199.SETS.items():
        for group in ("any", "value"):
            for some in m.chunks(m.asks(group)):
                yield f"{'m189a' if name == 'old' else 'm199'}", m.HEAD, [(key, f"{before}@{command}\n") for key, before, command in m.items(some)]
    m188a = load("m210_m188a", HERE.parent / "m188a" / "check.py")
    for name, m, cases in (("m180a", m188a.M180A, m188a.M180A.cases()), ("m188a", m188a.M180A, [c for c, _ in m188a.cases()])):
        blocks: list[list[Any]] = []
        for c in cases:
            if c.declared or not blocks or c.group not in ("random", "steps"):
                blocks.append([])
            blocks[-1].append(c)
        for k in range(2 * JOBS):
            yield name, m.HEAD, [(f"{c.key}, {x}", f"{c.declared if i == 0 else ''}@#logic_neg_find (changing := {x}) {c.lean}\n") for b in blocks[k :: 2 * JOBS] for c in b for i, (x, _) in enumerate(c.lines)]


def trace(copy: Path, out: Path) -> None:
    def one(job: tuple[int, tuple[str, str, list[tuple[str, str]]]]) -> tuple[str, list[tuple[str, str]]]:
        i, (name, head, some) = job
        path = out / f"trace{i:03}.lean"
        path.write_text(head + "".join(c.replace("@#", f'run_cmd IO.println "M210KEY {key}"\n#', 1) for key, c in some))
        ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=copy, capture_output=True, text=True, check=False)
        if ran.returncode:
            sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
        key, found = "", []
        for line in ran.stdout.splitlines():
            if line.startswith("M210KEY "):
                key = line[8:]
            elif line.startswith("M210 "):
                found.append((key, line[5:]))
        assert found, path
        return name, found

    asked: dict[str, dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    with ThreadPoolExecutor(JOBS) as pool:
        for name, found in pool.map(one, enumerate(commands())):
            for key, text in found:
                asked[name][text].add(key)
    for name, some in asked.items():
        write(out / f"asked-{name}.jsonl", [(int(t.split(" ", 1)[0]), ast.literal_eval(t.split(" ", 1)[1]), sorted(ks)) for t, ks in some.items()])
        print(f"{name}: {len(some)} different questions")


# The held-out questions

def pair(cs: list[int], low: int, high: int) -> list[tuple[list[int], int]]:
    """`low ≤ cs · y ≤ high`."""
    return [(cs, -high), ([-c for c in cs], low)]


def dot(cs: list[int], y: list[int]) -> int:
    return sum(c * v for c, v in zip(cs, y, strict=True))


def random_rows(d: random.Random, family: str) -> tuple[int, list[tuple[list[int], int]]]:
    n, size = d.randint(2, 6), d.choice([30, 80, 300, 1000, 3000, 20000])

    def signed(sign: int) -> list[int]:
        return [d.choice([1, 1, sign]) * d.randint(1, size) for _ in range(n)]

    y = [d.randint(0, 9) for _ in range(n)]
    match family:
        case "eq":
            cs = signed(1)
            t = dot(cs, [v * d.randint(0, 1) for v in y]) + d.choice([0, 0, d.randint(-5, 5)])
            return n, pair(cs, t, t)
        case "band":
            t = d.randint(1, size * 4)
            return n, [*pair(signed(-1), t, t + d.randint(0, max(1, size // 50))), ([d.randint(0, 3) for _ in range(n)], -d.randint(3, 60))]
        case "two":
            return n, [r for cs in (signed(-1), signed(-1)) for r in pair(cs, dot(cs, y), dot(cs, y))]
        case "mix":
            return n, [(cs, -dot(cs, y) - d.randint(0, max(1, size // 100))) for cs in (signed(-1) for _ in range(d.randint(4, 9)))]
        case "common":
            n, m = d.randint(2, 4), d.choice(DIVISORS)
            small = [d.randint(-9, 9) or 1 for _ in range(n)]
            t, off = dot(small, y[:1] * n), d.randint(0, 1) * d.randint(1, m - 1)
            other = [d.choice([1, 1, -1]) * d.randint(1, 400) for _ in range(n)]
            s = dot(other, y[:1] * n)
            return n, [*pair([m * c for c in small], m * t - off, m * t + d.randint(0, m - 1)), *pair(other, s, s + d.randint(0, 3))]
        case "behind":
            n = d.randint(2, 4)
            hard, easy = [d.randint(1000, 60000) for _ in range(n)], [d.randint(-9, 9) or 2 for _ in range(n)]
            t, s = d.randint(20000, 400000), d.randint(-9, 9)
            return n, [*pair(hard, t, t + d.randint(0, 40)), *pair(easy, s, s + d.randint(0, 1))]
        case "wide":
            n = d.randint(2, 4)
            cs = [d.choice([1, -1]) * d.getrandbits(d.randint(40, 60)) for _ in range(n)]
            t = dot(cs, [v * d.randint(0, 1) for v in y[:n]] + [1] * max(0, n - len(y)))
            return n, [*pair(cs, t - d.getrandbits(30), t), ([d.randint(1, 5) for _ in range(n)], -d.randint(10, 200))]
    raise ValueError(family)


def held(out: Path) -> None:
    some = []
    for seed in range(21, 25):
        d = random.Random(seed)
        some += [Question(*random_rows(d, FAMILIES[i % 4]), [f"{FAMILIES[i % 4]} {seed} {i}"]) for i in range(1000)]
    for family in ("common", "behind", "wide"):
        d = random.Random(f"m210 {family}")
        some += [Question(*random_rows(d, family), [f"{family} {i}"]) for i in range(600)]
    write(out / "asked-held.jsonl", some)
    print(f"held: {len(some)} questions")


# Both searches and the rule

def ask(out: Path) -> None:
    for path in sorted(out.glob("asked-*.jsonl")):
        name = path.stem.removeprefix("asked-")
        some = questions(out, path.stem)

        def one(k: int, name: str = name, some: list[Question] = some) -> list[tuple[int, Reply]]:
            file = out / f"ask-{name}-{k}.lean"
            file.write_text(LEAN + "".join(f"#eval ask {i} {q.n} [{', '.join(f'⟨0, {cs}, {c}⟩' for cs, c in q.rows)}]\n" for i, q in list(enumerate(some))[k::JOBS]))
            ran = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT, capture_output=True, text=True, check=False)
            if ran.returncode:
                sys.exit(f"{file}: {(ran.stdout + ran.stderr)[-3000:]}")
            lines = [x.split("\t")[1:] for x in ran.stdout.splitlines() if x.startswith("ASK\t")]
            return [(int(x[0]), Reply(*x[1:])) for x in lines]

        with ThreadPoolExecutor(JOBS) as pool:
            got = dict(r for rs in pool.map(one, range(JOBS)) for r in rs)
        assert sorted(got) == list(range(len(some))), path
        write(out / f"replies-{name}.jsonl", [got[i] for i in range(len(some))])
        print(f"{name}: {len(got)} replies")


# Judging, without Lean

def solvable(q: Question) -> bool | None:
    """By an exact solver, if there is one."""
    try:
        import z3  # type: ignore[import-not-found,import-untyped,unused-ignore]
    except ImportError:
        return None
    s: Any = z3.Solver()
    s.set("timeout", 2000)
    ys = [z3.Int(f"y{i}") for i in range(q.n)]
    s.add(*[y >= 0 for y in ys], *[z3.Sum([c * y for c, y in zip(cs, ys, strict=True)]) + k <= 0 for cs, k in q.rows])
    return {"sat": True, "unsat": False}.get(str(s.check()))


def right(q: Question, answer: str) -> bool:
    if answer.startswith("yes"):
        y = ast.literal_eval(answer[4:])
        return len(y) == q.n and min(y, default=0) >= 0 and all(dot(cs, y) + k <= 0 for cs, k in q.rows)
    return solvable(q) is not True


def tables(directory: Path) -> None:
    lost: list[tuple[str, Question, Reply]] = []
    wrong: list[str] = []
    stopped: dict[str, list[Reply]] = defaultdict(list)
    print("| questions | different | reach the second search | it answers | the rule skips | of them answered | answered with the first search's counts |\n| --- | --- | --- | --- | --- | --- | --- |")
    for name in ("m189a", "m199", "m180a", "m188a", "held"):
        by: dict[str, list[tuple[Question, Reply]]] = defaultdict(list)
        for q, r in zip(questions(directory, f"asked-{name}"), read(directory, f"replies-{name}"), strict=True):
            by[q.keys[0].split()[0] if name == "held" else name].append((q, Reply(*r)))
        for family, some in by.items():
            second = [(q, r) for q, r in some if r.second]
            skipped = [(q, r) for q, r in second if r.rule == "true"]
            gone = [(q, r) for q, r in skipped if r.second != "stopped"]
            long = [r for _, r in skipped if r.long != "stopped"]
            lost += [(family, q, r) for q, r in gone]
            wrong += [f"{q.keys[0]}: {a}" for q, r in some for a in (r.first, r.second) if a not in ("", "stopped") and (a == r.second or name == "held") and not right(q, a)]
            for q, r in second:
                for key in q.keys:
                    stopped[key].append(r)
            print(f"| {family} | {len(some)} | {len(second)} | {sum(r.second != 'stopped' for _, r in second)} | {len(skipped)} | {len(gone)} | {len(long)} |")
    print(f"\nWrong answers: {wrong or 'none'}")
    print("\nSkipped by the rule, and answered by the second search:\n")
    for family, q, r in lost:
        print(f"- {q.keys[0]}: `{q.rows}`, {r.second}; the first search: {r.barriers}")
    print("\nHow the first search ended, and what the second one did, for the known requests:\n")
    ends = Counter((re.sub(r" at [^,]*", "", r.barriers), r.second.split()[0], r.rule) for k, rs in stopped.items() if k.startswith(("any ", "value ")) for r in rs)
    for (barriers, answer, rule), count in sorted(ends.items(), key=lambda x: -x[1]):
        print(f"- {count}: {barriers}: {answer}{', skipped' if rule == 'true' else ''}")
    print("\nStep M199's six losses and nine commands with the same work:\n")
    six = ("long_held14", "drawn3", "drawn6", "drawn19", "trap1", "drawn11")
    nine = ("any long_no 8 4 need", "value long_held15 8 4 need", "any long_held16 8 4 need", "value long_held2 8 4 need", "any long_held1 8 4 need", "value long_no 8 4 cap", "value long_held14 8 4 need", "any drawn5 8 4 cap", "value drawn15 8 4 need")
    for key in (*(f"any {x} 8 4 need" for x in six), *nine):
        rs = stopped.get(key, [])
        print(f"- `{key}`: {len(rs)} second searches{''.join(f'; {r.barriers}; then {r.later or r.second}' + (' (skipped)' if r.rule == 'true' else '') for r in rs[:1])}")


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for path in sorted([*out.glob("asked-*.jsonl"), *out.glob("replies-*.jsonl")]):
        (HERE / "data" / f"{path.name}.xz").write_bytes(lzma.compress(path.read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def main(args: list[str]) -> None:
    match args:
        case ["trace", copy, out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            trace(Path(copy).resolve(), Path(out).resolve())
        case ["held", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            held(Path(out).resolve())
        case ["ask", out]:
            ask(Path(out).resolve())
        case ["pack", out]:
            pack(Path(out))
        case ["tables", out]:
            tables(Path(out))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
