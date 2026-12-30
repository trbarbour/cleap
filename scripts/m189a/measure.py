#!/usr/bin/env python3
"""Step M189A: `(changing := x)` with the second search, for queries without alternatives and for the recorded ones. PROTOCOL.md has the rules.

    python3 scripts/m189a/measure.py draw DIR                    # writes wanted.in, once
    python3 scripts/m189a/measure.py ask SIDE WORKTREE DIR       # SIDE is before or now; the groups any and value
    python3 scripts/m189a/measure.py recorded SIDE WORKTREE DIR  # the requests of steps M180A and M188A
    python3 scripts/m189a/measure.py time BEFORE NOW DIR         # two worktrees; three repeats
    python3 scripts/m189a/measure.py pack DIR                    # the records, compressed, into data/
    python3 scripts/m189a/measure.py tables DIR                  # judges without Lean; DIR may be scripts/m189a/data

Build `Cleap.Bridge.NegFind`, `Cleap.Bridge.M188Client` and `Cleap.Bridge.M171Client` in both worktrees first. A file that is finished isn't asked again. JOBS is the number of processes."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
JOBS = int(os.environ.get("JOBS", "3"))
SIDES = ("before", "now")
POINTS = ((8, 4), (8, 1), (4, 1))
NAMES = ("need", "cap")
SIZE = 4
HEAD = """import Cleap.Bridge.NegFind
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.GraphGenPair
open Cleap.Std Cleap.Bridge.NegTable
set_option maxRecDepth 100000
elab "tick " s:str : command => do IO.println s!"TICK\\t{s.getString}\\t{← IO.monoNanosNow}\\t{← IO.getNumHeartbeats}"
"""
NOTHING = "no number helps while the other inputs stay as they are"


def step(name: str, file: str) -> Any:
    path = HERE.parent / name / f"{file}.py"
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"{name}_{file}", path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


QUERIES = step("m189", "queries")


@dataclass(frozen=True)
class Ask:
    group: str
    desk: str
    point: tuple[int, int]
    name: str

    @property
    def key(self) -> str:
        return f"{self.group} {self.desk} {self.point[0]} {self.point[1]} {self.name}"


def declared(d: Any) -> str:
    """The desk with its hard offer alone."""
    n = max(len(cs) for cs, _ in d.rows)
    free = "; ".join(f"let {x} : N := free" for x in ("need", "cap", *(f"x{i}" for i in reversed(range(n)))))
    body = " &> ".join(["atom!(need ≤ 5)", "atom!(2 ≤ cap)", *map(QUERIES.guard, d.rows), "x0"])
    return f"@[logic] def {d.name} : N :=\n  {free}\n  {body}\n#logic_graph {d.name} public need cap\n#logic_neg_table {d.name} rules [guardAtom, letFree, guardsClash]\n"


def request(d: Any, p: tuple[int, int], m: int | None) -> str:
    x = f"({d.name}.input {p[0]} {p[1]})"
    run = f"(⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {d.name}.ctx {d.name}.L)"
    return f"{d.name}.replyAny (Request.any {x}) {run}" if m is None else f"{d.name}.reply (Request.value {x} (.ofNat {m})) {run}"


def wanted() -> dict[str, tuple[int, bool]]:
    """The number that is asked for, and whether the command brought it at (4, 4)."""
    return {n: (int(m), b == "brought") for n, m, b in (x.split("\t") for x in (HERE / "wanted.in").read_text().splitlines())}


def asks(group: str) -> list[Ask]:
    return [Ask(group, d.name, p, n) for d in QUERIES.desks() for p in (POINTS if group == "any" else POINTS[:1]) for n in NAMES]


def write(path: Path, rs: Iterable[dict[str, Any]]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rs))


def records(directory: Path, name: str) -> list[dict[str, Any]]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def lean(worktree: Path, path: Path, some: list[tuple[str, str, str]]) -> list[dict[str, Any]]:
    """Each item is a key, what stands before it, and a command. The reply, the time and the heartbeats of the command."""
    done = path.with_suffix(".jsonl")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    path.write_text(HEAD + "".join(f'{before}tick "{key}"\n{command}\ntick "end"\n' for key, before, command in some))
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=worktree, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    out = []
    # A line that `tick` prints may stand anywhere among a command's own lines, but never inside one.
    parts = re.split(r"(?m)^TICK\t([^\t\n]*)\t(\d+)\t(\d+)\n", ran.stdout)
    for i in range(1, len(parts) - 4, 4):
        key, t0, h0, text = parts[i : i + 4]
        if key != "end":
            assert parts[i + 4] == "end"
            out.append({"key": key, "text": text.strip(), "us": (int(parts[i + 5]) - int(t0)) // 1000, "beats": int(parts[i + 6]) - int(h0)})
    assert [r["key"] for r in out] == [k for k, _, _ in some], path
    write(done, out)
    return out


def items(some: list[Ask]) -> list[tuple[str, str, str]]:
    desks = {d.name: d for d in QUERIES.desks()}
    numbers = wanted()
    out, seen = [], set[str]()
    for a in some:
        d = desks[a.desk]
        out.append((a.key, "" if a.desk in seen else declared(d), f"#logic_neg_find (changing := {a.name}) {request(d, a.point, None if a.group == 'any' else numbers[a.desk][0])}"))
        seen.add(a.desk)
    return out


def chunks(some: list[Ask]) -> list[list[Ask]]:
    names = list(dict.fromkeys(a.desk for a in some))
    return [[a for a in some if a.desk in names[k : k + SIZE]] for k in range(0, len(names), SIZE)]


def ask(side: str, worktree: Path, out: Path) -> None:
    for group in ("any", "value"):
        parts = chunks(asks(group))
        with ThreadPoolExecutor(JOBS) as pool:
            got = list(pool.map(lambda k: lean(worktree, out / f"{group}-{side}-{k:02}.lean", items(parts[k])), range(len(parts))))
        write(out / f"{group}-{side}.jsonl", [r for rs in got for r in rs])
        print(f"{group}, {side}: {sum(map(len, got))} lines")


def draw(out: Path) -> None:
    desks = QUERIES.desks()
    parts = [desks[k : k + SIZE] for k in range(0, len(desks), SIZE)]
    with ThreadPoolExecutor(JOBS) as pool:
        got = [r for rs in pool.map(lambda k: lean(ROOT, out / f"draw-{k:02}.lean", [(d.name, declared(d), f"#logic_neg_find {request(d, (4, 4), None)}") for d in parts[k]]), range(len(parts))) for r in rs]
    lines = []
    for r in got:
        m = re.search(r"(?m)has a result: (\d+)(?:,|$)", r["text"])
        lines.append(f"{r['key']}\t{m[1] if m else 7}\t{'brought' if m else 'chosen'}\n")
    (HERE / "wanted.in").write_text("".join(lines))
    print(Counter(x.split("\t")[2].strip() for x in lines))


def recorded(side: str, worktree: Path, out: Path) -> None:
    """Every reply to the requests of steps M180A and M188A, in their order."""
    m188a = step("m188a", "check")
    m180a = m188a.M180A
    m180a.ROOT = worktree
    for name, cases in (("m180a", m180a.cases()), ("m188a", [c for c, _ in m188a.cases()])):
        # A query's requests stay together, since the first of them declares it.
        blocks: list[list[Any]] = []
        for c in cases:
            if c.declared or not blocks or c.group not in ("random", "steps"):
                blocks.append([])
            blocks[-1].append(c)
        parts = [[c for b in blocks[k::JOBS] for c in b] for k in range(JOBS)]
        directory = out / f"{name}-{side}"
        directory.mkdir(exist_ok=True)

        def part(k: int, directory: Path = directory, parts: list[list[Any]] = parts) -> list[dict[str, Any]]:
            left = iter(m180a.part(directory, k, parts[k]))
            return [{"key": f"{c.key}, {x}", "text": next(left)} for c in parts[k] for x in ("plain", *(n for n, _ in c.lines))]

        with ThreadPoolExecutor(JOBS) as pool:
            got = [r for rs in pool.map(part, range(JOBS)) for r in rs]
        write(out / f"{name}-{side}.jsonl", sorted(got, key=lambda r: str(r["key"])))
        print(f"{name}, {side}: {len(got)} replies")


def timed(before: Path, now: Path, out: Path) -> None:
    some = [a for g in ("any", "value") for a in asks(g) if a.point == POINTS[0]]
    # The declarations of `value` are those of `any`.
    some.sort(key=lambda a: a.desk)
    for k in range(3):
        for side, worktree in (("before", before), ("now", now))[:: 1 if k % 2 == 0 else -1]:
            write(out / f"time-{side}-{k}.jsonl", lean(worktree, out / f"t-{side}-{k}.lean", items(some)))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in [f"{g}-{s}" for g in ("any", "value", "m180a", "m188a") for s in SIDES] + [f"time-{s}-{k}" for s in SIDES for k in range(3)]:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Judging, without Lean


@dataclass(frozen=True)
class Said:
    """One direction: `never`, `exactly n`, `atLeast n`, `enough n` (`least` may be a bound), or `open`."""

    kind: str
    n: int | None = None
    least: int | None = None


def line(text: str, name: str) -> str:
    """The line about the input. It is the last one before the closing line."""
    rows = text.splitlines()
    assert "found by a search over whole numbers" in rows[-1], text
    m = re.fullmatch(rf"{name}(?:, for the result \d+)?: (.*)", rows[-2])
    assert m, text
    return m[1]


def said(rest: str) -> dict[str, Said]:
    """What a line says of `more` and of `less`. A direction that isn't mentioned has no number."""
    out = {"more": Said("never"), "less": Said("never")}
    if rest == NOTHING:
        return out
    if rest.startswith("whether another number helps is undecided"):
        return {"more": Said("open"), "less": Said("open")}
    rest = re.sub(r", by alternative \d of \d", "", rest)
    # "; " also stands between the limits of a stopped search, in brackets.
    for x in re.split(r"; (?![^()]*\))", rest):
        if m := re.fullmatch(r"exactly \d+ (more|less) is enough \((\d+)\)", x):
            out[m[1]] = Said("exactly", int(m[2]))
        elif m := re.match(r"(?:.*, and )?at least \d+ (more|less) is needed \((\d+)\), and whether", x):
            old = out[m[1]]
            out[m[1]] = Said("enough", old.n, int(m[2])) if old.kind == "enough" else Said("atLeast", None, int(m[2]))
        elif m := re.fullmatch(r"\d+ (more|less) is enough \((\d+)\)", x):
            out[m[1]] = Said("enough", int(m[2]))
        elif m := re.match(r"whether (more|less) helps is undecided, since", x):
            out[m[1]] = Said("open")
        else:
            assert x.startswith("whether a smaller change is enough is undecided, since"), rest
    return out


def nearest(a: Ask, holds: bool) -> dict[str, int | None]:
    """The nearest number of the input with a result, in both directions."""
    need, cap = a.point
    if a.name == "need":
        return {"more": None, "less": 5 if holds and cap >= 2 and need > 5 else None}
    return {"more": 2 if holds and need <= 5 and cap < 2 else None, "less": None}


def fits(a: Ask, s: dict[str, Said], holds: bool) -> bool:
    for way, n in nearest(a, holds).items():
        x = s[way]
        up = way == "more"
        match x.kind:
            case "never":
                good = n is None
            case "exactly":
                good = n == x.n
            case "atLeast":
                good = n is None or (x.least is not None and (n >= x.least if up else n <= x.least))
            case "enough":
                good = n is not None and x.n is not None and (n <= x.n if up else n >= x.n) and (x.least is None or (n >= x.least if up else n <= x.least))
            case _:
                good = True
        if not good:
            return False
    return True


def change(a: Said, b: Said, up: bool) -> str:
    if a == b:
        return "same"
    if a.kind in ("exactly", "never"):
        return "LOST"
    if b.kind == "never":
        return "newly proved: no number helps"
    if b.kind == "exactly":
        return "newly exact"
    if a.n is not None and (b.n is None or (b.n > a.n if up else b.n < a.n)):
        return "LOST"
    if a.least is not None and (b.least is None or (b.least < a.least if up else b.least > a.least)):
        return "LOST"
    return "a new or better bound"


def judged(out: Path, group: str) -> bool:
    ends = {d.name: d.end for d in QUERIES.desks()}
    numbers = wanted()
    replies = {s: {r["key"]: r for r in records(out, f"{group}-{s}")} for s in SIDES}
    kinds: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    changed: dict[str, list[str]] = defaultdict(list)
    possible: dict[str, list[bool]] = {}
    for name, end in ends.items():
        number, brought = numbers[name]
        possible[name] = [True] if end == "yes" and (group == "any" or brought) else [False] if end == "no" else [True, False]
        # A result that the command brought is checked by the kernel.
        assert not (brought and end == "no"), name
    wrong, made, caught = [], 0, 0
    some = asks(group)
    for a in some:
        got = {s: said(line(replies[s][a.key]["text"], a.name)) for s in SIDES}
        for s in SIDES:
            for x in got[s].values():
                kinds[re.sub(r"\d.*", "", a.desk).split("_")[0], s][x.kind] += 1
            left = [h for h in possible[a.desk] if fits(a, got[s], h)]
            if left:
                possible[a.desk] = left
            else:
                wrong.append(f"{a.key}, {s}: {got[s]}")
        for w in ("more", "less"):
            c = change(got["before"][w], got["now"][w], w == "more")
            if c != "same":
                changed[c].append(f"{a.desk} {a.point[0]} {a.point[1]} {a.name} {w}")
            # Wrong answers made from right ones have to be noticed.
            x = got["now"][w]
            if len(possible[a.desk]) == 1 and x.kind in ("exactly", "never"):
                for y in [Said("exactly", (x.n or 0) + 1), Said("never") if x.kind == "exactly" else Said("exactly", 0)]:
                    made += 1
                    caught += not fits(a, {**got["now"], w: y}, possible[a.desk][0])
    print(f"## {group}: {len(some)} lines\n")
    for (g, s), found in sorted(kinds.items()):
        print(f"  {g:6} {s:6} " + ", ".join(f"{k} {n}" for k, n in sorted(found.items())))
    for c, xs in changed.items():
        print(f"  {c}: {len(xs)}: {', '.join(xs)}")
    print(f"  wrong: {wrong or 'none'}; wrong answers made from right ones: {made}, noticed {caught}\n")
    return not wrong and "LOST" not in changed and made == caught


def compared(out: Path, name: str) -> None:
    old, new = ({r["key"]: r["text"] for r in records(out, f"{name}-{s}")} for s in SIDES)
    assert old.keys() == new.keys()
    other = [k for k in old if old[k] != new[k]]
    print(f"## {name}: {len(old)} replies, {len(other)} others\n")
    for k in other:
        rows = [(a, b) for a, b in zip(old[k].splitlines(), new[k].splitlines(), strict=True) if a != b]
        print(f"  {k}\n" + "".join(f"    - {a}\n    + {b}\n" for a, b in rows))


def times(out: Path) -> None:
    ms: dict[tuple[str, str], list[float]] = defaultdict(list)
    for s in SIDES:
        for k in range(3):
            for r in records(out, f"time-{s}-{k}"):
                ms[r["key"], s].append(r["us"] / 1000)
    middle = {k: statistics.median(x) for k, x in ms.items()}
    keys = sorted({k for k, _ in middle})
    slow = sorted(((middle[k, "now"] - middle[k, "before"], k) for k in keys), reverse=True)
    print(f"## Times of {len(keys)} commands, medians of three, ms\n")
    print("  " + "; ".join(f"{s}: middle {statistics.median(middle[k, s] for k in keys):.0f}, most {max(middle[k, s] for k in keys):.0f}, all {sum(middle[k, s] for k in keys) / 1000:.1f} s" for s in SIDES))
    print("  more than 100 ms slower: " + (", ".join(f"{k} {middle[k, 'before']:.0f} -> {middle[k, 'now']:.0f}" for d, k in slow if d > 100) or "none"))
    print(f"  more than 100 ms faster: {sum(d < -100 for d, _ in slow)}\n")


def tables(out: Path) -> None:
    good = [judged(out, "any"), judged(out, "value")]
    compared(out, "m180a")
    compared(out, "m188a")
    times(out)
    if not all(good):
        sys.exit("STOP: a line is wrong or lost")


def main(args: list[str]) -> None:
    one: dict[str, Callable[[Path], None]] = {"draw": draw, "pack": pack, "tables": tables}
    match args:
        case [kind, d] if kind in one:
            Path(d).mkdir(parents=True, exist_ok=True)
            one[kind](Path(d).resolve())
        case ["ask" | "recorded" as kind, "before" | "now" as side, worktree, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            (ask if kind == "ask" else recorded)(side, Path(worktree).resolve(), Path(d).resolve())
        case ["time", before, now, d]:
            timed(Path(before).resolve(), Path(now).resolve(), Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
