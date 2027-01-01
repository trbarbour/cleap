#!/usr/bin/env python3
"""Step M217: the second reading of `#logic_neg_find` at a lower price. PROTOCOL.md has the rules.

    python3 scripts/m217/measure.py ask DIR      # every request in three ways, each once; JOBS processes, four unless it is set
    python3 scripts/m217/measure.py again DIR    # each number that a line about a new query recommends, and its nearer neighbour, asked directly
    python3 scripts/m217/measure.py eight DIR    # the eight requests of the brief, all sides, eight rounds; nothing else running
    python3 scripts/m217/measure.py time DIR     # step M211's sample and one of the new queries, three rounds; nothing else running
    python3 scripts/m217/measure.py lines DIR    # step M198A's 2,089 lines with `#m217_find`, against the record
    python3 scripts/m217/measure.py plain DIR    # the 1,818 plain requests that step M202A recorded, the same way; three processes
    python3 scripts/m217/measure.py pack DIR     # the records, compressed, into data/
    python3 scripts/m217/measure.py tables DIR   # DIR may be scripts/m217/data

First `lake build Cleap.Bridge.M217Reply`, and for `lines` the clients that `scripts/m198/Trial.lean` imports. Queries, truth and judge are those of `scripts/m211/measure.py`."""

from __future__ import annotations

import importlib.util
import json
import lzma
import random
import shutil
import statistics
import subprocess
import sys
from collections import Counter
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
ROOT = SCRIPTS.parent
COPY = SCRIPTS / "m217_copy"
Record = dict[str, Any]
THREE = "slow quick tested"


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


CHECK = load("m211a_check", SCRIPTS / "m211a" / "check.py")
M211 = CHECK.study()
Query, Request, way, Y, ys, LOW, HIGH, UP, ADD, SUCC, NEVER, SOMETIMES = (getattr(M211, x) for x in ["Query", "Request", "way", "Y", "ys", "LOW", "HIGH", "UP", "ADD", "SUCC", "NEVER", "SOMETIMES"])
JOBS = M211.JOBS
EIGHT = [
    "m190 two_HMA 2 51 plain",
    "m190 easy_BHA 2 51 plain",
    "m190 two_AMH 2 51 plain",
    "m190 easy_BAH 25 any plain",
    "m190 easy_AHB 2 51 plain",
    "m190 hard_SH 8 13 plain",
    "m190 easy_HAB 2 12 plain",
    "outside value 1 1 change",
]

PRED = "(let z : N := free; atom!(need ≤ z) &> atom!(z ≤ 4) &> (match z with | .zero => N.zero | .succ w => w))"
OTHER = "(let b : N := free; match b with | .zero => N.succ .zero | .succ w => w)"
# Names in names, and names whose values can't be read. None of these was tried before the protocol was fixed. Their truth comes from a loop for each name.
NEW = [
    Query(
        "fresh",
        "deep",
        f"let y : N := (let x : N := {Y}; atom!(x ≤ 3) &> {SUCC} x); {ADD} y y",
        lambda n: {2 * (z + 1) for z in ys(n) if z <= 3},
        (way("z", LOW, HIGH, lambda _, v: v["z"] <= 3, result=lambda v: 2 * v["z"] + 2),),
        M211.ask_("2", "4", "2:6", "2:7"),
    ),
    Query(
        "fresh",
        "fork",
        f"let y : N := {Y}; let w : N := (y <|> {SUCC} y); {ADD} w y",
        lambda n: {r for y in ys(n) for r in (2 * y, 2 * y + 1)},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), way("z", LOW, HIGH, result=lambda v: 2 * v["z"] + 1)),
        M211.ask_("3", "5", "3:7", "3:5"),
    ),
    Query(
        "fresh",
        "skip",
        f"let y : N := {NEVER}; let w : N := (let z : N := free; atom!(z ≤ 2) &> z); let b : N := free; atom!(b = need + 1) &> atom!(b ≤ 5) &> {ADD} b w",
        lambda n: {n + 1 + z for z in range(3)} if n + 1 <= 5 else set(),
        (way("z b", lambda _, v: v["z"] <= 2, lambda n, v: v["b"] == n + 1, lambda _, v: v["b"] <= 5, result=lambda v: v["b"] + v["z"]),),
        M211.ask_("4", "5", "3:6", "3:8"),
    ),
    Query(
        "fresh",
        "inner",
        f"(let y : N := {PRED}; {ADD} y y) <|> (let u : N := {Y}; {SUCC} u)",
        lambda n: {2 * max(z - 1, 0) for z in ys(n)} | {z + 1 for z in ys(n)},
        (None, way("z", LOW, HIGH, result=lambda v: v["z"] + 1)),
        M211.ask_("3", "5", "3:4", "3:7"),
    ),
    Query(
        "fresh",
        "idle_match",
        f"let m : N := {OTHER}; let y : N := {Y}; {ADD} y y <|> (let u : N := {Y}; {ADD} u m)",
        lambda n: {2 * y for y in ys(n)} | {u + m for u in ys(n) for m in UP},
        (way("z", LOW, HIGH, result=lambda v: 2 * v["z"]), None),
        M211.ask_("3", "5", "3:8", "3:2"),
    ),
    Query(
        "fresh",
        "tied",
        f"let y : N := {Y}; let b : N := free; atom!(b = 2 * y + 1) &> {ADD} b y",
        lambda n: {3 * y + 1 for y in ys(n)},
        (way("z b", LOW, HIGH, lambda _, v: v["b"] == 2 * v["z"] + 1, result=lambda v: v["b"] + v["z"]),),
        M211.ask_("3", "5", "3:13", "3:12"),
    ),
    Query(
        "fresh",
        "six",
        f"let y : N := ({Y} <|> (let z : N := free; atom!(z = need + 5) &> z)); {ADD} y y <|> (y <|> {SUCC} y)",
        lambda n: {r for y in ys(n) | {n + 5} for r in (2 * y, y, y + 1)},
        tuple(way("z", *g, result=r) for g in ((LOW, HIGH), (lambda n, v: v["z"] == n + 5,)) for r in (lambda v: 2 * v["z"], lambda v: v["z"], lambda v: v["z"] + 1)),
        M211.ask_("3", "5", "3:9", "3:7"),
    ),
    Query("fresh", "both_match", f"({SOMETIMES}) <|> ({SOMETIMES})", M211.seven, (None, None), M211.ask_("5", "9", "9:7", "10:7")),
    Query(
        "fresh",
        "second",
        f"({SOMETIMES}) <|> ({SUCC} {Y})",
        lambda n: M211.seven(n) | {y + 1 for y in ys(n)},
        (None, None),
        M211.ask_("3", "5", "3:4", "9:7"),
    ),
]
OLD = list(M211.QUERIES)
M211.QUERIES[:] = [*OLD, *NEW]
assert len({q.name for q in M211.QUERIES}) == len(M211.QUERIES)


def line(r: Any, rounds: int, sides: str) -> str:
    return str(r.lean.replace("m211_ask", "m217_ask").replace("ROUNDS", f'{rounds} "{sides}"'))


def run(out: Path, name: str, some: list[Any], rounds: int, sides: str) -> list[Record]:
    text, seen = (HERE / "Trial.lean").read_text() + "\nnamespace M217.Held\n", set[str]()
    for r in some:
        text += "" if r.query.name in seen else r.query.lean
        seen.add(r.query.name)
        text += line(r, rounds, sides)
    path = out / f"{name}.lean"
    path.write_text(text + "\nend M217.Held\n")
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=ROOT, capture_output=True, text=True, check=False)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.split("\t", 1)[1]) for x in ran.stdout.splitlines() if x.startswith("M217\t")]
    assert [x["key"] for x in got] == [r.key for r in some], path
    return got


def save(out: Path, name: str, got: Iterable[Record]) -> None:
    (out / f"{name}.jsonl").write_text("".join(json.dumps(x, ensure_ascii=False) + "\n" for x in got))


def many(out: Path, name: str, rs: list[Any]) -> None:
    parts = M211.shares(rs)
    with ThreadPoolExecutor(JOBS) as pool:
        got = list(pool.map(lambda k: run(out, f"{name}{k:03}", parts[k], 1, THREE), range(len(parts))))
    save(out, name, [x for xs in got for x in xs])


def records(out: Path, name: str) -> dict[str, Record]:
    return {str(k): v for k, v in M211.records(out, name).items()}


def keyed(key: str) -> Any:
    """The request of a key, also one that `requests` hasn't."""
    group, name, need, value, kind = key.split(" ")
    q = next(q for q in M211.QUERIES if (q.group, q.name) == (group, name))
    return Request(q, int(need), None if value == "any" else int(value), kind == "change")


def ask(out: Path) -> None:
    many(out, "ask", M211.requests() + [keyed(k) for k in M211.records(SCRIPTS / "m211" / "data", "again") if k not in M211.by_request()])


def again(out: Path) -> None:
    todo: dict[str, Any] = {}
    for key, x in records(out, "ask").items():
        r = keyed(key)
        if r.query.group != "fresh" or not r.changing:
            continue
        said = M211.read(x["sides"]["quick"]["text"], r.need, len(r.query.ways))
        for name, side in {} if isinstance(said, str) else said.items():
            if side.enough is not None:
                near = side.enough + (-1 if name == "more" else 1)
                for n in (side.enough, *((near,) if side.kind == "exact" else ())):
                    q = Request(r.query, n, r.value, False)
                    todo[q.key] = q
    many(out, "again", list(todo.values()))


def eight(out: Path) -> None:
    save(out, "eight", run(out, "eight", [keyed(k) for k in EIGHT], 8, "slow quick tested never self"))


def time(out: Path) -> None:
    lot = random.Random(217)
    new = []
    for q in NEW:
        mine = [r for r in M211.requests() if r.query is q]
        for changing, n in ((True, 2), (False, 1)):
            some = [r for r in mine if r.changing == changing]
            new += lot.sample(some, min(n, len(some)))
    old = [keyed(k) for k in M211.records(SCRIPTS / "m211" / "data", "time")]
    save(out, "time", run(out, "time", old + new, 3, "slow quick tested self"))


def lines(out: Path) -> None:
    check = load("m198a_check", SCRIPTS / "m198a" / "check.py")
    # A macro is tried before the command, so the same files ask the other command.
    head, rest = check.HEAD.split("open ", 1)
    check.HEAD = f"{head}import Cleap.Bridge.M217Reply\nopen {rest}macro_rules | `(#logic_neg_find (changing := $x) $e) => `(#m217_find (changing := $x) $e)\n"
    check.main([str(out)])


def plain(out: Path) -> None:
    assert not COPY.exists(), COPY
    place = SCRIPTS / "m202a"
    shutil.copytree(place, COPY, ignore=shutil.ignore_patterns(".lake", "data", "__pycache__"))
    try:
        path = COPY / "Before.lean"
        text = path.read_text()
        for a, b in (("import Cleap.Bridge.NegFind\n", "import Cleap.Bridge.M217Reply\n"), ("(← `(command| #logic_neg_find $e))", "(← `(command| #m217_find $e))")):
            assert text.count(a) == 1, a
            text = text.replace(a, b)
        path.write_text(text)
        subprocess.run(["lake", "build"], cwd=COPY, check=True, capture_output=True)
        for what in ("asked", "sweep"):
            subprocess.run([sys.executable, "measure.py", what, str(out)], cwd=COPY, check=True, stdout=subprocess.DEVNULL)
    finally:
        shutil.rmtree(COPY)
    ok = True
    for what in ("asked", "sweep"):
        was, now = (
            {r["key"]: str(r.get("text", r.get("said"))) for r in map(json.loads, t.splitlines()) if r["side"] == "now"}
            for t in (lzma.decompress((place / "data" / f"{what}.jsonl.xz").read_bytes()).decode(), (out / f"{what}.jsonl").read_text())
        )
        assert was.keys() == now.keys()
        ok &= CHECK.compare(f"step M202A's {what}", [(k, was[k], now[k]) for k in was])
    if not ok:
        sys.exit(1)


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in ("ask", "again", "eight", "time"):
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def ms(x: Record, side: str) -> float:
    return float(statistics.median(x["sides"][side]["us"])) / 1000


def tail(xs: list[float]) -> str:
    xs = sorted(xs)
    return f"{statistics.median(xs):.0f}, {xs[int(len(xs) * 0.9)]:.0f}, {xs[-1]:.0f}"


def tables(out: Path) -> None:
    asked, direct, faults = records(out, "ask"), records(out, "again"), list[str]()
    held = {k: str(v["now"]) for name in ("ask", "again") for k, v in M211.records(SCRIPTS / "m211" / "data", name).items()}
    print("## Every request\n\nset | requests | the command's text, with `quick` | with `tested` | the recorded text | another, only in names")
    for group in ("old", "fresh"):
        mine = [k for k in asked if (k.split(" ")[0] == "fresh") == (group == "fresh")]
        text = {k: {s: x["text"] for s, x in asked[k]["sides"].items()} for k in mine}
        for side in ("quick", "tested"):
            faults += [f"{k}: {side} has another text" for k in mine if text[k][side] != text[k]["slow"]]
        kept = [k for k in mine if held.get(k) == text[k]["slow"]]
        renamed = [k for k in mine if k in held and held[k] != text[k]["slow"] and CHECK.named(held[k], text[k]["slow"])]
        if group == "old":
            assert held.keys() == set(mine)
            faults += [f"{k}: not as recorded" for k in mine if k not in kept and k not in renamed]
        print(f"{group} | {len(mine)} | " + " | ".join(str(sum(text[k][s] == text[k]["slow"] for k in mine)) for s in ("quick", "tested")) + f" | {len(kept)} | {len(renamed)}")
    states: Counter[tuple[str, str]] = Counter()
    for key, x in asked.items():
        r, text_ = keyed(key), x["sides"]["quick"]["text"]
        if r.changing:
            said = M211.read(text_, r.need, len(r.query.ways))
            states["old" if r.query.group != "fresh" else "fresh", M211.state(said)] += 1
            faults += [] if isinstance(said, str) else [f"{key}: {f}" for f in M211.judge(r, said)]
    print("\n## The lines about a change\n\n" + "\n".join(f"{g}, {s}: {n}" for (g, s), n in sorted(states.items())))
    truth: Counter[str] = Counter()
    for key, x in [*((k, v) for k, v in asked.items() if k.startswith("fresh") and k.endswith("plain")), *direct.items()]:
        r, said = keyed(key), M211.spoken(x["sides"]["quick"]["text"])
        true = "yes" if M211.true(r.query, r.need, r.value) else "no"
        truth[f"truth {true}, reply {said}"] += 1
        if said not in ("open", true):
            faults.append(f"{key}: truth {true}, reply {said}")
        if len({s["text"] for s in x["sides"].values()}) > 1:
            faults.append(f"{key}: several texts")
    print("\n## The new queries, asked plainly\n\n" + "\n".join(f"{k}: {n}" for k, n in sorted(truth.items())))
    sides = ("slow", "self", "quick", "tested", "never")
    got = records(out, "eight")
    print("\n## The eight, milliseconds, medians of eight rounds\n\nrequest | " + " | ".join(sides) + " | the first round: slow | quick")
    for k, x in got.items():
        print(f"{k} | " + " | ".join(f"{ms(x, s):.0f}" for s in sides) + " | " + " | ".join(f"{x['sides'][s]['us'][0] / 1000:.0f}" for s in ("slow", "quick")))
        if len({x["sides"][s]["text"] for s in ("slow", "quick", "tested")}) > 1:
            faults.append(f"{k}: several texts")
    got = records(out, "time")
    print("\n## The sample, milliseconds: median, ninth tenth, longest; medians of three rounds\n\nset | requests | " + " | ".join(sides[:4]))
    for title in ("change", "plain"):
        for fresh in (False, True):
            mine = [k for k in got if k.endswith(title) and k.startswith("fresh") == fresh]
            print(f"{title}{', new queries' if fresh else ''} | {len(mine)} | " + " | ".join(tail([ms(got[k], s) for k in mine]) for s in sides[:4]))
    for side in ("self", "quick", "tested"):
        diff = {k: ms(x, side) - ms(x, "slow") for k, x in got.items()}
        first = {k: (x["sides"][side]["us"][0] - x["sides"]["slow"]["us"][0]) / 1000 for k, x in got.items()}
        slower = [f"{k} {d:.0f}" for k, d in diff.items() if d > 100]
        print(
            f"\n{side} against slow: median {statistics.median(diff.values()):.0f}, from {min(diff.values()):.0f} to {max(diff.values()):.0f}; more than 20 ms slower: {sum(d > 20 for d in diff.values())}; more than 100 ms slower: {slower or 'none'}; in the first round: {[f'{k} {d:.0f}' for k, d in first.items() if d > 100] or 'none'}"
        )
    print(f"\nFAULTS: {len(faults)}" + "".join(f"\n  {x}" for x in faults[:30]))
    if faults:
        sys.exit(1)


def main(args: list[str]) -> None:
    match args:
        case [("ask" | "again" | "eight" | "time" | "lines" | "plain" | "pack" | "tables") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            {"ask": ask, "again": again, "eight": eight, "time": time, "lines": lines, "plain": plain, "pack": pack, "tables": tables}[what](out)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
