#!/usr/bin/env python3
"""Step M192: the second change by the quick reader where it can read the query, as PROTOCOL.md describes.

    python3 scripts/m192/run.py ask DIR           # writes DIR/runs.jsonl, one line for each question
    python3 scripts/m192/run.py time DIR          # writes DIR/times.jsonl, one process, five rounds
    python3 scripts/m192/run.py tables FILE [TIMES]  # judges every line without Lean, and prints the report's tables

First `lake build Cleap.Bridge.M172Client Cleap.Bridge.M183Client Cleap.Bridge.M192Client` in the project and `lake build` here.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", os.cpu_count() or 1))
CLIENT = "Cleap.Bridge.M192Client."


def load(name: str) -> Any:
    """Step M183's program, for its questions and its judge."""
    spec = importlib.util.spec_from_file_location(f"{name}_run", HERE.parent / name / "run.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{name}_run"] = module
    spec.loader.exec_module(module)
    return module


M183 = load("m183")
HEAD = M183.HEAD.replace("import Named", "import First")


def fits(p: tuple[int, ...]) -> bool:
    """`shadow`, `clear` and `flat`: some x from 3 on has size + x ≤ lid."""
    size, lid = p
    return size + 3 <= lid


def asks() -> list[Any]:
    """Step M183's 1,966 questions in its order, and then the ones with a name like an input's."""
    out = list(M183.asks())
    points = [(6, 5), (2, 4), (0, 0), (9, 9)]
    questions = [(p, j, b, 1 - j) for p in points for j in (0, 1) for b in (0, 3, 7, 12) if b != p[j]]
    for form in ("shadow", "clear", "flat"):
        out += M183.named("shadow", CLIENT + form, form, ("size", "lid"), fits, questions)
    return out


def command(i: int, a: Any, rounds: int) -> str:
    return str(M183.command(i, a, rounds)).replace("m183_ask", "m192_ask")


def lean(out: Path, name: str, text: str) -> str:
    path = out / f"{name}.lean"
    path.write_text(text)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.out").write_text(r.stdout)
    if r.returncode:
        print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
    return r.stdout


def record(path: Path, chosen: list[tuple[int, Any]], said: str) -> None:
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M192\t") for r in [json.loads(x.removeprefix("M192\t"))]}
    if missing := [a.key for i, a in chosen if i not in replies]:
        sys.exit(f"no line for {len(missing)} questions, first {missing[:3]}")
    path.write_text("".join(json.dumps({"index": i, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} questions")


def ask(out: Path) -> None:
    # The questions about a generated query stay together, since the first of them declares it.
    blocks: list[list[tuple[int, Any]]] = []
    for i, a in enumerate(asks()):
        if a.declared or not blocks or a.group not in ("random", "steps"):
            blocks.append([])
        blocks[-1].append((i, a))
    files = {f"ask{part}": HEAD + "".join(command(i, a, 1) for b in blocks[part::JOBS] for i, a in b) for part in range(JOBS)}
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda f: lean(out, *f), files.items()))
    record(out / "runs.jsonl", list(enumerate(asks())), said)


def time(out: Path) -> None:
    """The questions that step M183 timed, and every eighth with a name like an input's."""
    every = list(enumerate(asks()))
    before = {json.loads(x)["index"] for x in (HERE.parent / "m183" / "times.jsonl").read_text().splitlines()}
    chosen = [x for x in every if x[0] in before] + [x for x in every if x[1].group == "shadow"][::8]
    record(out / "times.jsonl", chosen, lean(out, "time", HEAD + "".join(command(i, a, 5) for i, a in chosen)))


def pair(s: dict[str, Any]) -> tuple[str, str]:
    return s["up"], s["less"]


def tables(path: Path, times: Path | None) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    assert [r["index"] for r in rows] == list(range(len(every)))
    before = [json.loads(x) for x in (HERE.parent / "m183" / "runs.jsonl").read_text().splitlines()]
    wrong: list[str] = []
    kinds: dict[str, Counter[str]] = {}
    forms: dict[tuple[object, ...], set[tuple[str, str]]] = {}
    made = seen = 0
    right = [a.expected() for a in every]
    given: dict[tuple[object, ...], list[int]] = {}
    for i, a in enumerate(every):
        given.setdefault((a.group, a.form, a.today, a.first, a.second), []).append(i)
    for r in rows:
        i, a = r["index"], every[r["index"]]
        assert a.key == r["key"]
        k = kinds.setdefault(a.group, Counter())
        k["asked"] += 1
        k[r["reader"]] += 1
        got = pair(r["new"])
        if r["today"] != "no" or r["reader"] not in ("plain", "named"):
            wrong.append(f"{a.key}: today {r['today']}, reader {r['reader']!r}")
        if (r["reader"] == "plain") != (r["plain"] is not None):
            wrong.append(f"{a.key}: reader {r['reader']}, but the quick one takes it: {r['plain'] is not None}")
        if got != right[i] or not a.settled:
            wrong.append(f"{a.key}: {got}, not {right[i]}, settled {a.settled}")
        if i < len(before) and pair(before[i]["new"]) != got:
            wrong.append(f"{a.key}: {got}, but recorded {pair(before[i]['new'])}")
        for name in ("plain", "named"):
            if r[name] is not None:
                k["the same"] += name == "plain" and pair(r[name]) == got
                if pair(r[name]) != got:
                    wrong.append(f"{a.key}: {got}, but the reader {name} {pair(r[name])}")
        again = ("enough", "enough") if r["again"]["said"] == "yes" else pair(r["again"])
        k["again"] += again == got and r["line"]
        if again != got or not r["line"]:
            wrong.append(f"{a.key}: {got}, but written again {again}, line the same: {r['line']}")
        if a.group == "shadow":
            forms.setdefault((a.today, a.first, a.to, a.second), set()).add(got)
        for other in given[a.group, a.form, a.today, a.first, a.second]:
            if right[other] != right[i]:
                made += 1
                seen += pair(rows[other]["new"]) != right[i]
    print(f"{'group':8s} {'asked':>5s} | {'quick reader':>12s} {'the other':>9s} | {'read by both, the same':>22s} {'the same written again':>22s}")
    total: Counter[str] = Counter()
    for g, k in kinds.items():
        total.update(k)
        print(f"{g:8s} {k['asked']:5d} | {k['plain']:12d} {k['named']:9d} | {k['the same']:22d} {k['again']:22d}")
    print(f"{'all':8s} {total['asked']:5d} | {total['plain']:12d} {total['named']:9d} | {total['the same']:22d} {total['again']:22d}")
    print(f"\n`shadow`, `clear` and `flat` with different answers: {sum(len(x) > 1 for x in forms.values())} of {len(forms)}")
    print(f"answers with another first number, where the truth is another: {made}, noticed: {seen}")
    if times:
        time_table([(every[r["index"]], r) for r in map(json.loads, times.read_text().splitlines())])
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong[:20]))
    if wrong:
        sys.exit(1)


def time_table(rows: list[tuple[Any, dict[str, Any]]]) -> None:
    def ms(s: dict[str, Any]) -> float:
        return float(median(s["us"])) / 1000

    def shown(xs: list[float]) -> str:
        ys = sorted(xs)
        return f"{median(ys):6.0f} {ys[len(ys) * 95 // 100]:6.0f} {ys[-1]:6.0f}"

    large = [(a, r) for a, r in rows if a.group == "M172" and a.form.startswith("desk")]
    groups = [("large desks", large), ("other plain", [(a, r) for a, r in rows if r["plain"] and (a, r) not in large]), ("named sums", [(a, r) for a, r in rows if not r["plain"]])]
    print("\nms, median of five: middle, 95%, slowest")
    for name, mine in groups:
        print(f"  {name} ({len(mine)})")
        print(f"    step M192       {shown([ms(r['new']) for _, r in mine])}")
        if mine[0][1]["plain"]:
            print(f"    step M172       {shown([ms(r['plain']) for _, r in mine])}, step M192 slower by {shown([ms(r['new']) - ms(r['plain']) for _, r in mine])}")
        print(f"    step M183       {shown([ms(r['named']) for _, r in mine])}, step M192 slower by {shown([ms(r['new']) - ms(r['named']) for _, r in mine])}")
    print("\nthe large desks, one by one: step M192, step M172, step M183")
    for a, r in large:
        print(f"  {a.key:32s} {ms(r['new']):5.0f} {ms(r['plain']):5.0f} {ms(r['named']):5.0f}")
    for name in ("plain", "named"):
        slow = [(ms(r["new"]) - ms(r[name]), a.key) for a, r in rows if r[name] and ms(r["new"]) - ms(r[name]) > 100]
        print(f"more than 100 ms slower than the reader {name}: {len(slow)}" + "".join(f"\n  {k}: {d:.0f}" for d, k in slow))


def main(args: list[str]) -> None:
    match args:
        case ["ask", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve())
        case ["time", out]:
            Path(out).mkdir(parents=True, exist_ok=True)
            time(Path(out).resolve())
        case ["tables", path, *times]:
            tables(Path(path), Path(times[0]) if times else None)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
