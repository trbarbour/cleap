#!/usr/bin/env python3
"""Step M209: repeated questions, with and without a memo. PROTOCOL.md has the rules.

    python3 scripts/m209/measure.py ask DIR       # both searches for every request of step M198; JOBS processes, four unless it is set
    python3 scripts/m209/measure.py time DIR      # after ask: the lines with a repeat, and as many without, one process, three rounds
    python3 scripts/m209/measure.py again DIR     # after time: the lines that were more than 100 ms slower or faster, eight rounds
    python3 scripts/m209/measure.py pack DIR      # the records, compressed, into data/
    python3 scripts/m209/measure.py tables DIR    # the counts; DIR may be scripts/m209/data
    python3 scripts/m209/measure.py baseline      # the 242 repeated stops of step M198's record, line by line
    python3 scripts/m209/measure.py keys          # from step M198's record: what a key needs

First `lake build` here. A file that is finished isn't asked again."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = int(os.environ.get("JOBS", "4"))
ROUNDS = 3
Record = dict[str, Any]


def study() -> Any:
    spec = importlib.util.spec_from_file_location("m198_measure", HERE.parent / "m198" / "measure.py")
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


M198 = study()


def lean(out: Path, name: str, some: list[Any], turn: int) -> list[Record]:
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    text, seen = M198.HEAD, set[str]()
    for r in some:
        text += ("" if r.declared in seen else r.declared) + f'm209 "{r.key}" {len(r.names)} "{r.settings}" {turn} {r.lean}\n'
        seen.add(r.declared)
    path.write_text(text)
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    got = [json.loads(x.removeprefix("M209\t")) for x in ran.stdout.splitlines() if x.startswith("M209\t")]
    if ran.returncode or len(got) != sum(len(r.names) * len(r.settings.split(",")) for r in some):
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    done.write_text("".join(json.dumps(r) + "\n" for r in got))
    return got


def write(path: Path, rows: list[Record]) -> None:
    path.write_text("".join(json.dumps(r) + "\n" for r in rows))


def ask(out: Path) -> None:
    rs = M198.requests()
    small = [r for r in rs if r.settings == M198.SMALL]
    parts = [*M198.chunks(small, 40), *M198.chunks([r for r in rs if r.settings != M198.SMALL], 8)]
    order = sorted(range(len(parts)), key=lambda k: parts[k][0].settings == M198.SMALL)
    with ThreadPoolExecutor(JOBS) as pool:
        got = dict(zip(order, pool.map(lambda k: lean(out, f"ask{k:03}", parts[k], 0), order), strict=True))
    write(out / "asked.jsonl", [r for k in range(len(parts)) for r in got[k]])


def repeats(r: Record) -> int:
    return sum(r[s]["asked"] - r[s]["searched"] for s in ("up", "less")) if r["said"] == "no" else 0


def timed(out: Path) -> None:
    asked = [r for r in records(out, "asked") if r["setting"] == "command" and r["said"] == "no"]
    with_ = list(dict.fromkeys(r["key"] for r in asked if repeats(r)))
    groups = Counter(k.split()[0] for k in with_)
    without: list[str] = []
    for r in asked:
        g = r["key"].split()[0]
        if groups[g] and r["key"] not in with_ and r["key"] not in without:
            without.append(r["key"])
            groups[g] -= 1
    some = [r for r in M198.requests() if r.key in {*with_, *without}]
    for k in range(ROUNDS):
        write(out / f"time-{k}.jsonl", lean(out, f"time{k}", some, k))


AGAIN = ("choice drawn2 (8, 4)", "choice drawn3 (8, 4)", "choice long_held15 (8, 4)", "choice long_held15 (13, 2)")


def again(out: Path) -> None:
    some = [r for r in M198.requests() if r.key in AGAIN]
    write(out / "again.jsonl", [r for k in range(8) for r in lean(out, f"again{k}", some, k)])


NAMES = ("asked", *(f"time-{k}" for k in range(ROUNDS)), "again")


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def records(directory: Path, name: str) -> list[Record]:
    plain = directory / f"{name}.jsonl"
    text = plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def tables(out: Path) -> None:
    counts: dict[tuple[str, str], Counter[str]] = defaultdict(Counter)
    different: list[str] = []
    for r in records(out, "asked"):
        c = counts[r["key"].split()[0], r["setting"]]
        c["lines"] += 1
        if r["said"] != "no":
            continue
        for s in ("up", "less"):
            d = r[s]
            c["questions"] += d["asked"]
            c["looked up"] += d["asked"] - d["searched"]
            c["directions with one"] += d["asked"] != d["searched"]
            if not d["same"]:
                different.append(f"{r['key']}, {r['name']}, {r['setting']}, {s}")
    columns = ("lines", "questions", "looked up", "directions with one")
    print(f"{'requests':16s} " + " ".join(f"{x:>20s}" for x in columns))
    for (g, s), c in counts.items():
        print(f"{g + ' ' + s:16s} " + " ".join(f"{c[x]:20d}" for x in columns))
    print(f"different: {len(different)} " + " ".join(different[:10]))
    rounds: dict[tuple[str, str], list[Record]] = defaultdict(list)
    for k in range(ROUNDS):
        for r in records(out, f"time-{k}"):
            if r["said"] == "no":
                rounds[r["key"], r["name"]].append(r)
    print(f"\nTimes of the search for both directions, medians of {ROUNDS}, ms; allocations in thousand heartbeats")
    for word, some in (("with a repeat", True), ("without", False)):
        us, beats, slower = [], [], []
        for (key, name), rs in rounds.items():
            if (repeats(rs[0]) > 0) != some:
                continue
            a, b = (statistics.median(r["up"]["us"][i] + r["less"]["us"][i] for r in rs) / 1000 for i in (0, 1))
            us.append((a, b))
            beats.append(tuple(sum(rs[0][s]["beats"][i] for s in ("up", "less")) / 1e6 for i in (0, 1)))
            if b - a > 100:
                slower.append(f"{key} {name} {a:.0f} -> {b:.0f}")
        if us:
            print(f"{word}: {len(us)} lines, {sum(a for a, _ in us):.0f} -> {sum(b for _, b in us):.0f}, middle {statistics.median(a for a, _ in us):.0f} -> {statistics.median(b for _, b in us):.0f}; most saved {max(a - b for a, b in us):.0f}; heartbeats {sum(a for a, _ in beats):.1f} -> {sum(b for _, b in beats):.1f}; more than 100 ms slower: {', '.join(slower) or 'none'}")
    print("\nAgain, medians of eight rounds, ms")
    more: dict[str, list[Record]] = defaultdict(list)
    for r in records(out, "again"):
        if r["said"] == "no" and r["name"] == "need":
            more[r["key"]].append(r)
    for key, rs in more.items():
        a, b = ([sum(r[s]["us"][i] for s in ("up", "less")) / 1000 for r in rs] for i in (0, 1))
        print(f"{key:28s} {statistics.median(a):6.0f} -> {statistics.median(b):6.0f}, slower in {sum(y > x for x, y in zip(a, b, strict=True))} of {len(rs)}; looked up {repeats(rs[0])}")
    if different:
        sys.exit("STOP")


PARTS = ("alternative", "direction", "requested value", "today's number", "limits", "range")


def keys() -> None:
    """Pairs of questions of step M198's record that agree in all parts of the key but one."""
    answers: dict[tuple[Any, ...], str] = {}
    today: dict[str, Any] = {r.key: (r.query, r.value, r.today) for r in M198.requests()}
    for r in M198.records(HERE.parent / "m198" / "data", "asked"):
        if r["said"] != "no":
            continue
        query, value, point = today[r["key"]]
        for s in ("up", "less"):
            for w, qs in enumerate(r[s].get("asked", [])):
                for q in qs:
                    # The query and the input that changes are the same for every pair: only the parts of the key differ.
                    k = (r["key"].split()[0], query, r["name"], w, s, value, point, r["setting"], q["range"])
                    end = json.dumps([q["end"], q.get("at"), q.get("says")])
                    assert answers.setdefault(k, end) == end, "the same question with two answers"
    print(f"{len(answers)} different questions; pairs that agree in all but one part, and those with another answer")
    for i, part in enumerate(PARTS, 3):
        groups: dict[tuple[Any, ...], list[str]] = defaultdict(list)
        for k, end in answers.items():
            groups[(*k[:i], *k[i + 1 :])].append(end)
        pairs = sum(len(x) * (len(x) - 1) // 2 for x in groups.values())
        agree = sum(n * (n - 1) // 2 for x in groups.values() for n in Counter(x).values())
        print(f"{part:16s} {pairs:8d} {pairs - agree:8d}")


def baseline() -> None:
    """The questions that one alternative was asked again, in step M198's record."""
    counts: dict[str, Counter[str]] = defaultdict(Counter)
    lines: list[str] = []
    for r in M198.records(HERE.parent / "m198" / "data", "asked"):
        if r["said"] != "no":
            continue
        for s in ("up", "less"):
            stops: list[str] = []
            for w, qs in enumerate(r[s].get("asked", []), 1):
                first: dict[str, str] = {}
                for q in qs:
                    end = json.dumps([q["end"], q.get("at"), q.get("says")])
                    if (range_ := str(q["range"])) not in first:
                        first[range_] = end
                        continue
                    assert first[range_] == end, "the same question with two answers"
                    counts[r["setting"]][q["end"]] += 1
                    if q["end"] == "stopped":
                        stops.append(f"alternative {w} range {range_}")
            if stops:
                lines.append(f"{r['key']}, {r['name']}, {r['setting']}, {s}: {'; '.join(stops)}")
    print("\n".join(lines))
    for setting, c in counts.items():
        print(f"{setting:10s} " + ", ".join(f"{n} {end}" for end, n in sorted(c.items())))
    print(f"repeated stops: {sum(c['stopped'] for c in counts.values())}")


def main(args: list[str]) -> None:
    match args:
        case ["baseline"]:
            baseline()
        case ["keys"]:
            keys()
        case [("ask" | "time" | "again" | "pack" | "tables") as kind, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"ask": ask, "time": timed, "again": again, "pack": pack, "tables": tables}[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
