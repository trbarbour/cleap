#!/usr/bin/env python3
"""Step M161: the tables of the comparison, by the rules of PROTOCOL.md.

    summary.py quiet DIR     # the requests for the quiet run, after the sweep
    summary.py pack DIR      # every run into runs.jsonl.xz
    summary.py tables        # the tables, from runs.jsonl.xz; the same as recorded.txt
"""
from __future__ import annotations

import json
import lzma
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path
from statistics import median
from typing import Any

import make

HERE = Path(__file__).resolve().parent
PARTS = ("sweep", "under", "quiet")
SETTLED = ("yes", "no")
MATRIX = {f"sample|{k}" for k in ("digits:9", "digits:14", "digits:17", "digits:22", "thick:9", "purse:0", "crowd:0")}
GROUPS = ("lost", "retry", "control", "value", "total", "even")
OLD: Any = make.load("m143a", "summary")


@dataclass(frozen=True)
class Run:
    file: str
    key: str
    side: str
    limit: int | None
    ms: float
    beats: int
    marks: tuple[tuple[str, float], ...]
    text: str
    verdict: str
    by_table: bool

    @property
    def outcome(self) -> str:
        return f"{self.verdict} by the table" if self.by_table else self.verdict

    def part(self, stage: str) -> float:
        """The milliseconds of a stage of the fast way. After the last mark there is only the message."""
        ends = [t for _, t in self.marks[1:]] + [self.ms]
        return sum(e - t for (s, t), e in zip(self.marks, ends) if s == stage)

    @property
    def table(self) -> float:
        """The milliseconds from the table's first stage on."""
        starts = [t for s, t in self.marks if s not in ("request", "search", "check")]
        return self.ms - starts[0] if starts else 0.0


def run(r: dict[str, Any]) -> Run:
    said = tuple((m["error"], m["text"]) for m in r["said"])
    # Step M143A's reading of the words.
    old = OLD.Run(r["file"], r["key"], r["side"], 0, r["us"] / 1000, r["beats"], said)
    return Run(r["file"], r["key"], r["side"], r["limit"], r["us"] / 1000, r["beats"], tuple((s, t / 1000) for s, t in r["marks"]), old.text, old.verdict, old.by_table)


def lines(directory: Path) -> Iterator[dict[str, Any]]:
    for file in sorted(directory.glob("*.out")):
        assert file.with_suffix(".done").exists(), file
        for line in file.read_text().splitlines():
            if line.startswith("TRIAL\t"):
                yield {"part": directory.name, "file": file.name.split(".")[0], **json.loads(line[6:])}


def pairs(rs: Iterable[Run], sides: tuple[str, ...]) -> dict[tuple[str, int | None], dict[str, Run]]:
    by: dict[tuple[str, int | None], dict[str, Run]] = defaultdict(dict)
    for r in rs:
        assert r.side not in by[r.key, r.limit], (r.key, r.side)
        by[r.key, r.limit][r.side] = r
    assert all(set(s) == set(sides) for s in by.values())
    return by


def chosen(rs: list[Run]) -> set[str]:
    by = {k: s for (k, _), s in pairs(rs, make.SWEEP).items()}
    return MATRIX | {k for k, s in by.items() if k.split("|")[0] in GROUPS and k.split("|")[0] in ("lost", "retry", "control")
                     or s["now"].text != s["last"].text or s["now"].verdict not in SETTLED and s["now"].ms >= 1000}


def group(r: Run) -> str:
    name = re.sub(r"\d+$", "", r.file)
    return {"places": "clients", "own": r.key.split("|")[0], "under": "under"}.get(name, name)


def compare(by: dict[tuple[str, int | None], dict[str, Run]]) -> Iterator[str]:
    """Losses, and every change by its kind."""
    bad = [(k, s["now"].outcome, s["last"].outcome) for k, s in by.items() if s["now"].verdict in SETTLED and s["last"].verdict != s["now"].verdict]
    yield f"  settled answers lost or turned round: {bad}"
    direct = [k for k, s in by.items() if s["now"].verdict in SETTLED and not s["now"].by_table and s["now"].text != s["last"].text]
    yield f"  direct answers in other words: {direct}"
    kinds: dict[tuple[str, str], list[str]] = defaultdict(list)
    for (k, limit), s in by.items():
        if s["now"].text != s["last"].text:
            kinds[s["now"].outcome, s["last"].outcome].append(k if limit is None else f"{k} ({limit})")
    for (a, b), ks in sorted(kinds.items()):
        yield f"  {a} -> {b}: {len(ks)}: {'; '.join(ks)}"


def sweep(rs: list[Run]) -> Iterator[str]:
    by = pairs(rs, make.SWEEP)
    yield f"== Every request once: {len(by)} =="
    for g in dict.fromkeys(group(s["now"]) for s in by.values()):
        some = [s for s in by.values() if group(s["now"]) == g]
        for side in make.SWEEP:
            yield f"  {g:8} {side:4} {len(some):3}: {dict(sorted(Counter(s[side].outcome for s in some).items()))}; {sum(s[side].ms for s in some) / 1000:.1f} s"
    earlier = [s for s in by.values() if group(s["now"]) not in GROUPS]
    for side in make.SWEEP:
        yield f"  step M143A's {len(earlier)}, {side}: yes or no {sum(s[side].verdict in SETTLED for s in earlier)}, directly {sum(s[side].verdict in SETTLED and not s[side].by_table for s in earlier)}"
    truth = {f"{r.group}|{r.key}": r.truth for r in make.m143a.load("m143").everything() if r.truth is not None}
    for side in make.SWEEP:
        known = [(by[k, None][side].verdict, t) for k, t in truth.items()]
        yield f"  known answers, {side}: {sum(v == ('yes' if t else 'no') for v, t in known)} right, {sum(v in SETTLED and v != ('yes' if t else 'no') for v, t in known)} wrong, of {len(known)}"
    yield from compare(by)
    more = sorted(((s["last"].beats - s["now"].beats, k) for (k, _), s in by.items() if s["last"].beats - s["now"].beats > 10), reverse=True)
    yield f"  more than 10 thousand heartbeats more: {more}"


def under(rs: list[Run]) -> Iterator[str]:
    by = pairs(rs, make.SWEEP)
    yield f"== Small limits: {len(by)} =="
    for limit in make.LIMITS:
        some = [s for (_, n), s in by.items() if n == limit]
        for side in make.SWEEP:
            yield f"  {limit:6} {side:4} {len(some):3}: {dict(sorted(Counter(s[side].outcome for s in some).items()))}"
    yield from compare(by)


def quiet(rs: list[Run]) -> Iterator[str]:
    by: dict[str, dict[str, list[Run]]] = defaultdict(lambda: defaultdict(list))
    for r in rs:
        by[r.key][r.side].append(r)
    assert all(set(s) == set(make.QUIET) and all(len(x) == make.ROUNDS for x in s.values()) for s in by.values())
    yield f"== Quiet: {len(by)} requests, medians of {make.ROUNDS} =="
    for k, s in by.items():
        yield from (f"  not the same words in each round: {k} {side}" for side, x in s.items() if len({r.text for r in x}) != 1)
    ms = {k: {side: median(r.ms for r in x) for side, x in s.items()} for k, s in by.items()}
    beats = {k: {side: median(r.beats for r in x) for side, x in s.items()} for k, s in by.items()}
    for side in make.QUIET:
        yield f"  {side}: all medians together {sum(m[side] for m in ms.values()) / 1000:.1f} s"
    for side in ("again", "last"):
        for k in ms:
            if ms[k][side] - ms[k]["now"] > 100:
                yield f"  more than 100 ms slower, {side}: {k}: {ms[k]['now']:.0f} -> {ms[k][side]:.0f} ms, thousands of heartbeats {beats[k]['now']:.0f} -> {beats[k][side]:.0f}"
    yield "  each: all ms now, again, last; thousands of heartbeats now, last; then for now and last: search, reading and check, table"
    for k, s in by.items():
        def of(side: str) -> str:
            return "/".join(f"{median(x):.0f}" for x in ([r.part("search") for r in s[side]], [r.part("check") for r in s[side]], [r.table for r in s[side]]))
        yield f"    {k}: {ms[k]['now']:.0f} {ms[k]['again']:.0f} {ms[k]['last']:.0f}; {beats[k]['now']:.0f} {beats[k]['last']:.0f}; {of('now')} {of('last')}; {s['now'][0].outcome} -> {s['last'][0].outcome}"


def main(args: list[str]) -> None:
    match args:
        case ["quiet", d]:
            print("\n".join(sorted(chosen([run(r) for r in lines(Path(d) / "sweep")]))))
        case ["pack", d]:
            with lzma.open(HERE / "runs.jsonl.xz", "wt") as f:
                f.writelines(json.dumps(r, ensure_ascii=False) + "\n" for p in PARTS for r in lines(Path(d) / p))
        case ["tables"]:
            every: dict[str, list[Run]] = {p: [] for p in PARTS}
            with lzma.open(HERE / "runs.jsonl.xz", "rt") as f:
                for line in f:
                    r = json.loads(line)
                    every[r["part"]].append(run(r))
            print("\n".join([*sweep(every["sweep"]), *under(every["under"]), *quiet(every["quiet"])]))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
