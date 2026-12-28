#!/usr/bin/env python3
"""Step M143A: the tables of the comparison, by the rules of PROTOCOL.md.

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
from typing import Any
from statistics import median

import make

HERE = Path(__file__).resolve().parent
MATRIX = {f"sample|{k}" for k in ("digits:9", "digits:14", "digits:17", "digits:22", "thick:9", "thick:n119")}
ALONE = ("totals", "reasons", "limits")
SETTLED = ("yes", "no")


@dataclass(frozen=True)
class Run:
    file: str
    key: str
    side: str
    start: int
    ms: float
    beats: int
    said: tuple[tuple[bool, str], ...]

    @property
    def text(self) -> str:
        """The words, with one name for the command of step M144."""
        return "\n".join(t for _, t in self.said).replace("#m144_find", "#logic_neg_find")

    @property
    def verdict(self) -> str:
        """`yes` and `no` are answers. The others say how it ended without one."""
        if len(self.said) != 1:
            return "?"
        ((error, _),) = self.said
        text = self.text
        if error:
            if "undecided: the query's table was asked" in text:
                return "both reasons"
            return "limit" if re.search(r"heartbeats|recursion depth|stopped at the", text) else "error"
        body = text.split(":\n", 1)[1] if self.by_table else text
        if body.startswith("has a result"):
            return "yes"
        return "no" if re.match(r"no result|this value is excluded|excluded|certified", body) else "open"

    @property
    def by_table(self) -> bool:
        return self.text.startswith("asked the query's table")

    @property
    def outcome(self) -> str:
        return f"{self.verdict} by the table" if self.by_table else self.verdict


PARTS = ("sweep", "quiet", "files", "pair")
Runs = dict[str, list[Run]]


def lines(directory: Path) -> Iterator[dict[str, Any]]:
    for file in sorted(directory.glob("*.out")):
        assert file.with_suffix(".done").exists(), file
        for line in file.read_text().splitlines():
            if line.startswith("TRIAL\t"):
                yield {"part": directory.name, "file": file.name.split(".")[0], **json.loads(line[6:])}


def runs(every: Iterable[dict[str, Any]]) -> Runs:
    parts: Runs = {p: [] for p in PARTS}
    for r in every:
        parts[r["part"]].append(Run(r["file"], r["key"], r["side"], r["start"], r["us"] / 1000, r["beats"], tuple((m["error"], m["text"]) for m in r["said"])))
    return parts


def sweep(rs: list[Run]) -> dict[str, dict[str, Run]]:
    by: dict[str, dict[str, Run]] = defaultdict(dict)
    for r in rs:
        assert r.side not in by[r.key], (r.key, r.side)
        by[r.key][r.side] = r
    assert all(set(s) == set(make.FIND) for s in by.values())
    return by


def chosen(by: dict[str, dict[str, Run]]) -> set[str]:
    return MATRIX | {k for k, s in by.items() if s["now"].text != s["before"].text or s["now"].ms >= s["before"].ms + 50 or s["before"].ms >= 1000}


def table(by: dict[str, dict[str, Run]]) -> Iterator[str]:
    groups = ["sums", "clients", "hard", "weeks", "sample"]

    def group(r: Run) -> str:
        name = re.sub(r"\d+$", "", r.file)
        return "clients" if name == "places" else name

    for g in groups:
        rs = [s for s in by.values() if group(s["before"]) == g]
        yield f"{g}: {len(rs)} requests"
        for side in make.FIND:
            c = Counter(s[side].outcome for s in rs)
            yield f"  {side:8} {', '.join(f'{n} {o}' for o, n in sorted(c.items()))}; {sum(s[side].ms for s in rs) / 1000:.1f} s"


def sweeps(by: dict[str, dict[str, Run]]) -> Iterator[str]:
    yield "== What is said =="
    yield from table(by)
    for side in (*ALONE, "four", "now"):
        bad = [k for k, s in by.items() if s["before"].verdict in SETTLED and s[side].verdict != s["before"].verdict]
        other = [k for k, s in by.items() if s["before"].verdict in SETTLED and s[side].text != s["before"].text and k not in bad]
        yield f"{side}: answers lost or changed {bad}; the same answer in other words {len(other)}"
    truth = {f"{r.group}|{r.key}": r.truth for r in make.load("m143").everything() if r.truth is not None}
    for side in make.FIND:
        known = [(by[k][side].verdict, t) for k, t in truth.items()]
        yield f"known answers, {side}: {sum(v == ('yes' if t else 'no') for v, t in known)} right, {sum(v in SETTLED and v != ('yes' if t else 'no') for v, t in known)} wrong, of {len(known)}"
    with lzma.open(HERE / "before.jsonl.xz", "rt") as f:
        lines = [json.loads(x.split("\t", 1)[1]) for x in f if x.startswith("BOTH\t")]
    old = {r["key"]: "\n".join(m["text"] for m in r["said"]) for r in lines if r["side"] == "old"}
    differs = [k for k in old if k in by and by[k]["before"].text != old[k]]
    yield f"recorded before any change: {len(old)}, of these here {sum(k in by for k in old)}, with other words {differs}"
    yield "== Changes =="
    for new in ("four", "now"):
        kinds: dict[tuple[str, str, str], list[str]] = defaultdict(list)
        for k, s in by.items():
            if s[new].text != s["before"].text:
                by_which = "+".join(a for a in ALONE if s[a].text == s[new].text) or "together: " + "+".join(a for a in ALONE if s[a].text != s["before"].text)
                kinds[s["before"].outcome, s[new].outcome, by_which].append(k)
        for (o, n, w), ks in sorted(kinds.items()):
            yield f"{new}: {o} -> {n}, by {w}: {len(ks)}: {'; '.join(ks)}"


def quiet(rs: list[Run]) -> Iterator[str]:
    yield "== Quiet =="
    by: dict[str, dict[str, list[Run]]] = defaultdict(lambda: defaultdict(list))
    for r in rs:
        # Six requests were measured with all changes first, and later with the command as it is.
        by[r.key + (", second run" if r.file.startswith("now-") else "")][r.side].append(r)
    ms = {k: {side: median(r.ms for r in rs) for side, rs in s.items()} for k, s in by.items()}
    beats = {k: {side: median(r.beats for r in rs) for side, rs in s.items()} for k, s in by.items()}
    assert all(len(rs) == make.ROUNDS for s in by.values() for rs in s.values())
    for k, s in by.items():
        for side, rs in s.items():
            if len({r.text for r in rs}) != 1:
                yield f"  not the same words in each round: {k} {side}"
    for b in ("again", "four", "now"):
        ks = [k for k in ms if b in ms[k]]
        slow = sorted((k for k in ks if ms[k][b] - ms[k]["before"] > 100), key=lambda k: ms[k]["before"] - ms[k][b])
        fast = [k for k in ks if ms[k]["before"] - ms[k][b] > 100]
        yield f"{b}: {len(ks)} requests, medians of {make.ROUNDS} together {sum(ms[k]['before'] for k in ks) / 1000:.1f} to {sum(ms[k][b] for k in ks) / 1000:.1f} s; more than 100 ms slower {len(slow)}, faster {len(fast)}"
        for k in slow:
            yield f"  {k}: {ms[k]['before']:.0f} to {ms[k][b]:.0f} ms, thousands of heartbeats {beats[k]['before']:.0f} to {beats[k][b]:.0f}, {by[k]['before'][0].outcome} to {by[k][b][0].outcome}"
    for k in sorted(k for k, m in ms.items() if "now" in m):
        yield f"now, {k}: " + ", ".join(f"{side} {ms[k][side]:.0f} ms {beats[k][side]:.0f}k {by[k][side][0].outcome}" for side in ("before", "again", "now"))


def files(rs: list[Run]) -> Iterator[str]:
    yield "== Files =="
    by: dict[tuple[str, str], dict[str, list[Run]]] = defaultdict(lambda: defaultdict(list))
    for r in rs:
        side, where = r.file.split("-")
        by[re.sub(r"\d", "", where), r.key][side].append(r)
    for (where, k), s in by.items():
        last, first = s["last"], s["first"]
        assert len(last) == len(first) == make.ROUNDS
        same = {r.text for r in last} == {r.text for r in first} and len({r.text for r in last}) == 1
        a, b = median(r.ms for r in last), median(r.ms for r in first)
        ends = {side: Counter(r.text.split("\n")[0][:110] if r.verdict in ("limit", "error") else "reply" for r in rs) for side, rs in s.items()}
        yield (f"{where} {k}: thread before {median(r.start for r in last):.0f}k, last {a:.0f} ms {median(r.beats for r in last):.0f}k, first {b:.0f} ms {median(r.beats for r in first):.0f}k"
               f"{', SLOWER' if b - a > 100 else ''}, {'the same bytes' if same else f'different: {dict(ends)}'}")


def pair(rs: list[Run]) -> Iterator[str]:
    yield "== digits:9, in turn =="
    by: dict[str, list[Run]] = defaultdict(list)
    for r in rs:
        by[r.side].append(r)
    for side in make.SHOW:
        yield f"{side}: median {median(r.ms for r in by[side]):.0f} ms, each {[round(r.ms) for r in by[side]]}, {dict(Counter(r.verdict for r in by[side]))}"


def main(args: list[str]) -> None:
    match args:
        case ["quiet", d]:
            print("\n".join(sorted(chosen(sweep(runs(lines(Path(d) / "sweep"))["sweep"])))))
        case ["pack", d]:
            with lzma.open(HERE / "runs.jsonl.xz", "wt") as f:
                f.writelines(json.dumps(r, ensure_ascii=False) + "\n" for p in PARTS for r in lines(Path(d) / p))
        case ["tables"]:
            with lzma.open(HERE / "runs.jsonl.xz", "rt") as f:
                every = runs(map(json.loads, f))
            print("\n".join([*sweeps(sweep(every["sweep"])), *quiet(every["quiet"]), *files(every["files"]), *pair(every["pair"])]))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
