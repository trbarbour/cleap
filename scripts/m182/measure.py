#!/usr/bin/env python3
"""Step M182: a small second search after a missed division. PROTOCOL.md has the rules.

    python3 scripts/m182/measure.py alone DIR           # new and older requests, five settings of the search alone; three processes
    python3 scripts/m182/measure.py command DIR         # the requests with such a miss, and some others, as queries in the private copy of the command; three processes
    python3 scripts/m182/measure.py asked DIR           # steps M170's and M174's requests in that copy; three processes
    python3 scripts/m182/measure.py sweep DIR           # step M143A's requests; three processes
    python3 scripts/m182/measure.py under DIR           # small heartbeat limits; three processes
    python3 scripts/m182/measure.py time DIR REPEAT     # the search alone and the copy, where a second search ran; one process; REPEAT is 0 to 2
    python3 scripts/m182/measure.py pack DIR            # every record, compressed, into data/
    python3 scripts/m182/measure.py tables DIR          # the tables of the report; DIR may be scripts/m182/data

First `lake build` here. Each kind reads the records of those above it."""

from __future__ import annotations

import importlib.util
import json
import lzma
import random
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import batched
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
JOBS = 3
SEED, OLD = 1821, 1752
SETTINGS = ("written", "now", "easy", "once", "retry")
LIMITS = (1000, 2000, 5000, 10_000, 20_000, 50_000)
Record = dict[str, Any]


def load(name: str, path: Path) -> Any:
    sys.path.append(str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# The records


def write(path: Path, rs: Iterable[Record]) -> None:
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rs))


def read(directory: Path, name: str) -> str:
    plain = directory / name
    return plain.read_text() if plain.exists() else lzma.decompress((directory / f"{name}.xz").read_bytes()).decode()


def records(directory: Path, name: str) -> list[Record]:
    return [json.loads(x) for x in read(directory, f"{name}.jsonl").splitlines()]


@dataclass(frozen=True)
class Run:
    """One setting's run: `y`, `n` or `-`, then the letters of what stopped it."""

    said: str
    us: int
    beats: int

    @property
    def open(self) -> bool:
        return self.said[0] == "-"

    @property
    def missed(self) -> bool:
        """`M182Retry.missed`."""
        return self.open and "d" in self.said and not {"p", "t"} & set(self.said)


def row(line: str) -> tuple[str, dict[str, Run]]:
    name, *cells = line.split("\t")
    assert len(cells) == 3 * len(SETTINGS), line
    return name, {s: Run(said, int(us), int(beats)) for s, (said, us, beats) in zip(SETTINGS, batched(cells, 3), strict=True)}


def alone_rows(directory: Path) -> dict[str, dict[str, Run]]:
    return dict(map(row, read(directory, "alone.tsv").splitlines()))


# The search alone


def generated(out: Path) -> dict[str, str]:
    """Each request's line, under the name of its set."""

    def said(*args: object) -> list[str]:
        return subprocess.run([sys.executable, "-B", *map(str, args)], check=True, capture_output=True, text=True).stdout.splitlines()

    def asked(seed: int) -> list[str]:
        subprocess.run([sys.executable, "-B", str(HERE.parent / "m135" / "asked.py"), str(out / f"asked{seed}"), str(seed), "250"], check=True)
        return [x for p in sorted((out / f"asked{seed}").glob("*.in")) for x in p.read_text().splitlines()]

    sets = {
        "new": said(HERE.parent / "m155" / "mixed.py", SEED, 1500),
        "new common": said(HERE.parent / "m175" / "needed.py", SEED, 1000),
        "new plain": asked(SEED),
        "seen": said(HERE.parent / "m155" / "mixed.py", OLD, 1500),
        "lost": [x for name in ("lost", "held") for x in (HERE.parent / "m155" / f"{name}.in").read_text().splitlines()],
    }
    lines = {f"{s}|{x.split('\t', 1)[0]}": x.split("\t", 1)[1] for s, xs in sets.items() for x in xs}
    return lines


def lines(out: Path) -> dict[str, str]:
    path = out / "requests.in"
    if not path.exists():
        path.write_text("".join(f"{k}\t{v}\n" for k, v in generated(out).items()))
    return dict(x.split("\t", 1) for x in path.read_text().splitlines())


def orders(out: Path, name: str, some: list[tuple[str, str]]) -> str:
    path = out / f"{name}.in"
    path.write_text("".join(f"{k}\t{v}\n" for k, v in some))
    r = subprocess.run([HERE / ".lake" / "build" / "bin" / "orders", path], capture_output=True, text=True, check=False)
    if r.returncode:
        sys.exit(f"STOP: {name}: {r.stderr}")
    return r.stdout


def alone(out: Path) -> None:
    every = list(lines(out).items())
    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lambda k: orders(out, f"alone-{k}", every[k::JOBS]), range(JOBS)))
    (out / "alone.tsv").write_text(said)


# The private copy of the command


def as_query(key: str, line: str) -> tuple[str, str]:
    """The declarations and the answer. The rows have the innermost unknown first, and the result is `x0`."""
    n, guards = line.split("\t")
    q = "q_" + "".join(c if c.isalnum() else "_" for c in key)
    free = "; ".join(f"let x{i} : N := free" for i in reversed(range(int(n))))
    body = " &> ".join([*map(QUERIES.guard, guards.split(";")), "x0"])
    return (
        f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{QUERIES.TABLE}]\n",
        f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))",
    )


def chosen(out: Path) -> list[str]:
    """The requests with a miss that the second search is for, those that the division of step M174 lost, and 60 others that were left open."""
    rows = alone_rows(out)
    first = [k for k, r in rows.items() if r["now"].missed or (r["now"].open and not r["written"].open)]
    others = [k for k, r in rows.items() if r["now"].open and k not in set(first)]
    return sorted([*first, *random.Random(SEED).sample(others, min(60, len(others)))])


def trials(out: Path, name: str, files: Iterable[tuple[str, str]], jobs: int = JOBS) -> list[Record]:
    directory = out / name
    directory.mkdir(exist_ok=True)

    def one(file: tuple[str, str]) -> list[Record]:
        path = directory / f"{file[0]}.lean"
        path.write_text(file[1])
        r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
        path.with_suffix(".log").write_text(r.stdout + r.stderr)
        if r.returncode:
            sys.exit(f"{path}: {(r.stdout + r.stderr)[-3000:]}")
        got = [json.loads(x.removeprefix("TRIAL\t")) for x in r.stdout.splitlines() if x.startswith("TRIAL\t")]
        assert got, path
        return got

    with ThreadPoolExecutor(jobs) as pool:
        return [r for rs in pool.map(one, files) for r in rs]


def written(keys: list[str], out: Path, name: str, ask: str, size: int) -> Iterator[tuple[str, str]]:
    """Files with some queries each. In `ask`, `KEY`, `TURN` and `TERM` are replaced."""
    every = lines(out)
    for i, some in enumerate(batched(enumerate(keys), size)):
        parts = [(as_query(k, every[k]), k, turn) for turn, k in some]
        yield f"{name}{i:03}", MAKE.HEAD + "".join(d + ask.replace("KEY", MAKE.quoted(k)).replace("TURN", str(turn)).replace("TERM", a) for (d, a), k, turn in parts)


def command(out: Path) -> None:
    write(out / "command.jsonl", trials(out, "command", written(chosen(out), out, "c", 'trial KEY TURN alone "now,retry" TERM\n', 8)))


def asked(out: Path) -> None:
    m170a = load("m170a_measure", HERE.parent / "m170a" / "measure.py")
    rs = list(m170a.requests().items())
    files = []
    for k in range(JOBS):
        part = rs[k::JOBS]
        body = "".join(r.at_place([f'trial {MAKE.quoted(key)} {i} alone "now,retry" {r.term}']) for i, (key, r) in enumerate(part))
        files.append((f"a{k}", "import Trial\n" + "".join(f"import {x}\n" for x in sorted({"HeldAny", "HeldNames", *(r.module for _, r in part)})) + body))
    write(out / "asked.jsonl", trials(out, "asked", files))


def sweep(out: Path) -> None:
    ask = MAKE.asking(("now", "retry"), 1, "alone", lambda _: True)
    inputs = out / "inputs"  # that step's program writes its requests here
    inputs.mkdir(exist_ok=True)
    write(out / "sweep.jsonl", trials(out, "sweep", [*MAKE.sums(ask), *MAKE.clients(ask), *MAKE.samples(inputs, ask, 7)]))


def under(out: Path) -> None:
    """Step M161's 17 requests with small limits, and of `command` at most 30 with a second search that the table answers, and 20 that the second search answers."""
    rs = by_key(records(out, "command"))
    searched = [k for k, r in rs.items() if r["now"]["missed"]]
    table = [k for k in searched if settled(r := rs[k]["now"]) and not by_search(r)]
    found = [k for k in searched if by_search(rs[k]["retry"])]
    dice = random.Random(SEED)
    keys = sorted({*dice.sample(table, min(30, len(table))), *dice.sample(found, min(20, len(found)))})
    ask = "".join(f'trial_under {limit} KEY TURN "now,retry" TERM\n' for limit in LIMITS)
    m161 = load("m161_make", HERE.parent / "m161" / "make.py")
    m161.SWEEP = ("now", "retry")
    write(out / "under.jsonl", trials(out, "under", [*((f"s{i}", t) for i, (_, t) in enumerate(m161.under(out / "inputs"))), *written(keys, out, "u", ask, 4)]))


def timed(out: Path, repeat: int) -> None:
    every = lines(out)
    keys = [k for k, r in alone_rows(out).items() if r["now"].missed and k.startswith("new")]
    (out / f"time-alone-{repeat}.tsv").write_text(orders(out, f"time-alone-{repeat}", [(k, every[k]) for k in keys]))
    keys = sorted(random.Random(SEED).sample(keys, 100))  # all of them would take an hour and a half
    ask = f'trial KEY {repeat}TURN alone "now,again,retry" TERM\n'
    [(name, body)] = written(keys, out, "t", ask, 1000)
    at = body.index("trial ")
    first = body[at : body.index("\n", at) + 1]  # asked twice, and the first time isn't counted
    write(out / f"time-{repeat}.jsonl", trials(out, f"time-{repeat}", [(name, body[:at] + first + body[at:])], 1)[3:])


# Reading the replies


def text(r: Record) -> str:
    return "\n".join(m["text"] for m in r["said"])


def by_search(r: Record) -> bool:
    return settled(r) and not text(r).startswith("asked the query's table")


def settled(r: Record) -> bool:
    return not any(m["error"] for m in r["said"]) and "undecided" not in text(r)


def verdict(r: Record) -> str:
    """`y`, `n` or `-`: the first line that says it, without the witness."""
    if not settled(r):
        return "-"
    said = [x for x in text(r).splitlines() if not x.startswith("asked the query's table")]
    yes = any(x.startswith(("has a result", "this value is a result", "the value is a result", "it has this value")) for x in said)
    no = any(x.startswith(("no result", "this value is excluded", "certified: ", "excluded: ", "unattainable: ")) or "no result" in x for x in said[:2])
    return "y" if yes and not no else "n" if no and not yes else "?"


def by_key(rs: Iterable[Record]) -> dict[str, dict[str, Record]]:
    out: dict[str, dict[str, Record]] = defaultdict(dict)
    for r in rs:
        out[r["key"] if r["limit"] is None else f"{r['key']}|{r['limit']}"][r["side"]] = r
    return out


MAKE = load("m143a_make", HERE.parent / "m143a" / "make.py")
QUERIES = load("m135b_queries", HERE.parent / "m135b" / "queries.py")


# The tables


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    names = ["alone.tsv", *(f"{x}.jsonl" for x in ("command", "asked", "sweep", "under")), *(f"time-alone-{k}.tsv" for k in range(3)), *(f"time-{k}.jsonl" for k in range(3))]
    for name in names:
        (data / f"{name}.xz").write_bytes(lzma.compress((out / name).read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def spread(xs: list[float]) -> str:
    xs = sorted(xs)
    return f"median {statistics.median(xs):.0f}, 95% {xs[int(0.95 * (len(xs) - 1))]:.0f}, most {xs[-1]:.0f} ms"


def table_alone(out: Path) -> None:
    rows = alone_rows(out)
    for s in dict.fromkeys(k.split("|")[0] for k in rows):
        rs = {k: r for k, r in rows.items() if k.split("|")[0] == s}
        print(f"\n{s}: {len(rs)} requests")
        for setting in SETTINGS:
            gains = sum(r["now"].open and not r[setting].open for r in rs.values())
            losses = [k for k, r in rs.items() if not r["now"].open and r[setting].open]
            print(f"  {setting:8}{sum(r[setting].open for r in rs.values()):6} open, {gains:4} gained, {len(losses):3} lost, {sum(r[setting].us for r in rs.values()) / 1e6:7.1f} s, {sum(r[setting].beats for r in rs.values()) / 1e3:8.0f} million heartbeats")
        missed = {k: r for k, r in rs.items() if r["now"].missed}
        print(f"  a second search ran {len(missed)} times, and both stopped {sum(r['retry'].open for r in missed.values())} times; answers {dict(Counter(r['retry'].said for r in missed.values() if not r['retry'].open))}")
        print("  what stopped `now`:", dict(Counter(r["now"].said for r in rs.values() if r["now"].open).most_common()))
        print("  `easy` answers and `retry` doesn't:", [k for k, r in rs.items() if r["retry"].open and not r["easy"].open])
        for k, r in rs.items():
            if r["now"].open and not r["written"].open:
                print(f"  lost by the division of step M174: {k}, {r['written'].said}; with the second search {r['retry'].said}")


def table_replies(out: Path, name: str) -> None:
    rs = by_key(records(out, name))
    print(f"\n{name}: {len(rs)} requests, a second search in {sum(r['now']['missed'] for r in rs.values())}")
    how = Counter((("search" if by_search(r["now"]) else "table" if settled(r["now"]) else "open"), ("search" if by_search(r["retry"]) else "table" if settled(r["retry"]) else "open")) for r in rs.values())
    for (a, b), count in sorted(how.items()):
        print(f"  {a:7}-> {b:7}{count:5}")
    print("  verdicts:", dict(Counter(verdict(r["now"]) + verdict(r["retry"]) for r in rs.values())))
    for k, r in rs.items():
        a, b = verdict(r["now"]), verdict(r["retry"])
        if a != b:
            print(f"  {'GAINED' if a == '-' else 'LOST' if b == '-' else 'CONTRADICTION'}: {k}: {a} -> {b}, {r['now']['us'] // 1000} -> {r['retry']['us'] // 1000} ms")
        elif not r["now"]["missed"] and text(r["now"]) != text(r["retry"]):
            print(f"  ANOTHER TEXT without a second search: {k}")


def table_under(out: Path) -> None:
    rs = by_key(records(out, "under"))
    print(f"\nunder: {len({k.rsplit('|', 1)[0] for k in rs})} requests with small limits (as in `maxHeartbeats`)")
    for limit in LIMITS:
        some = {k: r for k, r in rs.items() if k.endswith(f"|{limit}")}
        print(f"  {limit:6}: settled {sum(settled(r['now']) for r in some.values())} now, {sum(settled(r['retry']) for r in some.values())} with a second search")
        for word, before, after in (("lost", "now", "retry"), ("gained", "retry", "now")):
            print(f"          {word}: {[k.rsplit('|', 1)[0] for k, r in some.items() if settled(r[before]) and not settled(r[after])]}")
    print("  contradictions:", [k for k, r in rs.items() if {verdict(r["now"]), verdict(r["retry"])} == {"y", "n"}])


def table_time(out: Path) -> None:
    alone_runs = [dict(map(row, read(out, f"time-alone-{repeat}.tsv").splitlines())) for repeat in range(3)]
    print(f"\ntime, the search alone: medians of three, {len(alone_runs[0])} new requests with a second search")
    for s in SETTINGS:
        ms = [statistics.median(a[k][s].us for a in alone_runs) / 1000 for k in alone_runs[0]]
        print(f"  {s:8}{sum(ms) / 1000:6.1f} s; {spread(ms)}")
    extra = [statistics.median(a[k]["retry"].us - a[k]["now"].us for a in alone_runs) / 1000 for k in alone_runs[0]]
    print(f"  the second search: {spread(extra)}")
    runs: dict[tuple[str, str], list[Record]] = defaultdict(list)
    for repeat in range(3):
        for r in records(out, f"time-{repeat}"):
            runs[r["key"], r["side"]].append(r)
    keys = sorted({k for k, _ in runs})
    us = {x: statistics.median(r["us"] for r in rs) / 1000 for x, rs in runs.items()}
    beats = {x: statistics.median(r["beats"] for r in rs) for x, rs in runs.items()}
    print(f"\ntime, the private copy of the command: medians of three, {len(keys)} requests")
    for s in ("now", "again", "retry"):
        print(f"  {s:8}{sum(us[k, s] for k in keys) / 1000:6.1f} s, {sum(beats[k, s] for k in keys) / 1000:7.0f} million heartbeats; {spread([us[k, s] for k in keys])}")
    for name, some in (("answered by the second search", True), ("not", False)):
        part = [k for k in keys if by_search(runs[k, "retry"][0]) is some]
        if part:
            print(f"  {name}: {len(part)}, {sum(us[k, 'now'] for k in part) / 1000:.1f} -> {sum(us[k, 'retry'] for k in part) / 1000:.1f} s; the difference: {spread([us[k, 'retry'] - us[k, 'now'] for k in part])}")
    print("  slower by more than 100 ms:")
    for k in sorted(keys, key=lambda k: us[k, "now"] - us[k, "retry"]):
        if us[k, "retry"] - us[k, "now"] > 100:
            print(f"    {k:20}{us[k, 'now']:7.0f} -> {us[k, 'retry']:6.0f} ms (again {us[k, 'again']:.0f}), {verdict(runs[k, 'now'][0])} -> {verdict(runs[k, 'retry'][0])}")


def tables(out: Path) -> None:
    table_alone(out)
    for name in ("command", "asked", "sweep"):
        table_replies(out, name)
    table_under(out)
    table_time(out)


def main(args: list[str]) -> None:
    kinds = {"alone": alone, "command": command, "asked": asked, "sweep": sweep, "under": under, "pack": pack, "tables": tables}
    match args:
        case [kind, d] if kind in kinds:
            Path(d).mkdir(parents=True, exist_ok=True)
            kinds[kind](Path(d).resolve())
        case ["time", d, ("0" | "1" | "2") as repeat]:
            timed(Path(d).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
