#!/usr/bin/env python3
"""Step M194: which limit stopped which search. PROTOCOL.md has the rules.

    python3 scripts/m194/measure.py traces DIR     # step M182's 13,399 searches and step M186's slow ones, with counters; three processes
    python3 scripts/m194/measure.py ways DIR       # step M186's queries with alternatives, at three limits, today and with both searches; JOBS processes
    python3 scripts/m194/measure.py plain DIR      # step M182's 615 queries, whose first search missed a division, and 60 others that are open, in the same way
    python3 scripts/m194/measure.py asked DIR      # steps M170's and M174's requests, in the same way
    python3 scripts/m194/measure.py pack DIR       # every record, compressed, into data/
    python3 scripts/m194/measure.py tables DIR     # the tables of the report; DIR may be scripts/m194/data

First `lake build` here."""

from __future__ import annotations

import importlib.util
import json
import lzma
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
LIMITS = (200_000, 50_000, 10_000)
JOBS = int(os.environ.get("JOBS", "3"))
SIDES = os.environ.get("SIDES", "today,both")  # Trial.lean has only `now` since step M194A
KINDS = ("traces", "ways", "plain", "asked")
Record = dict[str, Any]


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


M182 = load("m182_measure", HERE.parent / "m182" / "measure.py")
M186 = load("m186_measure", HERE.parent / "m186" / "measure.py")
del sys.modules["queries"]
SLOW = HERE.parent / "m186" / "slow.in"
M182.HERE = HERE  # that step's runs, with this step's build


# The runs


def traces(out: Path) -> None:
    every = list(M182.lines(out).items())
    for x in SLOW.read_text().splitlines():
        name, _, _, guards = x.split("\t")
        every.append((f"slow|{name}", f"{max(len(r.split(':')[0].split(',')) for r in guards.split(';'))}\t{guards}"))

    def one(k: int) -> str:
        path = out / f"traces-{k}.in"
        path.write_text("".join(f"{key}\t{v}\n" for key, v in every[k :: M182.JOBS]))
        return subprocess.run([HERE / ".lake" / "build" / "bin" / "traces", path], capture_output=True, text=True, check=True).stdout

    with ThreadPoolExecutor(M182.JOBS) as pool:
        (out / "traces.jsonl").write_text("".join(pool.map(one, range(M182.JOBS))))


def trials(out: Path, name: str, files: Iterable[tuple[str, str]]) -> list[Record]:
    """What Lean says to each file. A file that was finished before isn't run again."""
    directory = out / name
    directory.mkdir(exist_ok=True)

    def one(file: tuple[str, str]) -> list[Record]:
        done = directory / f"{file[0]}.jsonl"
        if not done.exists():
            path = directory / f"{file[0]}.lean"
            path.write_text(file[1])
            r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
            path.with_suffix(".log").write_text(r.stdout + r.stderr)
            if r.returncode:
                sys.exit(f"{path}: {(r.stdout + r.stderr)[-3000:]}")
            done.write_text("".join(x.removeprefix("TRIAL\t") + "\n" for x in r.stdout.splitlines() if x.startswith("TRIAL\t")))
        got = [json.loads(x) for x in done.read_text().splitlines()]
        assert len(got) == len(re.findall("^trial(?:_under)? ", file[1], re.MULTILINE)) * len(SIDES.split(",")), file[0]
        return got

    with ThreadPoolExecutor(JOBS) as pool:
        return [r for rs in pool.map(one, files) for r in rs]


def limits(r: Any) -> tuple[int, ...]:
    """At the largest limit the table takes minutes for a query with four or more alternatives that stays open. Two alternatives have the same words."""
    ways = r.key.split("_")[1] if "_" in r.key else "2"
    return LIMITS[1:] if r.right == "open" and int(ways) > 2 else LIMITS


def ways(out: Path) -> None:
    by_query: dict[str, list[Any]] = defaultdict(list)
    for r in M186.requests():
        by_query[r.q].append(r)
    files = []
    for i, rs in enumerate(by_query.values()):
        asked = "".join(f'trial_under {n} "{r.key}" 0 "{SIDES}" {M186.asked(r.q, r.need)}\n' for r in rs for n in limits(r))
        files.append((f"w{i:03}", M186.HEAD + rs[0].declared + asked))
    M182.write(out / "ways.jsonl", trials(out, "ways", files))


def plain(out: Path) -> None:
    M182.write(out / "plain.jsonl", trials(out, "plain", M182.written(M182.chosen(HERE.parent / "m182" / "data"), out, "c", f'trial KEY TURN alone "{SIDES}" TERM\n', 8)))


def asked(out: Path) -> None:
    m170a = load("m170a_measure", HERE.parent / "m170a" / "measure.py")
    rs = list(m170a.requests().items())
    files = []
    for k in range(3 * M182.JOBS):
        part = rs[k :: 3 * M182.JOBS]
        body = "".join(r.at_place([f'trial {M182.MAKE.quoted(key)} {i} alone "{SIDES}" {r.term}']) for i, (key, r) in enumerate(part))
        files.append((f"a{k}", "import Trial\n" + "".join(f"import {x}\n" for x in sorted({"HeldAny", "HeldNames", *(r.module for _, r in part)})) + body))
    M182.write(out / "asked.jsonl", trials(out, "asked", files))


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    for name in KINDS:
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def records(directory: Path, name: str) -> list[Record]:
    path = directory / f"{name}.jsonl"
    text = path.read_text() if path.exists() else lzma.decompress((directory / f"{name}.jsonl.xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


# The traces: what is said, against the counters

ALLOWED = {
    "first": {"rounds": 8, "steps": 2000, "divisions": 1000, "facts": 60, "archive": 1000, "table": 1024, "sum": 128, "final": 1024, "replay": 128},
    "second": {"rounds": 8, "steps": 500, "divisions": 300, "facts": 40, "archive": 1000, "table": 1024, "sum": 1024, "final": 1024, "replay": 1024},
}
"""The limits as they are written down in steps M155, M161 and M182, and not as the program has them."""
SKIPPED = {"M194Stops.WhyNot.steps": "steps", "M194Stops.WhyNot.table": "table", "M194Stops.WhyNot.complete": "complete"}


def spent(which: str, search: Record, names: list[str]) -> bool:
    """Whether the last allowed step was made, none is missing, and the search ended with another reason. Then the limit for steps wasn't in the way."""
    last = search["halves"][-1]
    return "steps" not in names and last["steps"] == ALLOWED[which]["steps"] and last["stepsLeft"] == 0 and bool(last["barriers"])


def against(which: str, search: Record, said: list[list[Any]]) -> list[str]:
    """What is wrong about the limits that are named for one search. Each named limit has to be reached by the counters, and each limit that the counters show as reached has to be named, as far as the counters can tell."""
    lim, halves, bad = ALLOWED[which], search["halves"], []
    names = [b[0] for b in said]
    if said != [b for h in halves for b in h["barriers"]]:
        bad.append("the search with counters has other limits")
    last = halves[-1]
    if ("steps" in names) != (last["steps"] >= lim["steps"]) and not spent(which, search, names):
        bad.append(f"steps: {last['steps']} counted")
    if last["steps"] + last["stepsLeft"] != lim["steps"] and "table" not in names:
        bad.append(f"steps: {last['steps']} counted and {last['stepsLeft']} left")
    if "divisions" in names and last["divisionsLeft"] != 0:
        bad.append(f"divisions: {last['divisionsLeft']} left")
    if last["cuts"] + last["divisionsLeft"] > lim["divisions"]:
        bad.append(f"divisions: {last['cuts']} counted and {last['divisionsLeft']} left")
    if "facts" in names and max(h["facts"] for h in halves) < lim["facts"]:
        bad.append(f"facts: {[h['facts'] for h in halves]}")
    if "archive" in names and max(h["lines"] for h in halves) < lim["archive"]:
        bad.append(f"archive: {[h['lines'] for h in halves]}")
    if "rounds" in names and all(h["rounds"] for h in halves):
        bad.append(f"rounds: {[h['rounds'] for h in halves]} left")
    if ("table" in names) != (search["wide"] > lim["table"]):
        bad.append(f"table: {search['wide']} bits")
    if "skipped" in names and not any(h["facts"] >= lim["facts"] for h in halves if ["skipped"] in h["barriers"]):
        bad.append(f"divisions left out: {[h['facts'] for h in halves]} facts")
    for name, bits in (b for b in said if len(b) > 1 and b[0] != "table"):
        if bits <= lim[name]:
            bad.append(f"{name}: {bits} bits")
    return bad


def seen(first: Record) -> str:
    """Whether a second search is made after the first one, by the counters alone."""
    last = first["halves"][-1]
    if last["steps"] >= ALLOWED["first"]["steps"]:
        return "steps"
    if first["wide"] > ALLOWED["first"]["table"]:
        return "table"
    return "made" if any(b[0] in ("divisions", "skipped") for h in first["halves"] for b in h["barriers"]) else "complete"


def traced(rs: list[Record]) -> bool:
    bad: list[tuple[str, ...]] = []
    ends, shapes = Counter[str](), Counter[str]()
    for r in rs:
        says, how = r["says"], seen(r["first"])
        if r["found"] != "stopped":
            ends["answered by the second search"] += 1
            if says is not None or how != "made" or not r["second"]["answers"]:
                bad.append((r["key"], "an answer"))
            continue
        bad += [(r["key"], "first", x) for x in against("first", r["first"], says["first"])]
        if isinstance(says["second"], str):
            ends[f"no second search: {SKIPPED[says['second'].removeprefix('Cleap.Bridge.')]}"] += 1
            if SKIPPED[says["second"].removeprefix("Cleap.Bridge.")] != how:
                bad.append((r["key"], "no second search", says["second"], how))
        else:
            ends["both stopped"] += 1
            if how != "made":
                bad.append((r["key"], "a second search", how))
            bad += [(r["key"], "second", x) for x in against("second", r["second"], says["second"])]
        shapes[re.sub(r"about \d+", "about N", says["text"])] += 1
    edge = [(r["key"], w) for r in rs if r["found"] == "stopped" for w, said in (("first", r["says"]["first"]), ("second", r["says"]["second"])) if isinstance(said, list) and r[w]["halves"][-1]["steps"] == ALLOWED[w]["steps"] and spent(w, r[w], [b[0] for b in said])]
    print(f"## The searches\n\n{len(rs)} that the first search doesn't answer: {dict(ends)}\nagainst the counters: {len(bad)}; ended with the last allowed step, but for another reason: {edge}")
    for b in bad[:20]:
        print("  ", *b)
    print(f"\n{len(shapes)} messages, but for the length of a number:")
    for s, c in shapes.most_common():
        print(f"  {c:4} {s}")
    # Could a wrong message be noticed? Each limit of a right one is left out, and one that wasn't reached is added.
    made = noticed = 0
    for r in rs:
        if r["found"] != "stopped":
            continue
        said = r["says"]["first"]
        for wrong in [said[:i] + said[i + 1 :] for i in range(len(said))] + [[*said, [x]] for x in ("steps", "archive", "rounds") if [x] not in said]:
            made += 1
            noticed += bool(against("first", r["first"], wrong))
    print(f"wrong messages made from right ones: {made}, noticed {noticed}")
    return not bad


# The messages

OLD = re.compile(r"the fast search (?:reached one of its own limits(?: \([^()]*(?:\([^()]*\)[^()]*)*\))?|found nothing more to try|put together something that it refuses itself, which is an error in the search)")
NEW = re.compile(
    r"the first search (?:reached its limits \([^()]*\)|found nothing more to try|put together something[^,]*, which is an error in the search), and "
    r"(?:the second one (?:reached its limits \([^()]*\)|found nothing more to try|put together something[^,]*, which is an error in the search)|no second search is made after the limit for (?:steps|the numbers in a table)|there was no second search, since no division was left out)"
)


def text(r: Record) -> str:
    return "\n".join(m["text"] for m in r["said"])


def messages(title: str, rs: list[Record]) -> bool:
    by: dict[tuple[str, int | None], dict[str, Record]] = defaultdict(dict)
    for r in rs:
        by[r["key"], r["limit"]][r["side"]] = r
    kinds, bad, other = Counter[str](), [], []
    for k, sides in by.items():
        a, b = text(sides["today"]), text(sides["both"])
        old, new = OLD.findall(a), NEW.findall(b)
        if a == b and not old and not new:
            kinds["the same, no search named"] += 1
        elif OLD.sub("<why>", a) == NEW.sub("<why>", b) and len(old) == len(new):
            kinds["other words for a stopped search, and nothing else"] += 1
        elif "heartbeat limit" in a + b and k[1] is not None and k[1] < 200_000:
            other.append(k)
        else:
            bad.append(k)
    print(f"\n## {title}\n\n{len(by)} requests: {dict(kinds)}; ended elsewhere at a small limit: {other or 'none'}; anything else: {bad or 'none'}")
    us = {s: sum(x[s]["us"] for x in by.values()) for s in ("today", "both")}
    print(f"single runs beside others, s: today {us['today'] / 1e6:.0f}, both {us['both'] / 1e6:.0f}; million heartbeats: " + ", ".join(f"{s} {sum(x[s]['beats'] for x in by.values()) / 1e6:.0f}" for s in us))
    return not bad


def tables(out: Path) -> None:
    good = [traced(records(out, "traces")), messages("Queries with alternatives, at 200,000, 50,000 and 10,000", records(out, "ways")), messages("Step M182's queries", records(out, "plain")), messages("Steps M170's and M174's requests", records(out, "asked"))]
    if not all(good):
        sys.exit("STOP")


def main(args: list[str]) -> None:
    kinds: dict[str, Callable[[Path], None]] = {"traces": traces, "ways": ways, "plain": plain, "asked": asked, "pack": pack, "tables": tables}
    match args:
        case [kind, d] if kind in kinds:
            Path(d).mkdir(parents=True, exist_ok=True)
            kinds[kind](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
