#!/usr/bin/env python3
"""Step M170A: `#logic_neg_find` with step M170's reader and step M174's division. PROTOCOL.md has the rules.

    python3 scripts/m170a/measure.py asked DIR         # steps M170's and M174's requests, each once; three processes
    python3 scripts/m170a/measure.py sweep DIR         # step M143A's requests before and now, each once; three processes
    python3 scripts/m170a/measure.py time DIR REPEAT   # the requests that those steps timed, one process; REPEAT is 0 to 2
    python3 scripts/m170a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m170a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m170a/data

First `lake build` here. The requests and the reading of names are those steps' own."""

from __future__ import annotations

import importlib.util
import lzma
import re
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WAYS = {"before": "#m170a_before", "now": "#logic_neg_find", "before again": "#m170a_before"}
JOBS = 3
PARTS: Any = re.compile(r"(\w+)\(([\d, ]*)\) (\d+)").fullmatch


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M170 = load("m170_measure", HERE.parent / "m170" / "measure.py")
M174 = load("m174_measure", HERE.parent / "m174" / "measure.py")
M143 = M170.M143


def recorded() -> dict[str, tuple[str, dict[str, Any]]]:
    """What each request is recorded with, by its study and key: the study's new reply. Step M174 has a table's reply under `table` and its text too."""
    out = {}
    for study, way in (("m170", "every"), ("m174", "first")):
        for r in M143.load(HERE.parent / study / "data" / "typed.jsonl"):
            out[f"{study}|{r['set']}|{r['key']}"] = (r[way]["text"], r)
    return out


def requests() -> dict[str, Any]:
    out = {f"{study}|{r.group}|{r.key}": r for study, rs in (("m170", M170.everything()), ("m174", M174.everything())) for r in rs}
    assert out.keys() == recorded().keys()
    return out


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Before\n" + "".join(f"import {x}\n" for x in sorted({"HeldAny", "HeldNames", *modules})) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def asked(out: Path) -> None:
    rs = list(requests().items())

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"asked-{k}", [r.module for _, r in part], "".join(r.at_place([f"m143_time {M143.quoted(key)} #logic_neg_find {r.term}"]) for key, r in part))
        got = {r["key"]: r["said"] for r in M143.rows(said, "TIME")}
        assert set(got) == {key for key, _ in part}, f"asked-{k}: see its log"
        return [{"key": key, "text": got[key][0]["text"], "messages": len(got[key])} for key, _ in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "asked.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def sweep(out: Path) -> None:
    M174.HERE, M174.VARIANTS = HERE, ("before",)
    M174.sweep(out)


def timed(out: Path, repeat: int) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    old = {(r["set"], r["request"]) for r in M143.load(HERE.parent / "m170" / "data" / "time.jsonl")}
    first = [r for r in [*M170.everything(), *M170.nine()] if (r.group, r.key) in old]
    keys = {r.key for r in first}
    rs = first + [r for r in M174.everything() if r.key not in keys]
    ways = list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place([f"m143_time {M143.quoted(f'{w}|{r.group}|{r.key}')} {WAYS[w]} {r.term}" for w in ws]) for r, ws in turns)
    said = M143.rows(lean(out, f"time-{repeat}", [r.module for r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "text": m["text"]})
    M143.write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(rs)} requests, {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {name: (out / f"{name}.jsonl").read_bytes() for name in ("asked", "sweep")}
    texts["time"] = b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The tables


def by_search(text: str) -> bool:
    return not text.startswith(("asked the query's table", "undecided"))


def right(key: str, text: str) -> bool:
    """Whether the reply was read from its text, as in the studies. A wrong one ends the run."""
    study, group, request = key.split("|", 2)
    if not by_search(text) or group not in {"m170": ("back", "named"), "m174": ("nine", "near", "held")}[study]:
        return False
    r = requests()[key] if study == "m174" else None
    if r is not None:
        assert M174.M163.text_right(M174.QUERIES[r.query], tuple(r.inputs), text), f"WRONG NAMES: {key}: {text}"
        return True
    name, inputs, n = PARTS(request).groups()
    assert M170.M164.text_right(M170.M164.QUERIES[name], tuple(int(x) for x in inputs.split(",") if x), int(n), text), f"WRONG NAMES: {key}: {text}"
    return True


def replies(out: Path) -> None:
    old = recorded()
    truth = {k: r.truth for k, r in requests().items()}
    rs = M143.load(out / "asked.jsonl")
    print("## Steps M170's and M174's requests\n\nstudy | requests | by the search, with the study's part | now | the same text")
    other = []
    for study in ("m170", "m174"):
        part = [r for r in rs if r["key"].startswith(study)]
        same = [r for r in part if r["text"] == old[r["key"]][0]]
        print(f"{study} | {len(part)} | {sum(by_search(old[r['key']][0]) for r in part)} | {sum(by_search(r['text']) for r in part)} | {len(same)}")
        other += [r for r in part if r["text"] != old[r["key"]][0]]
    for r in rs:
        was, now = M174.spoken(old[r["key"]][0]), M174.spoken(r["text"])
        assert was in ("open", now), f"lost: {r['key']}"
        assert truth[r["key"]] is None or now in ("open", "yes" if truth[r["key"]] else "no"), f"wrong: {r['key']}"
        assert r["messages"] == 1
    print("no answer lost, none wrong")
    print(f"names and rows read from the text alone, and right: {sum(right(r['key'], r['text']) for r in rs)}")
    print("another text than with the study's part alone: " + "; ".join(r["key"] for r in other))
    today = [(r["key"], old[r["key"]][1]["find"]["text"], r["text"]) for r in rs if "direct" in old[r["key"]][1]["find"]]
    changed = [x for x in today if x[1] != x[2]]
    print(f"answered by the search before: {len(today)}, of these with another text now: {len(changed)}")
    for key, before, after in changed:
        print(f"  {key}\n    {M174.short(before)}\n    {M174.short(after)}")


def swept(out: Path) -> None:
    by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "sweep.jsonl"):
        by[r["key"]][r["side"]] = r
    pairs = [(k, M174.said(v["before"]), M174.said(v["now"])) for k, v in by.items()]
    changed = [(k, a, b) for k, a, b in pairs if a != b]
    lost = [k for k, a, b in changed if M174.spoken(a) != "open" and M174.spoken(b) != M174.spoken(a)]
    beats = [sum(v[w]["beats"] for v in by.values()) for w in ("before", "now")]
    print(f"\n## Step M143A's {len(by)} recorded requests\n\nthe same reply {len(pairs) - len(changed)}; lost or turned round {len(lost)} {lost}; heartbeats {100 * (beats[1] / beats[0] - 1):+.1f}%")
    kinds = Counter((M174.spoken(a), "search" if by_search(a) else "table", M174.spoken(b), "search" if by_search(b) else "table") for _, a, b in changed)
    for (a, x, b, y), n in kinds.items():
        print(f"  {a} ({x}) to {b} ({y}): {n}")
    for key, was, now in changed:
        print(f"  {key}\n    {M174.short(was)}\n    {M174.short(now)}")


def times(out: Path) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in M143.load(p)] or M143.load(out / "time.jsonl")
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["set"], r["request"]][r["way"]].append(r)
    text = {k: {w: xs[0]["text"] for w, xs in ways.items()} for k, ways in by.items()}
    for k, ways in by.items():
        assert all(len({x["text"] for x in xs}) == 1 for xs in ways.values()), f"two texts: {k}"
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    groups = {
        "answered by the search before": [k for k in by if by_search(text[k]["before"])],
        "new by the search": [k for k in by if by_search(text[k]["now"]) and not by_search(text[k]["before"])],
        "left to the table": [k for k in by if not by_search(text[k]["now"])],
        "all": list(by),
    }
    print(f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nrequests | number | s: {' | '.join(WAYS)} | kilo-heartbeats: before | now")
    for name, keys in groups.items():
        print(f"{name} | {len(keys)} | {' | '.join(f'{sum(mid[k][w][0] for k in keys) / 1000:.1f}' for w in WAYS)} | {' | '.join(f'{sum(mid[k][w][1] for k in keys):.0f}' for w in ('before', 'now'))}")
    gain = sorted((mid[k]["now"][0] - mid[k]["before"][0], k) for k in by)
    print(f"more than 100 ms slower: {[(k, round(d)) for d, k in gain if d > 100]}")
    print("the largest losses, ms: " + "; ".join(f"{s} {k}: {mid[s, k]['before'][0]:.0f}, {mid[s, k]['now'][0]:.0f}" for _, (s, k) in reversed(gain[-5:])))
    print("\neach request: ms before, now, before again; kilo-heartbeats before, now")
    for (s, key), v in mid.items():
        print(f"  {s} {key}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}")


def tables(out: Path) -> None:
    replies(out)
    swept(out)
    times(out)


def main(args: list[str]) -> None:
    match args:
        case [("asked" | "sweep" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"asked": asked, "sweep": sweep, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat]:
            timed(Path(directory).resolve(), int(repeat))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
