#!/usr/bin/env python3
"""Step M163A: `#logic_neg_find` with and without named sums. PROTOCOL.md has the rules.

    python3 scripts/m163a/measure.py sweep DIR         # step M143A's requests, each once, three processes
    python3 scripts/m163a/measure.py time DIR REPEAT   # step M163's requests timed, one process; REPEAT is 0, 1, …
    python3 scripts/m163a/measure.py pack DIR          # every record, compressed, into data/
    python3 scripts/m163a/measure.py tables DIR        # the tables of the report; DIR may be scripts/m163a/data

First `lake build` here and in scripts/m143a. The requests, the runs' files and the reading of names are those steps' own (`scripts/m143a/make.py`, `scripts/m163/measure.py`)."""

from __future__ import annotations

import importlib.util
import json
import lzma
import statistics
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "m143a"
WAYS = {"before": "#m163a_before", "now": "#logic_neg_find", "before again": "#m163a_before"}
FORM = "since the query isn't a plain list of guards"


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def step_m163() -> Any:
    module = load("m163_measure", HERE.parent / "m163" / "measure.py")
    module.M154.HERE = HERE  # its runs then use this directory's build
    module.WAYS = WAYS
    return module


def said(r: dict[str, Any]) -> str:
    return "\n".join(m["text"] for m in r["said"])


def sweep(out: Path) -> None:
    make = load("make", OLD / "make.py")
    make.FIND = ("now",)
    if not (out / "sweep").exists():
        make.main(["sweep", str(out)])
    subprocess.run([sys.executable, "-B", str(OLD / "run.py"), str(out / "sweep"), "3", "1"], check=True)
    lines = [x for p in sorted((out / "sweep").glob("*.out")) for x in p.read_text().splitlines() if x.startswith("TRIAL\t")]
    rs = [json.loads(x.removeprefix("TRIAL\t")) for x in lines]
    (out / "sweep.jsonl").write_text("".join(json.dumps({k: r[k] for k in ("key", "beats", "said")}, ensure_ascii=False) + "\n" for r in rs))


def records(path: Path) -> list[dict[str, Any]]:
    text = path.read_text() if path.exists() else lzma.decompress(path.with_name(path.name + ".xz").read_bytes()).decode()
    return [json.loads(x) for x in text.splitlines()]


def pack(out: Path) -> None:
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    texts = {"sweep": (out / "sweep.jsonl").read_bytes(), "time": b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl")))}
    for name, text in texts.items():
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress(text, preset=9 | lzma.PRESET_EXTREME))


# The tables


def verdict(text: str) -> str:
    """`yes`, `no` or `open`, whoever answered."""
    body = text.split(":\n", 1)[1] if text.startswith("asked the query's table") else text
    if body.startswith("has a result"):
        return "yes"
    return "no" if body.startswith(("no result", "this value is excluded", "excluded", "certified")) else "open"


def replies(out: Path) -> None:
    old = {r["key"]: r for r in records(OLD / "runs.jsonl") if r["part"] == "sweep" and r["side"] == "now"}
    new = {r["key"]: r for r in records(out / "sweep.jsonl")}
    assert old.keys() == new.keys()
    changed = [(k, said(old[k]), said(new[k])) for k in old if said(old[k]) != said(new[k])]
    lost = [k for k, a, b in changed if verdict(a) != "open" and verdict(b) != verdict(a)]
    print(f"## Replies\n\n{len(old)} recorded requests: {len(old) - len(changed)} have the same reply, {len(changed)} another; answers lost or turned round: {len(lost)} {lost}")
    here = [(k, a, b) for k, a, b in changed if FORM in a]
    print(f"another reply, and the query wasn't a plain list of guards: {len(here)}, {dict(Counter(f'{verdict(a)} to {verdict(b)}' for _, a, b in here))}")
    for k, a, b in changed:
        if FORM not in a:
            print(f"another reply for another reason: {k}\n  was {a.splitlines()[0]}\n  now {b.splitlines()[0]}")
    print(f"still not read: {sum(FORM in said(r) for r in new.values())}")


def times(out: Path, m163: Any) -> None:
    runs = [r for p in sorted(out.glob("time-*.jsonl")) for r in records(p)] or records(out / "time.jsonl")
    by: dict[str, dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in runs:
        by[r["request"]][r["way"]].append(r)
    study = {r["request"]: r["text"] for r in records(HERE.parent / "m163" / "data" / "time.jsonl") if r["way"] == "plan"}
    asked = {r.key: r for r in m163.everything()}
    assert asked.keys() == by.keys() == study.keys()
    texts = {}
    for k, ways in by.items():
        for w, xs in ways.items():
            assert len({x["text"] for x in xs}) == 1, f"two texts: {k} {w}"
        texts[k] = {w: xs[0]["text"] for w, xs in ways.items()}
    other = [k for k in by if texts[k]["now"] != study[k]]
    print(f"\n## Step M163's requests\n\n{len(by)} requests, {len(by) - len(other)} with the text of step M163's reader; others: {other}")
    named = [k for k in by if asked[k].query in m163.QUERIES and texts[k]["now"].startswith(("has a result", "no result"))]
    for k in named:
        assert m163.text_right(m163.QUERIES[asked[k].query], tuple(asked[k].inputs), texts[k]["now"]), f"WRONG NAMES: {k}: {texts[k]['now']}"
    print(f"names read from the text alone: {len(named)} replies, all right")
    for k in by:
        a, b = verdict(texts[k]["before"]), verdict(texts[k]["now"])
        assert a in ("open", b), f"lost: {k}"
        assert asked[k].truth is None or b == "open" or b == ("yes" if asked[k].truth else "no"), f"wrong: {k}"
    print("answers before and now: " + ", ".join(f"{a} to {b}: {n}" for (a, b), n in Counter((verdict(t["before"]), verdict(t["now"])) for t in texts.values()).items()))
    mid = {k: {w: (statistics.median(x["us"] for x in xs) / 1000, statistics.median(x["beats"] for x in xs)) for w, xs in ways.items()} for k, ways in by.items()}
    direct = {k for k in by if not texts[k]["now"].startswith("asked the query's table")}
    print(
        f"\n## Times, medians of {len({r['repeat'] for r in runs})}\n\nrequests | number | "
        + " | ".join(f"{w}, s" for w in WAYS)
        + " | "
        + " | ".join(f"{w}, kilo-heartbeats" for w in ("before", "now"))
    )
    for name, keys in (("answered by the search", direct), ("the table's", by.keys() - direct), ("all", set(by))):
        print(
            f"{name} | {len(keys)} | "
            + " | ".join(f"{sum(mid[k][w][0] for k in keys) / 1000:.1f}" for w in WAYS)
            + " | "
            + " | ".join(f"{sum(mid[k][w][1] for k in keys):.0f}" for w in ("before", "now"))
        )
    print("\neach request, ms before, now, before again; kilo-heartbeats before, now")
    for k, v in mid.items():
        mark = "  MORE THAN 100 ms SLOWER" if v["now"][0] - v["before"][0] > 100 else ""
        print(f"  {k}: {', '.join(f'{v[w][0]:.0f}' for w in WAYS)}; {v['before'][1]:.0f}, {v['now'][1]:.0f}{mark}")


def main(args: list[str]) -> None:
    match args:
        case [("sweep" | "pack") as what, directory]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            {"sweep": sweep, "pack": pack}[what](out)
        case ["time", directory, repeat]:
            out = Path(directory).resolve()
            out.mkdir(parents=True, exist_ok=True)
            step_m163().timed(out, int(repeat))
        case ["tables", directory]:
            replies(Path(directory).resolve())
            times(Path(directory).resolve(), step_m163())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
