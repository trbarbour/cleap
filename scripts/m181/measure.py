#!/usr/bin/env python3
"""Step M181: `#logic_neg_find` with a quick look for a solution first. PROTOCOL.md has the rules.

    python3 scripts/m181/measure.py looked DIR         # what the look finds for each request; three processes
    python3 scripts/m181/measure.py pressed DIR        # some of them with less than the usual limit, after `looked`; three processes
    python3 scripts/m181/measure.py sweep DIR          # step M143A's 941 requests, both ways, each once; three processes
    python3 scripts/m181/measure.py time DIR REPEAT    # every other request, both ways, one process; REPEAT is 0 to 4
    python3 scripts/m181/measure.py pack DIR           # every record, compressed, into data/
    python3 scripts/m181/measure.py tables DIR         # the tables of the report; DIR may be scripts/m181/data
    ... time DIR REPEAT EVERY                          # only every EVERYth request, for a trial

First `lake build` here. The requests are those of steps M170, M174 and M178A, and `HeldFirst.lean`."""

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
WAYS = {"now": "#logic_neg_find", "new": "#m181_find", "now again": "#logic_neg_find"}
JOBS = 3


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


M178A = load("m178a_measure", HERE.parent / "m178a" / "measure.py")
M170A, M174, M143 = M178A.M170A, M178A.M174, M178A.M143

HELD: Any = load("m181_held", HERE / "held.py")
LIMITS = (500, 1000, 2000, 4000, 8000, 16000, 50000)
"""Heartbeat limits in thousands, below the usual 200,000."""


def requests() -> dict[tuple[str, str], Any]:
    """All requests but step M143A's, by set and key: `combined`, steps M170's and M174's 877, `choices`, the rest of step M178A's 74, and `held`, with `missed` by itself."""
    out = {("combined", key): r for key, r in M170A.requests().items()}
    known = {(r.query, r.term) for r in out.values()}
    out |= {("choices", f"{r.group}|{r.key}"): r for r in M178A.requests() if (r.query, r.term) not in known}
    for q in HELD.QUERIES:
        for p in q.inputs:
            term = f"{q.name}.replyAny (Request.any ({q.name}.input {p})) {M178A.RUN.format(q.name)}"
            out["missed" if q.name == "missed" else "held", f"{q.name}({p})"] = M174.M163.M154.Request("held", q.name, term, ("open M181.Held Cleap.Bridge.NegTable",), "HeldFirst", q.name, (p,))
    return out


# The runs


def lean(out: Path, name: str, modules: Iterable[str], body: str) -> str:
    path = out / f"{name}.lean"
    path.write_text("import Sides\n" + "".join(f"import {x}\n" for x in sorted({"HeldAny", "HeldNames", *modules})) + body)
    r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    (out / f"{name}.log").write_text(r.stdout + r.stderr)
    if r.returncode not in (0, 1):
        sys.exit(f"{name}: Lean ended with {r.returncode}\n{r.stderr[-2000:]}")
    return r.stdout


def looked(out: Path) -> None:
    rs = list(requests().items())

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"looked-{k}", [r.module for _, r in part], "".join(r.at_place([f"looked {M143.quoted('|'.join(key))} {r.term}"]) for key, r in part))
        got = {r["key"]: r["parts"] for r in M143.rows(said, "LOOKED")}
        assert set(got) == {"|".join(key) for key, _ in part}, f"looked-{k}: see its log"
        return [{"set": s, "request": key, "parts": got[f"{s}|{key}"]} for (s, key), _ in part]

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "looked.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def pressed(out: Path) -> None:
    """The requests that the look sees a solution for and that aren't in the old sets, and those where it is another one than the search's: under each of the limits."""
    wanted = {(r["set"], r["request"]) for r in M143.load(out / "looked.jsonl") if any(p["seen"] is not None and (r["set"] in ("held", "missed") or p["seen"] != p["found"]) for p in r["parts"])}
    rs = [(key, r) for key, r in requests().items() if key in wanted]

    def one(k: int) -> list[dict[str, Any]]:
        part = rs[k::JOBS]
        said = lean(out, f"pressed-{k}", [r.module for _, r in part], "".join(r.at_place([f"pressed {M143.quoted('|'.join(key))} {n} {r.term}" for n in LIMITS]) for key, r in part))
        got: list[dict[str, Any]] = M143.rows(said, "PRESSED")
        assert len(got) == 2 * len(part) * len(LIMITS), f"pressed-{k}: see its log"
        return got

    with ThreadPoolExecutor(JOBS) as pool:
        M143.write(out / "pressed.jsonl", [r for part in pool.map(one, range(JOBS)) for r in part])


def sweep(out: Path) -> None:
    M174.HERE, M174.VARIANTS = HERE, ("new",)
    M174.sweep(out)


def timed(out: Path, repeat: int, every: int = 1) -> None:
    """Each request in all ways, one after the other. The way that is first changes from request to request and from repeat to repeat."""
    rs, ways = list(requests().items())[::every], list(WAYS)
    turns = [(rs[0], ways), *((r, [*ways[k:], *ways[:k]]) for i, r in enumerate(rs) for k in [(i + repeat) % len(ways)])]
    body = "".join(r.at_place([f"m143_time {M143.quoted('|'.join((w, *key)))} {WAYS[w]} {r.term}" for w in ws]) for (key, r), ws in turns)
    said = M143.rows(lean(out, f"time-{repeat}", [r.module for _, r in rs], body), "TIME")
    assert len(said) == sum(len(ws) for _, ws in turns), "see the log"
    runs = []
    for r in said[len(ways) :]:
        way, group, key = r["key"].split("|", 2)
        [m] = r["said"]
        runs.append({"set": group, "way": way, "request": key, "repeat": repeat, "us": r["us"], "beats": r["beats"], "text": m["text"]})
    M143.write(out / f"time-{repeat}.jsonl", runs)
    print(f"repeat {repeat}: {len(rs)} requests, {len(runs)} runs, {sum(r['us'] for r in runs) / 1e6:.0f} s", flush=True)


# The tables


def shown(text: str) -> tuple[int, list[int]] | None:
    """The result and the private numbers of a reply, outermost first."""
    first = text.split("\n", 1)[0]
    m = re.match(r"has a result: (\d+)", first)
    return (int(m[1]), [int(x) for x in re.findall(r" = (\d+)", first)]) if m else None


def checked(key: str, text: str) -> None:
    """A held-out reply against the query as `held.py` has it."""
    name, p = key.rstrip(")").split("(")
    [q] = [q for q in HELD.QUERIES if q.name == name]
    if (said := shown(text)) is None:
        return
    first = text.split("\n", 1)[0]
    numbers = {x: int(v) for x, v in re.findall(r"\b([a-g]) = (\d+)", first)}
    at = re.search(r"by alternative (\d+) of", first)
    assert set(numbers) == set(q.unknowns) and q.holds(int(p), int(at[1]) - 1 if at else 0, numbers) and q.result(numbers) == said[0], f"wrong: {key}\n{text}"


def percent(xs: list[float], share: float) -> float:
    return sorted(xs)[int(share * (len(xs) - 1))]


def replies(out: Path) -> dict[tuple[str, str], dict[str, str]]:
    by: dict[tuple[str, str], dict[str, set[str]]] = defaultdict(lambda: defaultdict(set))
    for r in M143.load(out / "time.jsonl"):
        by[r["set"], r["request"]]["new" if r["way"] == "new" else "now"].add(r["text"])
    assert all(len(ts) == 1 for v in by.values() for ts in v.values()), "two texts"
    text = {k: {w: ts.pop() for w, ts in v.items()} for k, v in by.items()}
    look = {(r["set"], r["request"]): r["parts"] for r in M143.load(out / "looked.jsonl")}
    assert look.keys() == text.keys()
    print("## Replies\n\nset | requests | answered now | new | same text | same answer, other numbers | other text | newly answered | lost or turned round | wrong numbers")
    for name in dict.fromkeys(s for s, _ in text):
        c: Counter[str] = Counter()
        for (s, key), t in text.items():
            if s != name:
                continue
            a, b = M178A.spoken(t["now"]), M178A.spoken(t["new"])
            c["all"] += 1
            c["now"] += a != "open"
            c["new"] += b != "open"
            c["same"] += t["now"] == t["new"]
            c["numbers"] += a == b == "yes" and t["now"] != t["new"]
            c["other"] += a == b != "yes" and t["now"] != t["new"]
            c["gained"] += a == "open" != b
            c["lost"] += a not in ("open", b)
            if s in ("held", "missed"):
                checked(key, t["now"])
                checked(key, t["new"])
        print(f"{name} | {c['all']} | {c['now']} | {c['new']} | {c['same']} | {c['numbers']} | {c['other']} | {c['gained']} | {c['lost']} | 0")
    print("\neach reply with other numbers, now and new")
    for k, t in text.items():
        if t["now"] != t["new"]:
            print(f"  {k[0]} {k[1]}: {t['now'].splitlines()[0]} // {t['new'].splitlines()[0]}")
    tried = failed = 0
    for k, parts in look.items():
        for part in parts[:1] if len(parts) == 1 else []:
            if part["seen"] is not None:
                tried += 1
                said = shown(text[k]["new"])
                failed += said is None or said[1] != part["seen"][::-1]
    print(f"\nattempts for a plain query {tried}, and replies with other numbers than the attempt's {failed}")
    return text


def searches(out: Path) -> None:
    print("\n## The look and the search by themselves, for each search of a request\n\nset | search says | look | searches | the same numbers | ms of all looks | ms of all searches | longest look | longest search")
    by: dict[tuple[str, str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in M143.load(out / "looked.jsonl"):
        for p in r["parts"]:
            by[r["set"], p["found"] if isinstance(p["found"], str) else "yes", "sees one" if p["seen"] is not None else "nothing"].append(p)
    for k, ps in sorted(by.items()):
        a, b = [p["look us"] / 1000 for p in ps], [p["search us"] / 1000 for p in ps]
        print(f"{' | '.join(k)} | {len(ps)} | {sum(p['seen'] == p['found'] for p in ps)} | {sum(a):.1f} | {sum(b):.1f} | {max(a):.2f} | {max(b):.2f}")


def times(out: Path, text: dict[tuple[str, str], dict[str, str]]) -> None:
    by: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = defaultdict(lambda: defaultdict(list))
    for r in M143.load(out / "time.jsonl"):
        by[r["set"], r["request"]][r["way"]].append(r)
    ms = {k: {w: statistics.median(r["us"] for r in rs) / 1000 for w, rs in v.items()} for k, v in by.items()}
    beats = {k: {w: statistics.median(r["beats"] for r in rs) for w, rs in v.items()} for k, v in by.items()}
    kind = {k: M178A.spoken(t["new"]) for k, t in text.items()}
    names = {"yes": "with a result", "no": "without", "open": "open"}
    print(f"\n## Times\n\nmedians of {len({r['repeat'] for rs in by.values() for r in rs['new']})} turns; ratios are new against the mean of the two times now")
    print("\nset | answer | requests | s now | new | now again | ratio | heartbeats | request by request: median | 95% | largest | largest loss ms | largest gain ms")
    for name in [*dict.fromkeys(s for s, _ in by), "all"]:
        for a, words in names.items():
            ks = [k for k in by if name in (k[0], "all") and kind[k] == a]
            if not ks:
                continue
            old = {k: (ms[k]["now"] + ms[k]["now again"]) / 2 for k in ks}
            total = {w: sum(ms[k][w] for k in ks) / 1000 for w in WAYS}
            each = [ms[k]["new"] / old[k] for k in ks]
            loss = [ms[k]["new"] - old[k] for k in ks]
            h = sum(beats[k]["new"] for k in ks) / sum((beats[k]["now"] + beats[k]["now again"]) / 2 for k in ks)
            print(f"{name} | {words} | {len(ks)} | {' | '.join(f'{total[w]:.2f}' for w in WAYS)} | {1000 * total['new'] / sum(old.values()):.3f} | {h:.3f} | {percent(each, 0.5):.3f} | {percent(each, 0.95):.3f} | {max(each):.3f} | {max(loss):.0f} | {-min(loss):.0f}")
    order = sorted(((ms[k]["new"] - (ms[k]["now"] + ms[k]["now again"]) / 2, k) for k in by), reverse=True)

    def show(part: list[tuple[float, tuple[str, str]]]) -> str:
        return "; ".join(f"{s} {key} {ms[s, key]['now']:.0f}, {ms[s, key]['new']:.0f}, {ms[s, key]['now again']:.0f}" for _, (s, key) in part)

    print(f"\nmore than 100 ms slower: {show([x for x in order if x[0] > 100]) or 'none'}")
    print(f"the largest losses, ms now, new, now again: {show(order[:8])}")
    print(f"the largest gains: {show(order[::-1][:8])}")
    noise = sorted(abs(v["now"] - v["now again"]) for v in ms.values())
    print(f"noise, the two times now: median {statistics.median(noise):.1f} ms, 95% {percent(noise, 0.95):.0f}, largest {noise[-1]:.0f}")


def swept(out: Path) -> None:
    by: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "sweep.jsonl"):
        by[r["key"]][r["side"]] = r
    pairs = {k: (M174.said(v["now"]), M174.said(v["new"])) for k, v in by.items()}
    lost = [k for k, (a, b) in pairs.items() if M178A.spoken(a) not in ("open", M178A.spoken(b))]
    changed = [k for k, (a, b) in pairs.items() if a != b]
    print(f"\n## Step M143A's {len(by)} recorded requests\n\nthe same reply {len(by) - len(changed)}; lost or turned round {len(lost)} {lost}")
    for a in ("yes", "no", "open"):
        ks = [k for k, (_, b) in pairs.items() if M178A.spoken(b) == a]
        h = [sum(by[k][w]["beats"] for k in ks) for w in ("now", "new")]
        print(f"  {a}: {len(ks)}, heartbeats {h[1] / h[0]:.4f}")
    for k in changed:
        print(f"  {k}: {pairs[k][0].splitlines()[0][:160]} // {pairs[k][1].splitlines()[0][:160]}")


def under(out: Path) -> None:
    by: dict[tuple[int, str], dict[str, dict[str, Any]]] = defaultdict(dict)
    for r in M143.load(out / "pressed.jsonl"):
        by[r["limit"], r["key"]][r["side"]] = r
    print("\n## With less than the usual limit\n\nlimit in thousands of heartbeats | requests | answered now | new | only now | only new")
    for limit in LIMITS:
        rs = {k: tuple(not v[w]["error"] and M178A.spoken(v[w]["text"]) != "open" for w in ("now", "new")) for (n, k), v in by.items() if n == limit}
        lost = [k for k, x in rs.items() if x == (True, False)]
        print(f"{limit} | {len(rs)} | {sum(a for a, _ in rs.values())} | {sum(b for _, b in rs.values())} | {len(lost)} {lost} | {sum(x == (False, True) for x in rs.values())}")


def repaired(out: Path) -> None:
    """One more turn, after the review: what the attempt uses is no longer counted against the search."""
    before: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in M143.load(out / "time.jsonl"):
        if r["way"] == "new":
            before[r["set"], r["request"]].append(r)
    turn = M143.load(out / "repaired.jsonl")
    after = {(r["set"], r["request"]): r for r in turn if r["way"] == "new"}
    assert after.keys() == before.keys()
    texts = [k for k, r in after.items() if r["text"] != before[k][0]["text"]]
    ratios = sorted(r["beats"] / statistics.median(x["beats"] for x in before[k]) for k, r in after.items())
    print(f"\n## One turn with the repaired attempt, {len(after)} requests\n\nother text than in the five turns: {len(texts)} {texts}")
    print(f"heartbeats against the median of the five turns: smallest {ratios[0]:.4f}, median {statistics.median(ratios):.4f}, largest {ratios[-1]:.4f}")
    for name, sets in (("old", ("combined", "choices")), ("held", ("held",))):
        for a in ("yes", "no"):
            s = {w: sum(r["us"] for r in turn if r["way"] == w and r["set"] in sets and M178A.spoken(after[r["set"], r["request"]]["text"]) == a) for w in WAYS}
            print(f"{name}, {a}: seconds {' | '.join(f'{s[w] / 1e6:.2f}' for w in WAYS)}, ratio {2 * s['new'] / (s['now'] + s['now again']):.3f}")


FILES = ("looked", "sweep", "pressed", "time", "repaired")


def pack(out: Path) -> None:
    """`time-0` to `time-4` are the five turns, and `repaired` is the turn after the review, taken with `time` in a directory of its own."""
    (out / "time.jsonl").write_bytes(b"".join(p.read_bytes() for p in sorted(out.glob("time-*.jsonl"))))
    data = HERE / "data"
    data.mkdir(exist_ok=True)
    for name in FILES:
        (data / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


def tables(out: Path) -> None:
    text = replies(out)
    searches(out)
    times(out, text)
    under(out)
    swept(out)
    repaired(out)


def main(args: list[str]) -> None:
    match args:
        case [("looked" | "sweep" | "pressed" | "pack" | "tables") as what, directory]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            {"looked": looked, "sweep": sweep, "pressed": pressed, "pack": pack, "tables": tables}[what](Path(directory).resolve())
        case ["time", directory, repeat, *every]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            timed(Path(directory).resolve(), int(repeat), *map(int, every))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
