#!/usr/bin/env python3
"""Step M228: where the table can still lose. PROTOCOL.md has the rules.

    python3 scripts/m228/measure.py profile DIR      # steps 1 to 3: writes predicted.json
    python3 scripts/m228/measure.py edges DIR        # steps 4 and 5, and the nearest request known
    python3 scripts/m228/measure.py edge DIR         # added later: the one reply where command and copy differ
    python3 scripts/m228/measure.py time DIR         # step 6: one process, with nothing else running
    python3 scripts/m228/measure.py pack DIR
    python3 scripts/m228/measure.py tables DIR       # DIR or data. Ends with an error if a rule says stop

First `lake build` here. JOBS is the number of processes. A file that is finished isn't run again."""

from __future__ import annotations

import json
import lzma
import statistics
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from itertools import groupby
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import families as F  # noqa: E402

M197, M212 = F.M197, F.M212
verdict, text, of = M197.verdict, M197.text, M197.of
HEAD: str = M197.HEAD.replace("import Trial", "import Edge")
PROFILE, DEFAULT = 60_000, 200_000
LOW, HIGH, FINE = 3_000, 30_000, 20
SCAN = range(3_000, 40_001, 10)
ASIDE = 60
NEAR = tuple(range(16_000, 17_501, 250))
EDGE = (F.Query("loose", 6, 0, 8, 1), tuple(range(5_030, 5_090, 5)))
"""Added after the run: the one reply where the command isn't its copy."""
NAMES = ("profile", "edges", "again", "default", "nearest", "edge", "time")
Record = dict[str, Any]


def lean(out: Path, name: str, r: Any, limits: tuple[int, ...], sides: tuple[str, ...]) -> list[Record]:
    return several(out, name, [(r, limits)], sides)


def several(out: Path, name: str, some: list[tuple[Any, tuple[int, ...]]], sides: tuple[str, ...]) -> list[Record]:
    path = out / f"{name}.lean"
    done = path.with_suffix(".done")
    if done.exists():
        return [json.loads(x) for x in done.read_text().splitlines()]
    path.write_text(HEAD + "".join(r.declared + "".join(f'm228 "{r.key}" {n} "{",".join(sides)}" {r.asked}\n' for n in limits) for r, limits in some))
    ran = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
    path.with_suffix(".log").write_text(ran.stdout + ran.stderr)
    if ran.returncode:
        sys.exit(f"{path}: {(ran.stdout + ran.stderr)[-3000:]}")
    got = [json.loads(x.removeprefix("M228\t")) for x in ran.stdout.splitlines() if x.startswith("M228\t")]
    assert len(got) == sum(len(ns) for _, ns in some) * len(sides), path
    M197.write(done, got)
    return got


# The model


@dataclass(frozen=True)
class Costs:
    """Of one request, in heartbeats. `others` come after the alternative with the result."""

    all: int
    others: int
    before: int
    check: int
    after: int
    table: int
    """What the table needs to have left: between `table - 20,000` and this."""


def allowed(side: str, c: Costs, limit: int) -> int:
    """`M186Policy.remaining` and `late`, with nothing over. `limit` is the fast way's."""
    part = limit // c.all
    share = max(limit - c.before, part)
    return share if side == "share" else max(share, min(2 * part, 3 * limit - 2 * c.others * part - c.before))


def predict(side: str, c: Costs, thousands: int) -> str:
    """`check`, `table`, or `open`."""
    whole = thousands * 1000
    fast = whole // 4
    if c.before > fast:
        used = fast
    elif c.check <= (may := allowed(side, c, fast)):
        return "check"
    else:
        used = c.before + may + c.after
    return "table" if whole - used >= c.table else "open"


def costs(q: F.Query, out: Path) -> tuple[Costs | None, list[Record]]:
    """None where there is nothing to lose: no result is found, or the table has no answer up to `HIGH`."""
    r = q.request()
    spare, none = lean(out, f"profile-{q.name}", r, (PROFILE,), ("spare", "none"))
    got = [spare, none]
    if not of(spare, "found") or verdict(none) == "open":
        return None, got
    found = of(spare, "found")[0]
    assert found["ended"] == "accepted", q.name
    before = PROFILE * 250 - found["allowed"]
    after = PROFILE * 1000 - of(none, "table")[0]["allowed"] - before
    low, high = LOW, HIGH
    need = 0
    while high - low > FINE or not need:
        middle = (low + high) // 2 if high - low > FINE else high
        x = lean(out, f"need-{q.name}-{middle}", r, (middle,), ("none",))[0]
        got.append(x)
        if middle == HIGH and verdict(x) == "open":
            return None, got
        if verdict(x) == "open":
            low = middle
        else:
            high, need = middle, of(x, "table")[0]["allowed"]
    return Costs(q.all, q.all - 1 - q.before, before, found["used"], after, need), got


def spans(c: Costs, side: str) -> list[tuple[str, int, int]]:
    return [(kind, ns[0], ns[-1]) for kind, g in groupby(SCAN, key=lambda n: predict(side, c, n)) for ns in [list(g)]]


def losses(c: Costs) -> list[tuple[int, int]]:
    """The ranges of limits where the model loses."""
    lost = groupby(SCAN, key=lambda n: predict("share", c, n) != "open" == predict("spare", c, n))
    return [(ns[0], ns[-1]) for yes, g in lost for ns in [list(g)] if yes]


def profile(out: Path) -> None:
    with ThreadPoolExecutor(M197.JOBS) as pool:
        got = list(pool.map(lambda q: costs(q, out), F.queries()))
    M197.write(out / "profile.jsonl", [x for _, rs in got for x in rs])
    told = {q.name: asdict(c) for q, (c, _) in zip(F.queries(), got, strict=True) if c}
    (out / "predicted.json").write_text(json.dumps(told, indent=1) + "\n")
    for q, (c, _) in zip(F.queries(), got, strict=True):
        print(q.name, asdict(c) if c else "nothing to lose", "predicted losses", losses(c) if c else [])


def known(out: Path) -> dict[str, Costs]:
    return {k: Costs(**c) for k, c in json.loads((out / "predicted.json").read_text()).items()}


def limits(c: Costs) -> tuple[int, ...]:
    """60 below and above each transition of the model, and the middle of each range of losses."""
    turns = {start for side in ("share", "spare") for _, start, _ in spans(c, side)[1:]}
    return tuple(sorted({n + d for n in turns for d in (-ASIDE, ASIDE)} | {(a + b) // 2 for a, b in losses(c)}))


def differ(rs: list[Record]) -> tuple[int, ...]:
    at = {(r["limit"], r["side"]): verdict(r) for r in rs}
    return tuple(sorted({n for n, _ in at if at[n, "share"] != at[n, "spare"]}))


def edges(out: Path) -> None:
    c = known(out)

    def one(q: F.Query) -> tuple[list[Record], list[Record], list[Record]]:
        r = q.request()
        default = lean(out, f"default-{q.name}", r, (DEFAULT,), ("share", "spare", "command"))
        if q.name not in c:
            return [], [], default
        first = lean(out, f"edges-{q.name}", r, limits(c[q.name]), ("share", "spare"))
        other = differ(first)
        return first, lean(out, f"again-{q.name}", r, other, ("spare", "command", "share")) if other else [], default

    with ThreadPoolExecutor(M197.JOBS) as pool:
        near = pool.submit(lean, out, "near", F.nearest(), NEAR, ("share", "spare"))
        got = list(pool.map(one, F.queries()))
        M197.write(out / "nearest.jsonl", near.result())
    for i, name in enumerate(("edges", "again", "default")):
        M197.write(out / f"{name}.jsonl", [x for rs in got for x in rs[i]])


def edge(out: Path) -> None:
    q, ns = EDGE
    M197.write(out / "edge.jsonl", lean(out, "edge", q.request(), ns, ("spare", "command")))


def timed(out: Path) -> None:
    c = known(out)
    lost = {r["key"] for r in M197.records(out, "edges") if r["side"] == "spare" and verdict(r) == "open"}
    first = {q.rows: q for q in reversed(F.queries()) if q.name in lost and q.all == 8 and losses(c[q.name])}
    some: list[tuple[Any, tuple[int, ...]]] = [(q.request(), ((a + b) // 2, DEFAULT)) for q in first.values() for a, b in losses(c[q.name])[:1]]
    sides = ("share", "spare", "spare", "share") * 2 + ("share", "spare") + ("share",) * 5
    lean(out, "warm", some[0][0], (DEFAULT,), ("share", "spare"))
    M197.write(out / "time.jsonl", several(out, "timed", some, sides))


def pack(out: Path) -> None:
    (HERE / "data").mkdir(exist_ok=True)
    (HERE / "data" / "predicted.json").write_bytes((out / "predicted.json").read_bytes())
    for name in NAMES:
        (HERE / "data" / f"{name}.jsonl.xz").write_bytes(lzma.compress((out / f"{name}.jsonl").read_bytes(), preset=9 | lzma.PRESET_EXTREME))


# Reading


def kind(r: Record) -> str:
    return "open" if verdict(r) == "open" else "check" if any(p["ended"] == "accepted" for p in of(r, "found")) else "table"


def tables(out: Path) -> None:
    stop: list[str] = []
    c = known(out)
    rs = {name: M197.records(out, name) for name in NAMES if name != "time"}
    wrong = [(r["key"], r["limit"], r["side"]) for x in rs.values() for r in x if verdict(r) not in ("yes", "open")]
    print(f"{sum(map(len, rs.values()))} runs of {len(F.queries()) + 1} requests; wrong: {wrong or 'none'}; with nothing to lose: {', '.join(q.name for q in F.queries() if q.name not in c) or 'none'}")
    stop += ["wrong"] * bool(wrong)

    at = M212.index(rs["edges"])
    runs = sorted({(k, n) for k, n, _ in at}, key=lambda t: (list(c).index(t[0]), t[1]))
    off = [(k, n, s, predict(s, c[k], n), kind(at[k, n, s])) for k, n in runs for s in ("share", "spare") if predict(s, c[k], n) != kind(at[k, n, s])]
    print(f"\n## Around the transitions: {len(runs)} pairs with a limit\n\nthe program's reply isn't the model's in {len(off)} of {2 * len(runs)}: " + ("; ".join(f"{k} at {n:,}, {s}: {a}, in fact {b}" for k, n, s, a, b in off) or "none"))
    gone = [(k, n) for k, n in runs if kind(at[k, n, "share"]) == "check" != kind(at[k, n, "spare"])]
    print(f"a check accepted with `share` and not with `spare`: {gone or 'none'}")
    stop += ["accepts_mono"] * bool(gone)
    won = [(k, n) for k, n in runs if kind(at[k, n, "share"]) == "open" != kind(at[k, n, "spare"])]
    lost = [(k, n) for k, n in runs if kind(at[k, n, "share"]) != "open" == kind(at[k, n, "spare"])]
    print(f"won {len(won)}, lost {len(lost)}, requests with a loss {len({k for k, _ in lost})}")

    print("\n## Each request\n\nbefore the check, the check, the table (thousand heartbeats); predicted losses; lost at; the limit over what the check needs, at a loss; predicted gains, thousands of limits")
    total = [0, 0]
    for k, x in c.items():
        mine = [n for a, n in lost if a == k]
        gain = 10 * sum(predict("share", x, n) == "open" != predict("spare", x, n) for n in SCAN)
        loss = 10 * sum(predict("share", x, n) != "open" == predict("spare", x, n) for n in SCAN)
        total[0] += gain
        total[1] += loss
        print(f"  {k}: {x.before // 1000}, {x.check // 1000}, {x.table // 1000}; {', '.join(f'{a:,} to {b:,}' for a, b in losses(x)) or 'none'}; {M212.spans(mine) or 'none'}; {', '.join(f'{n * 1000 / x.check:.1f}' for n in mine) or '-'}; {gain:,}")
    print(f"  the model over all limits, thousand heartbeats: gains {total[0]:,}, losses {total[1]:,}")

    print("\n## A second time, with the command\n")
    again = M212.index(rs["again"])
    pairs = sorted({(k, n) for k, n, _ in again})
    copies = [(k, n) for k, n in pairs if text(again[k, n, "command"]) != text(again[k, n, "spare"])]
    other = [(k, n, s) for k, n in pairs for s in ("share", "spare") if kind(again[k, n, s]) != kind(at[k, n, s])]
    still = [(k, n) for k, n in pairs if verdict(again[k, n, "command"]) == "open" != verdict(again[k, n, "share"])]
    print(f"{len(pairs)} pairs; another text of the command than of `spare`: {copies or 'none'}; another reply than the first time: {other or 'none'}; lost by the command itself: {len(still)}")
    turn = {s: min(r["limit"] for r in rs["edge"] if r["side"] == s and verdict(r) != "open") for s in ("spare", "command")}
    print(f"every 5 thousand around it, the table begins to answer at {turn['command']:,} with the command and at {turn['spare']:,} with the copy")
    stop += ["copies"] * any(k != EDGE[0].name or abs(n - turn[s]) > 5 for k, n in copies for s in turn)

    default = M212.index(rs["default"])
    every = [q.name for q in F.queries()]
    unlike = [k for k in every if len({text(default[k, DEFAULT, s]) for s in ("share", "spare", "command")}) > 1]
    print(f"\nat {DEFAULT:,} another text with one of the three: {unlike or 'none'}; answers {sum(verdict(default[k, DEFAULT, 'command']) != 'open' for k in every)} of {len(every)}")
    stop += ["default"] * bool(unlike)

    near = M212.index(rs["nearest"])
    print("\n## The nearest request known before\n\n" + "; ".join(f"{n:,}: {kind(near[F.nearest().key, n, 'share'])}, {kind(near[F.nearest().key, n, 'spare'])}" for n in NEAR))

    if any(out.glob("time.*")):
        got: dict[tuple[str, int, str], list[float]] = defaultdict(list)
        for r in M197.records(out, "time"):
            got[r["key"], r["limit"], r["side"]].append(r["us"] / 1000)
        print("\n## Times, medians of five, ms: share, share again, spare\n")
        for k, n in dict.fromkeys((k, n) for k, n, _ in got):
            a, b = got[k, n, "share"][:5], got[k, n, "share"][5:]
            print(f"  {k} at {n:,}: {statistics.median(a):.0f}, {statistics.median(b):.0f}, {statistics.median(got[k, n, 'spare']):.0f}")
    if stop:
        sys.exit(f"STOP: {', '.join(stop)}")


def main(args: list[str]) -> None:
    match args:
        case ["profile" | "edges" | "edge" | "time" | "pack" | "tables" as what, d]:
            Path(d).mkdir(parents=True, exist_ok=True)
            {"profile": profile, "edges": edges, "edge": edge, "time": timed, "pack": pack, "tables": tables}[what](Path(d).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
