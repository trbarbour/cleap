#!/usr/bin/env python3
"""Step M115: `#logic_neg_show` as it is, and with a test for only those inputs that aren't written as numbers. PROTOCOL.md says what counts.

    measure.py DIR ways       how the inputs of the 216 client requests are written; DIR/ways.tsv
    measure.py DIR cases      the request `sum` of step M91 with inputs of several forms, both ways in turned order, a new process for each case, three rounds; DIR/cases.tsv
    measure.py DIR client     the 216 client requests both ways, two rounds; DIR/client.tsv
    measure.py DIR KEY…       eight more rounds of these requests; DIR/repeats.tsv
    measure.py DIR summary    what came of it, and which requests to repeat

It needs `lake build` here and in scripts/m33 (`M33` and `m33`), and LEAN_PATH from `lake env`. Nothing else may run meanwhile."""
import sys
from collections import defaultdict
from importlib import util
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)

BIG = "(.ofNat (10 ^ 30))"
TWO = "(.succ (.succ .nzero))"
# The name, `lo` (read by a guard), `z` (read by none), and the least result, `2 lo`.
CASES: list[tuple[str, str, str, int]] = [
    ("two as successors, 3", TWO, "(.ofNat 3)", 4),
    ("two as successors, 300", TWO, "(.ofNat 300)", 4),
    ("two as successors, 3000", TWO, "(.ofNat 3000)", 4),
    ("two as successors, 30000", TWO, "(.ofNat 30000)", 4),
    ("two as successors, 10^30", TWO, BIG, 4),
    ("2, one more than 299", "(.ofNat 2)", "(.succ (.ofNat 299))", 4),
    ("2, one more than 10^30", "(.ofNat 2)", f"(.succ {BIG})", 4),
    ("2, 300 as successors", "(.ofNat 2)", "(M115.up 300)", 4),
    ("2, 3000 as successors", "(.ofNat 2)", "(M115.up 3000)", 4),
    ("two as successors, 3000 as successors", TWO, "(M115.up 3000)", 4),
    ("300 as successors, 10^30", "(M115.up 300)", BIG, 600),
    ("an unknown, 10^30", "(.succ .bot)", BIG, 4),
    ("10^30, an unknown", BIG, ".bot", 4),
    ("2, 3", "(.ofNat 2)", "(.ofNat 3)", 4),
    ("2, 10^30", "(.ofNat 2)", BIG, 4),
]


class Row(NamedTuple):
    key: str
    old: float
    new: float
    old_beats: int
    new_beats: int
    before: str
    after: str


def runs(text: str) -> list[str]:
    return [x.split("\t", 1)[1] for x in text.splitlines() if x.startswith("RUN\t")]


def rows(file: Path) -> list[Row]:
    if not file.exists():
        return []
    made = [x.split("\t") for x in file.read_text().splitlines()]
    return [Row(x[1], int(x[2]) / 1000, int(x[3]) / 1000, int(x[4]), int(x[5]), x[6], x[7]) for x in made]


def cases(out: Path) -> None:
    with (out / "cases.tsv").open("w") as f:
        for name, lo, z, least in CASES:
            env = f"(.cons {z} (.cons {lo} .nil))"  # the last input stands first
            for kind, answer in (("any", f"M91.sum.replyAny (Cleap.Bridge.NegTable.Request.any {env}) M91.sum.run"),
                                 ("value", f"M91.sum.reply (Cleap.Bridge.NegTable.Request.value {env} (.ofNat {least})) M91.sum.run")):
                r = m65.lean(out, "import Mixed\n" + "".join(f'm115_both {i} "{name}; {kind}" {answer}\n' for i in range(3)), 120)
                made = runs(r.out)
                assert r.code == 0 and len(made) == 3, (name, kind, r.out[-2000:])
                print(*made, sep="\n", file=f, flush=True)


def client(out: Path, name: str, rounds: int, only: list[str]) -> None:
    with (out / name).open("w") as f:
        for i in range(rounds):
            r = m65.lean(out, "import Mixed\nimport Client\n" + "\n".join(m65.sections(f"m115_both {i}", only or None)) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            made = runs(r.out)
            assert len(made) == (len(only) if only else 216)
            print(*made, sep="\n", file=f, flush=True)


def ways(out: Path) -> None:
    r = m65.lean(out, "import Mixed\nimport Client\n" + "\n".join(m65.sections("m115_ways")) + "\n", 600)
    assert r.code == 0, r.out[-3000:]
    made = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("WAYS\t")]
    assert len(made) == 216
    (out / "ways.tsv").write_text("\n".join(made) + "\n")


def summary(out: Path) -> None:
    if (out / "ways.tsv").exists():
        count: dict[tuple[str, ...], int] = defaultdict(int)
        for x in (out / "ways.tsv").read_text().splitlines():
            _, numbers, others, _, _ = x.split("\t")
            count["no input" if numbers == others == "0" else "all numbers" if others == "0" else "no number" if numbers == "0" else "some numbers",] += 1
        print("client requests:", ", ".join(f"{k[0]}: {v}" for k, v in sorted(count.items())))
    for files in (("cases.tsv",), ("client.tsv", "repeats.tsv")):
        made: dict[str, list[Row]] = defaultdict(list)
        for x in (r for name in files for r in rows(out / name)):
            made[x.key].append(x)
        if not made:
            continue
        old, new = ({k: median(getattr(r, side) for r in v) for k, v in made.items()} for side in ("old", "new"))
        print(f"\n{files[0]}: {len(made)} requests, {sum(map(len, made.values()))} pairs")
        if files[0] == "cases.tsv":
            for k, v in made.items():
                end = {side: "gives up" if any(getattr(r, side).startswith("FAILED") for r in v) else "" for side in ("before", "after")}
                print(f"{old[k]:9.0f} {end['before']:8} {new[k]:9.0f} {end['after']:8} {v[0].old_beats:>12} {v[0].new_beats:>12}  {k}: {v[0].after[:60]}")
            continue
        for name, t in (("as it is", old), ("with the smaller test", new)):
            print(f"{name}: all {sum(t.values()) / 1000:.1f} s, median {median(t.values()):.0f} ms, longest {max(t.values()) / 1000:.1f} s")
        beats = {k: (v[0].old_beats, v[0].new_beats) for k, v in made.items()}
        print(f"heartbeats: {sum(a for a, _ in beats.values())} -> {sum(b for _, b in beats.values())}; most more: {max((b / a - 1, k) for k, (a, b) in beats.items())}")
        lost = sorted(((new[k] - old[k], k) for k in made), reverse=True)
        print(f"faster: {sum(d < 0 for d, _ in lost)}; at the median {median(d for d, _ in lost):+.1f} ms; stopped: {sum(r.before.startswith('FAILED') for v in made.values() for r in v)}")
        for d, k in lost[:8] + lost[-5:]:
            print(f"{d:+9.1f} ms  {old[k]:9.1f} -> {new[k]:9.1f}  heartbeats {beats[k][0]} -> {beats[k][1]}  {k}")
        print("to repeat:", *(k for d, k in lost if d > 100 or d > 0.05 * old[k]), sep="\n")


if __name__ == "__main__":
    here = Path(sys.argv[1]).resolve()
    here.mkdir(parents=True, exist_ok=True)
    match sys.argv[2:]:
        case ["ways"]:
            ways(here)
        case ["cases"]:
            cases(here)
        case ["client"]:
            client(here, "client.tsv", 2, [])
        case ["summary"]:
            summary(here)
        case keys:
            assert keys, __doc__
            client(here, "repeats.tsv", 8, keys)
