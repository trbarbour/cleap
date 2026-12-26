#!/usr/bin/env python3
"""Step M104: fits the predictors on the training runs and judges them on the fresh ones. `evaluate.py DIR`, after `run.sh` has written the runs."""
import statistics as st
import sys
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

TRAINING = ("t_plain.256", "t_equal.256", "t_long.256", "t_long.4096", "t_joined.4096")
SMALL = ("plain.256", "equal.256", "broad.256")
LONG = ("long.256", "longer.64", "longer.256", "longer.4096", "joined5.4096", "huge.4096")
Vector = list[float]


@dataclass(frozen=True)
class Tally:
    steps: int
    entries: int
    long: int
    square: int


@dataclass(frozen=True)
class Request:
    name: str
    run: str
    time: float
    ending: str
    rounds: int
    divisors: int
    glance: Tally
    scan: Tally


@dataclass(frozen=True)
class Step:
    run: str
    time: float
    entries: int
    glance: int
    scan: int
    work: int
    most: int


def tally(entries: int, bits: int) -> Tally:
    """`M104Work.Tally.add` for one step."""
    words = (bits + 63) // 64
    return Tally(1, entries, entries, entries * words * words) if bits >= 32 else Tally(1, entries, 0, 0)


def lines(path: Path) -> list[list[str]]:
    return [line.rstrip("\n").split("\t") for line in path.open()]


def requests(out: Path, run: str) -> list[Request]:
    timed = [lines(out / f"{run}.none.{k}") for k in range(1, 6)]
    glance, scan = lines(out / f"{run}.glance"), lines(out / f"{run}.scan")
    result = []
    for g, s, *ts in zip(glance, scan, *timed, strict=True):
        for t in (s, *ts):
            assert (t[0], t[2:6]) == (g[0], g[2:6]), f"{run}: another reply, {g[0]}"
        assert int(g[6]) == int(g[4]) == int(s[6]) and g[7] == s[7], f"{run}: other steps, {g[0]}"
        result.append(Request(g[0], run, st.median(int(t[1]) for t in ts) / 1000, g[2], int(g[3]), int(g[5]),
                              Tally(*map(int, g[6:10])), Tally(*map(int, s[6:10]))))
    return result


def steps(out: Path, run: str) -> list[Step]:
    return [Step(run, int(x[1]) / 1e6, int(x[2]), int(x[3]), int(x[4]), int(x[5]), int(x[6])) for x in lines(out / f"{run}.each")]


def fit(rows: Sequence[Vector], times: Vector) -> Vector:
    """The least sum of squares of relative errors with rates of at least 0, by one rate after another. The function is convex, so the end is the least one."""
    scaled = [[x / t for x in r] for r, t in zip(rows, times, strict=True)]
    k = len(rows[0])
    size = [max(sum(r[i] ** 2 for r in scaled) ** 0.5, 1e-300) for i in range(k)]
    a = [[sum(r[i] * r[j] for r in scaled) / size[i] / size[j] for j in range(k)] for i in range(k)]
    b = [sum(r[i] for r in scaled) / size[i] for i in range(k)]
    x = [0.0] * k
    for _ in range(200000):
        most = 0.0
        for i in range(k):
            new = max(0.0, x[i] + (b[i] - sum(a[i][j] * x[j] for j in range(k))) / a[i][i]) if a[i][i] else 0.0
            most, x[i] = max(most, abs(new - x[i])), new
        if most < 1e-10:
            break
    return [v / s for v, s in zip(x, size, strict=True)]


def percentile(xs: Vector, p: float) -> float:
    return sorted(xs)[min(len(xs) - 1, int(p * len(xs)))]


def factors(rates: Vector, rows: Sequence[Vector], times: Vector) -> Vector:
    predicted = [sum(a * b for a, b in zip(rates, r, strict=True)) for r in rows]
    return [max(p / t, t / p) if p else float("inf") for p, t in zip(predicted, times, strict=True)]


def show(xs: Vector) -> str:
    return f"{percentile(xs, 0.5):.2f} {percentile(xs, 0.9):.2f} {percentile(xs, 0.99):.2f}" if xs else "-"


REQUEST: dict[str, Callable[[Request], Vector]] = {
    "S": lambda r: [1, r.glance.steps],
    "E": lambda r: [1, r.glance.entries],
    "SE": lambda r: [1, r.glance.steps, r.glance.entries],
    "G": lambda r: [1, r.glance.steps, r.glance.entries, r.glance.long, r.glance.square],
    "W": lambda r: [1, r.scan.steps, r.scan.entries, r.scan.long, r.scan.square],
}


def part(t: Tally) -> Vector:
    return [1, t.entries, t.long, t.square]


STEP: dict[str, Callable[[Step], Vector]] = {
    "S": lambda s: [1],
    "E": lambda s: [s.entries],
    "G": lambda s: part(tally(s.entries, s.glance)),
    "W": lambda s: part(tally(s.entries, s.scan)),
}


def main() -> None:
    out = Path(sys.argv[1])
    training = [r for run in TRAINING for r in requests(out, run)]
    fresh = [r for run in SMALL + LONG for r in requests(out, run)]
    groups: dict[str, Callable[[Request], bool]] = {
        "small": lambda r: r.run in SMALL,
        "long": lambda r: r.run in LONG,
        "long rounds": lambda r: r.glance.steps >= 15 * r.rounds,
        "early refusals": lambda r: r.ending == "table",
        "replays": lambda r: r.ending.startswith("excluded"),
        **{run: (lambda r, run=run: r.run == run) for run in SMALL + LONG},  # type: ignore[misc]
    }
    print(f"{len(training)} training runs, {len(fresh)} fresh ones. Error factors: median, 90%, 99%")
    result: dict[tuple[str, str], float] = {}
    for name, features in REQUEST.items():
        rates = fit([features(r) for r in training], [r.time for r in training])
        print(f"{name}: rates in ns " + ", ".join(f"{1000 * x:.4g}" for x in rates) + "; training " + show(factors(rates, [features(r) for r in training], [r.time for r in training])))
        for group, inside in groups.items():
            chosen = [r for r in fresh if inside(r)]
            errors = factors(rates, [features(r) for r in chosen], [r.time for r in chosen])
            result[name, group] = percentile(errors, 0.9)
            print(f"  {group} ({len(chosen)}): {show(errors)}")
    old, new = ([s for run in runs for s in steps(out, run)] for runs in (TRAINING, SMALL + LONG))
    print(f"single steps: {len(old)} for training, {len(new)} fresh")
    for name, look in STEP.items():
        rates = fit([look(s) for s in old], [s.time for s in old])
        print(f"{name}: rates in ns " + ", ".join(f"{1000 * x:.4g}" for x in rates) + "; " + "; ".join(
            f"{group} {show(factors(rates, [look(s) for s in new if s.run in runs], [s.time for s in new if s.run in runs]))}" for group, runs in (("small", SMALL), ("long", LONG))))
    for group, runs in (("small", SMALL), ("long", LONG)):
        ratio = [s.most / s.work for s in new if s.run in runs and s.work]
        assert min(ratio) >= 1, "a step above its bound"
        print(f"guaranteed bound / counted work, {group}: {show(ratio)}, least {min(ratio):.2f}")
    count = {(a, b): int(c) for a, b, c in (line.split() for line in (out / "instructions").open())}
    charge = {way: [100 * (count[s, way] / count[s, "none"] - 1) for s in ("plain", "longer")] for way in ("steps", "entries", "glance", "scan")}
    for way, (x, y) in charge.items():
        print(f"charge of {way}: plain {x:+.2f}%, longer {y:+.2f}%")
    for name in ("G", "W"):
        a = all(result[name, "long"] <= 0.8 * result[o, "long"] and result[name, "small"] <= 1.05 * result[o, "small"] for o in ("S", "E"))
        print(f"rule 1, lengths are worth it, {name}: {a}")
    print(f"rule 2, the short look is enough: {result['G', 'long'] <= 1.1 * result['W', 'long']}")
    print("rule 3, cheap: " + ", ".join(f"{way} {max(x) <= 1}" for way, x in charge.items()))


if __name__ == "__main__":
    main()
