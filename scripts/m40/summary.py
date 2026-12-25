#!/usr/bin/env python3
"""Step M40: checks the runs of `m40` without Lean, and prints the counts.

    summary.py DIR [--z3] [--write]

DIR has, for each set of requests, the runs `.replay`, `.dropped` and `.time`. All numbers are put into the guards here, and so is what the term is said to
answer. A refusal must name the guard that really fails. The requests, and their fates at 0, 1 and 20 splits, must be those of step M34.
`recovered.tsv` beside this file has one line for each request that step M30 leaves open; `--write` writes it. DIR/points.tsv and DIR/wrong.tsv are for
`Replay.lean`. `--z3` (the package z3-solver) asks Z3 about the requests that no search settles. Its numbers are checked like any others, and its word that
there are none is an observation from outside."""
import sys
from collections import Counter
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
OLD = ("known", "permuted", "neighbours", "fresh", "wide", "new", "small", "coupled", "wider")
SEARCHES = ("split0", "split1", "split20", "dive", "boxes", "turns", "equal1", "equal36", "equal15")
TIMED = ("split0", "split1", "split20", "dive", "boxes", "turns", "check")
RECOVERED = HERE / "recovered.tsv"
# What REPORT-M34 says of the old sets: open without a split, and then a solution, an exclusion, nothing.
M34 = {"known": (56, 56, 0, 0), "permuted": (85, 85, 0, 0), "neighbours": (310, 309, 0, 1), "fresh": (380, 380, 0, 0), "wide": (309, 305, 2, 2),
       "new": (332, 332, 0, 0), "small": (570, 569, 1, 0), "coupled": (473, 453, 7, 13), "wider": (591, 589, 0, 2)}

type Row = tuple[list[int], int]
type Key = tuple[str, str]


class Request(NamedTuple):
    unknowns: int
    guards: str

    def rows(self) -> list[Row]:
        return [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in self.guards.split(";"))]

    def fails(self, y: list[int]) -> int | None:
        """The first guard that doesn't hold, counted from 1."""
        assert len(y) == self.unknowns and min(y) >= 0
        return next((i for i, (cs, k) in enumerate(self.rows(), 1) if sum(c * x for c, x in zip(cs, y, strict=True)) + k > 0), None)


class Run(NamedTuple):
    proposal: str
    splits: int
    steps: int
    tried: int
    says: str
    numbers: list[int]

    @property
    def found(self) -> bool:
        return self.says.startswith("result")


def requests(path: Path) -> dict[Key, Request]:
    return {(name, value): Request(int(n), guards) for name, value, n, guards in (t.rstrip("\n").split("\t") for t in path.open())}


def runs(path: Path, asked: dict[Key, Request]) -> dict[Key, dict[str, Run]]:
    out: dict[Key, dict[str, Run]] = {}
    for text in path.open():
        name, value, search, proposal, splits, steps, tried, says, ys = text.rstrip("\n").split("\t")
        run = Run(proposal, int(splits), int(steps), int(tried), says, [int(y) for y in ys.split(",")] if ys != "-" else [])
        if proposal == "numbers":
            bad = asked[name, value].fails(run.numbers)
            result = f"result {run.numbers[0]} at {run.numbers}"
            assert value in ("any", str(run.numbers[0])), text
            assert says == (result if bad is None else f"refused guard {bad}"), text
        else:
            assert proposal in ("ended", "spent") and says == "-", text
        assert search not in out.setdefault((name, value), {}), text
        out[name, value][search] = run
    return out


def spread(xs: Iterable[int], unit: float = 1) -> str:
    s = [x / unit for x in sorted(xs)]
    return f"median {s[len(s) // 2]:g}, 95% {s[len(s) * 95 // 100]:g}, 99% {s[len(s) * 99 // 100]:g}, most {s[-1]:g}, all {sum(s):.0f}"


def ask(r: Request) -> list[int] | None:
    import z3  # type: ignore[import-untyped,import-not-found,unused-ignore]
    xs = [z3.Int(f"x{j}") for j in range(r.unknowns)]
    s = z3.Solver()
    s.set("timeout", 60000)
    s.add(*[x >= 0 for x in xs], *[z3.Sum([c * x for c, x in zip(cs, xs)]) + k <= 0 for cs, k in r.rows()])
    said = s.check()
    assert said in (z3.sat, z3.unsat), "Z3 has no answer"
    return [s.model().eval(x, model_completion=True).as_long() for x in xs] if said == z3.sat else None


def show(title: str, all_: dict[Key, dict[str, Run]], times: dict[Key, dict[str, int]]) -> None:
    print(f"\n== {title}: {len(all_)} requests that step M30 leaves open")
    for s in SEARCHES:
        rs = [r[s] for r in all_.values()]
        print(f"  {s}: a result for {sum(r.found for r in rs)};", dict(sorted(Counter(r.proposal for r in rs).items())))
    after = {k: r["split20"].steps - r["split0"].steps for k, r in all_.items()}
    print("  splits tried:", spread(r["split20"].splits for r in all_.values()))
    print("  steps of split20 after step M30's stop:", spread(after.values()))
    print("  steps of dive:", spread(r["dive"].steps for r in all_.values()))
    hits = {k: r["boxes"].tried for k, r in all_.items() if r["boxes"].found}
    print("  numbers tried by the boxes, where they find a result:", spread(hits.values()))
    for rate in (1, 5, 15, 36, 100):
        print(f"  boxes with {rate} numbers for a step of split20: {sum(k in hits and hits[k] <= rate * after[k] for k in all_)};",
              f"of dive: {sum(k in hits and hits[k] <= rate * all_[k]['dive'].steps for k in all_)}")
    for rate, search, steps in ((1, "equal1", after), (36, "equal36", after), (15, "equal15", {k: r["dive"].steps for k, r in all_.items()})):
        for k, r in all_.items():
            assert r[search].found == (k in hits and hits[k] <= rate * steps[k]), f"{k}: {search}"
    print("  microseconds, the median of the repeats for each request (split0 is step M30's finder, and split1 and split20 begin with it):")
    for s in TIMED:
        print(f"    {s}:", spread([t[s] for t in times.values() if s in t], 1000))
    def per(time: Callable[[Key], int], work: Callable[[Key], int]) -> float:
        return sum(map(time, all_)) / sum(map(work, all_))
    print(f"  nanoseconds for a step of split20 {per(lambda k: times[k]['split20'] - times[k]['split0'], lambda k: after[k]):.0f},",
          f"for a step of dive {per(lambda k: times[k]['dive'], lambda k: all_[k]['dive'].steps):.0f},",
          f"for a number tried {per(lambda k: times[k]['boxes'], lambda k: all_[k]['boxes'].tried):.0f}")
    recovered = [k for k, r in all_.items() if r["split20"].found]
    others = [k for k in all_ if k not in set(recovered)]
    for title, keys in (("with a result from split20", recovered), ("without", others)):
        print(f"  the {len(keys)} {title}: search after step M30's stop {sum(after[k] for k in keys)} steps, microseconds",
              spread([times[k]["split20"] - times[k]["split0"] for k in keys], 1000))
    print("    and the check of their numbers:", spread([times[k]["check"] for k in recovered], 1000))
    print("  results within a time for each request, after step M30's stop (split20, dive, boxes, turns):")
    late: dict[str, Callable[[dict[str, int]], int]] = {
        "split20": lambda t: t["split20"] - t["split0"], "dive": lambda t: t["dive"], "boxes": lambda t: t["boxes"], "turns": lambda t: t["turns"]}
    for limit in (10, 100, 1000, 10000):
        print(f"    {limit} µs:", *(sum(r[s].found and f(times[k]) <= limit * 1000 for k, r in all_.items()) for s, f in late.items()))


def main() -> None:
    where = Path(sys.argv[1])
    old: dict[Key, dict[str, Run]] = {}
    old_times: dict[Key, dict[str, int]] = {}
    lines, points, wrong, rest = [], [], [], []
    dropped: Counter[str] = Counter()
    for name in (*OLD, "far"):
        asked = requests(where / f"{name}.in")
        all_ = runs(where / f"{name}.replay", asked)
        times = {(f[0], f[1]): {s: int(t) for s, t in zip(TIMED, f[2:], strict=True) if t != "-"} for f in (t.rstrip("\n").split("\t") for t in (where / f"{name}.time").open())}
        assert times.keys() == all_.keys()
        assert all(("check" in times[k]) == any(r[s].found for s in ("split20", "dive", "boxes")) for k, r in all_.items())
        fates = Counter(r["split20"].proposal for r in all_.values())
        if name in OLD:
            assert (len(all_), fates["numbers"], fates["ended"], fates["spent"]) == M34[name], name
            assert not old.keys() & all_.keys()
            old |= all_
            old_times |= times
        else:
            far, far_times = all_, times
        without = runs(where / f"{name}.dropped", asked)
        assert without.keys() == all_.keys()
        for key, r in all_.items():
            n, guards = asked[key]
            for search, run in without[key].items():
                i = int(search.removeprefix("without "))
                if run.proposal == "numbers" and not run.found:
                    assert run.says == f"refused guard {i}"
                    wrong.append(f"{key[0]}\t{key[1]}\t{n}\t{guards}\t{i}\t{','.join(map(str, run.numbers))}\n")
                dropped["nothing" if run.proposal != "numbers" else "a result all the same" if run.found else "refused"] += 1
            source = next((s for s in ("split1", "split20", "dive", "boxes") if r[s].found), None)
            numbers = r[source].numbers if source else None
            if source is None:
                if "--z3" in sys.argv:
                    numbers = ask(asked[key])
                    source = "z3" if numbers else "none"
                rest.append((key[0], r["split20"].proposal, numbers))
            if numbers:
                assert asked[key].fails(numbers) is None
                points.append(f"{key[0]}\t{key[1]}\t{n}\t{guards}\t{','.join(map(str, numbers))}\n")
            boxes = str(r["boxes"].tried) if r["boxes"].found else "-"
            lines.append("\t".join([*key, r["split20"].proposal, str(r["split20"].splits), str(r["split20"].steps - r["split0"].steps),
                                    str(r["dive"].steps) if r["dive"].found else "-", boxes, source or "?", ",".join(map(str, numbers or [])) or "-"]) + "\n")
    print("every proposal agrees with the guards, and the counts are those of step M34")
    show("the sets of step M34", old, old_times)
    show("far", far, far_times)
    print("\n== numbers found without one guard, on the whole request:", dict(dropped))
    left = [k for k, r in old.items() if not r["split20"].found]
    print("== the requests of step M34 without a result from split20:", len(left), "of which the boxes find", sum(old[k]["boxes"].found for k in left),
          "and dive", sum(old[k]["dive"].found for k in left))
    print("== no result from any search:", len(rest))
    for request, fate, numbers in rest:
        print(f"  {request}: split20 {fate}" + (f"; by Z3 {numbers or 'no solution'}" if "--z3" in sys.argv else ""))
    (where / "points.tsv").write_text("".join(points))
    (where / "wrong.tsv").write_text("".join(wrong))
    text = "".join(lines)
    if "--write" in sys.argv:
        RECOVERED.write_text(text)
    if "--z3" in sys.argv:
        assert RECOVERED.read_text() == text, "the runs differ from recovered.tsv"


if __name__ == "__main__":
    main()
