#!/usr/bin/env python3
"""Step M63: checks the runs of `m63` without Lean, and compares policies, allowances and early stops.

    summary.py DIR

DIR is what `run.sh` made. Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. No two ways may contradict each other, three
runs of one way may only differ in their time, and what the theorems say must hold on every request. The time of a request is the median of its three runs."""
import importlib.util
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m34"), str(HERE.parent / "m26")]
spec = importlib.util.spec_from_file_location("m34summary", HERE.parent / "m34" / "summary.py")
assert spec and spec.loader
m34: Any = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m34)

SETS = ("open", "m33", "m45", "parts", "scaled", "tens", "thousands")
LOST = ("T:52", "T:231", "T:603", "T:923")


class Way(NamedTuple):
    policy: str
    facts: int
    divisors: str
    early: str

    def __str__(self) -> str:
        return ".".join(map(str, self)).rstrip(".")

    def allowance(self) -> int | None:
        return None if self.divisors == "any" else sum(map(int, self.divisors.split("+")))


def ways() -> list[Way]:
    out = []
    for facts in (60, 30):
        for policy in ("append", "dominance"):
            out.append(Way(policy, facts, "any", ""))
            out.extend(Way(policy, facts, d, e) for d, e in product(("100", "1000"), ("never", "sound")))
        out.extend(Way("dominance", facts, d, "copied") for d in ("100", "1000"))
        out.extend(Way("dominance", facts, d, e) for d, e in product(("50+50", "500+500"), ("never", "sound")))
        out.append(Way("both", facts, "1000", "sound"))
    return out


class Run(NamedTuple):
    reply: str
    rounds: int
    steps: int
    divisors: int
    micros: int
    peak: int
    archive: int
    pushed: int
    left: str
    lines: int
    evidence: str
    state: str

    def answered(self) -> bool:
        return self.reply != "stopped"

    def short(self) -> str:
        return self.reply if self.answered() else f"stopped: {self.evidence}"


def parse(fields: list[str], r: Any, facts: int, allowance: int | None, pivots: int = 2000) -> Run:
    name, value, reply, rounds, steps, divisors, micros, state, left, size, evidence = fields
    assert (name, value) == (r.name, r.value), name
    if reply == "excluded":
        assert not evidence.startswith("{") and m34.refutes(r.unknowns, r.rows(), evidence), f"{name}: the derivation fails"
    elif reply == "point":
        assert m34.holds(r, m34.ast.literal_eval(evidence)), f"{name}: the point fails"
    active, peak, kept, came, pushed, evicted = map(int, state.split(",")) if state != "-" else (0,) * 6
    assert active <= peak <= facts and kept <= 1000 and int(steps) <= pivots, f"{name}: a limit is exceeded"
    assert (divisors == "-") == (allowance is None) and (allowance is None or int(divisors) <= allowance), f"{name}: too many divisors"
    # A stop says that a divisor was left out exactly if one was in the second part.
    if reply == "stopped":
        assert (left == "-") == (evidence.split()[0] not in ("exhausted", "skipped")), f"{name}: the status is wrong"
        assert left == "-" or evidence.split()[0] == left.split()[0], f"{name}: the status is wrong"
    return Run(reply, int(rounds), int(steps), 0 if divisors == "-" else int(divisors), int(micros), peak, kept, pushed, left,
               int(size.split(",")[0]) if size != "-" else 0, evidence, state)


def read(path: Path, asked: list[Any], way: Way) -> list[Run]:
    return [parse(text.rstrip("\n").split("\t"), r, way.facts, way.allowance()) for text, r in zip(path.open(), asked, strict=True)]


def median(where: Path, name: str, way: Way, asked: list[Any]) -> list[Run]:
    first, *others = (read(p, asked, way) for k in (1, 2, 3) if (p := where / f"{name}.{way}.{k}").exists())
    assert len(others) == 2 or (name == "thousands" and way.divisors == "any" and not others), f"{name}.{way}: runs are missing"
    if not others:
        return first
    found = []
    for x, *ys in zip(first, *others, strict=True):
        assert all(y._replace(micros=x.micros) == x for y in ys), f"{name}: the runs differ"
        found.append(x._replace(micros=sorted([x.micros, *(y.micros for y in ys)])[1]))
    return found


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, all {sum(xs)}"


def theorems(names: list[str], runs: dict[Way, list[Run]]) -> tuple[int, int]:
    """`find_whole` and `find_early`, as far as a run shows their premises. How often each was applied."""
    whole = early = 0
    for way, xs in runs.items():
        if way.early == "never":
            base, sound = runs[way._replace(divisors="any", early="")], runs[way._replace(early="sound")]
            for name, x, b, s in zip(names, xs, base, sound, strict=True):
                allowance = way.allowance()
                assert allowance is not None
                # Fewer divisors than the smaller allowance, so none was left out.
                enough = x.divisors < min(map(int, way.divisors.split("+")))
                if enough:
                    whole += 1
                    assert (x.reply, x.rounds, x.steps, x.evidence, x.state) == (b.reply, b.rounds, b.steps, b.evidence, b.state), f"{name} {way}: not step M51's"
                if enough or "+" in way.divisors:
                    early += 1
                    assert (x.answered(), x.rounds, x.steps) == (s.answered(), s.rounds, s.steps), f"{name} {way}: the early stop changes the work"
                    assert not x.answered() or (x.reply, x.evidence) == (s.reply, s.evidence), f"{name} {way}: the early stop changes an answer"
    return whole, early


def compare(word: str, names: list[str], xs: list[Run], base: list[Run]) -> None:
    out = []
    for reply in ("excluded", "point"):
        lost = [n for n, x, b in zip(names, xs, base, strict=True) if b.reply == reply != x.reply]
        won = [n for n, x, b in zip(names, xs, base, strict=True) if x.reply == reply != b.reply]
        out.append(f"{reply}: lost {len(lost)} {lost[:6]}, gained {len(won)} {won[:6]}")
    print(f"    against {word}:", "; ".join(out))


def show(title: str, names: list[str], runs: dict[Way, list[Run]]) -> None:
    print(f"\n== {title}: {len(names)} requests")
    for way, xs in runs.items():
        print(f"  {way}:", dict(sorted(Counter(x.short() for x in xs).items())))
        print("    microseconds:", spread([x.micros for x in xs]))
        print("    divisors:", spread([x.divisors for x in xs]) if way.divisors != "any" else "not counted")
        print("    steps:", spread([x.steps for x in xs]))
        print("    archive:", spread([x.archive for x in xs]), "| facts at the limit:", sum(x.peak == way.facts for x in xs), "| of these a fact pushed out:",
              sum(x.peak == way.facts and x.pushed > 0 for x in xs))
        if way.divisors != "any":
            compare("no limit", names, xs, runs[way._replace(divisors="any", early="")] if way.policy != "both" else runs[Way("dominance", way.facts, "any", "")])
        if way.early in ("sound", "copied") and way.policy != "both":
            compare("never stopping early", names, xs, runs[way._replace(early="never")])
        if way.policy == "dominance" and way.early != "copied" and "+" not in way.divisors:
            compare("append", names, xs, runs[way._replace(policy="append")])
        if "+" in way.divisors:
            compare("one allowance", names, xs, runs[way._replace(divisors=str(way.allowance()))])
        if way.divisors == "100":
            compare("1000", names, xs, runs[way._replace(divisors="1000")])


def lost(where: Path) -> None:
    asked = {r.name: r for r in m34.requests(where / "lost.in")}
    seen: dict[tuple[str, str, str], dict[tuple[int, int], Run]] = {}
    for text in (where / "lost.runs").open():
        policy, divisors, pivots, early, *fields = text.rstrip("\n").split("\t")
        seen.setdefault((fields[0], policy, early), {})[int(divisors), int(pivots)] = parse(fields, asked[fields[0]], 60, int(divisors), int(pivots))
    print("\n== the four reported points: the replies for each number of divisors and simplex steps (. no answer, P a point)")
    for (name, policy, early), found in sorted(seen.items()):
        rows = (f"{d}: " + "".join("P" if found[d, p].answered() else "." for p in (250, 500, 1000, 2000, 4000)) for d in (0, 30, 100, 300, 1000))
        print(f"  {name} {policy} {early}:", ", ".join(rows))
        full = found[1000, 2000]
        print("    with 1000 and 2000:", full.short(), "| rounds", full.rounds, "| steps", full.steps, "| divisors", full.divisors, "| state", full.state)


def main() -> None:
    where = Path(sys.argv[1])
    controls: tuple[list[str], dict[Way, list[Run]]] = ([], {way: [] for way in ways()})
    whole = early = 0
    for name in SETS:
        asked = m34.requests(where / f"{name}.in")
        runs = {way: median(where, name, way, asked) for way in ways()}
        names = [r.name for r in asked]
        for i, n in enumerate(names):
            assert not {"excluded", "point"} <= {xs[i].reply for xs in runs.values()}, f"{n}: a contradiction"
        w, e = theorems(names, runs)
        whole, early = whole + w, early + e
        if name in ("m33", "m45", "parts"):
            controls[0].extend(names)
            for way, xs in runs.items():
                controls[1][way].extend(xs)
        else:
            show(name, names, runs)
        if name == "parts":
            show("m33, m45 and parts", *controls)
    print(f"\nfind_whole held on {whole} runs with enough divisors, and find_early on {early} pairs")
    lost(where)


if __name__ == "__main__":
    main()
