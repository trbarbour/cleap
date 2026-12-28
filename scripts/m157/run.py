#!/usr/bin/env python3
"""Step M157: how often the search's own derivation gives an amount, as PROTOCOL.md describes.

    python3 scripts/m157/run.py ask DIR [GROUP]   # writes DIR/runs.jsonl, one line for each request; with GROUP, only the groups that start with it
    python3 scripts/m157/run.py tables FILE       # judges every line without Lean, and prints the report's tables

First `lake build` in the project and here.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("lu1", "lu3")]
import check as lu3  # type: ignore[import-not-found,unused-ignore]  # noqa: E402
import weeks as lu1  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

JOBS = os.cpu_count() or 1
SEED = 1571
HELD = 60
BOX = 40
"""The systems are searched up to this number in every unknown."""
ENOUGH = 0.95
AMOUNTS = ("exactly", "short", "open")
RUN = "⟨0, Cleap.Bridge.defaultSchedule, 2⟩"
Numbers = tuple[int, ...]
Possible = Callable[[Numbers], bool]


@dataclass(frozen=True)
class Ask:
    group: str
    key: str
    lean: str
    names: tuple[str, ...] = ()
    """Of the inputs, the last one first, as Lean counts them."""
    today: Numbers = ()
    possible: Possible | None = None
    """Whether there is a result at these inputs. `None` if nothing but Lean knows."""
    declared: str = ""
    boxed: bool = False
    """`possible` is only certain when it says yes."""


# Desks: the inputs are the four needs, three weeks, the budget, twelve least hours and twelve most hours.
DESK = (*(f"need{d}" for d in lu3.DAYS), "ada", "ben", "cyn", "budget", *(f"l{c}" for c in lu3.CELLS), *(f"m{c}" for c in lu3.CELLS))


def numbers(d: lu3.Desk) -> Numbers:
    return (*d.need, *d.week, d.budget, *d.least, *d.most)


def as_desk(xs: Numbers) -> lu3.Desk:
    return lu3.Desk(xs[:4], xs[4:7], xs[7], xs[8:20], xs[20:])


@cache
def desk_possible(back: Numbers) -> bool:
    d = as_desk(back[::-1])
    return all(lo <= hi for lo, hi in zip(d.least, d.most)) and bool(lu3.possible(d))


def desk(group: str, key: str, d: lu3.Desk) -> Ask:
    return Ask(group, key, f"{d.lean()}.plan", DESK[::-1], numbers(d)[::-1], desk_possible)


def week_possible(back: Numbers) -> bool:
    """Each day Ada does some hours from `lo` to `hi` and Ben the rest. All sums between those of `lo` and of `hi` can be had, so only the sum matters. `tables` compares this with step LU1's count."""
    need, ada, ben = back[::-1][:3]
    days = list(zip(back[::-1][3:8], back[::-1][8:]))
    lo, hi = [max(0, need - b) for _, b in days], [min(a, need) for a, _ in days]
    return all(x <= y for x, y in zip(lo, hi)) and max(sum(lo), len(days) * need - ben) <= min(sum(hi), ada)


def week(group: str, w: lu1.Week) -> Ask:
    return Ask(group, w.name, "ask ⟨" + ", ".join(map(str, w.hours)) + "⟩", lu1.NAMES[::-1], w.hours[::-1], week_possible)


def places() -> Iterator[Ask]:
    """The requests of the checked-in files. What stands between two of them comes before the second."""
    text = (HERE.parent / "m33" / "Client.lean").read_text()
    first = text[:text.index("\nsection\n")].count("\n") + 1
    before = ""
    for n, x in enumerate(text.split("\n"), 1):
        if n <= first or x.startswith(("client_requests", "set_option m33")):
            continue
        m = re.fullmatch(r"(open .* in )?client_(any|value) (\S+) (.*)", x)
        if m is None:
            before += x + "\n"
        else:
            yield Ask("places", f"{n} {m[2]} {m[3]} {m[4]}", f"{m[3]}.{'replyAny' if m[2] == 'any' else 'reply'} {m[4]} {RUN}", declared=before + (m[1] or ""))
            before = ""


def changed(r: random.Random, base: Numbers) -> Numbers:
    xs = list(base)
    for i in r.sample(range(len(xs)), r.randint(1, 3)):
        xs[i] = max(0, xs[i] + r.choice((-1, 1)) * r.randint(1, 5))
    return tuple(xs)


def new_desks(r: random.Random) -> Iterator[Ask]:
    base = numbers(lu3.BASE)
    while True:
        xs = changed(r, base)
        if not desk_possible(xs[::-1]):
            yield desk("new desks", " ".join(f"{n}={x}" for n, x, b in zip(DESK, xs, base) if x != b), as_desk(xs))


def new_weeks(r: random.Random) -> Iterator[Ask]:
    while True:
        xs = changed(r, lu1.BASE)
        if not week_possible(xs[::-1]):
            yield week("new weeks", lu1.Week(" ".join(f"{n}={x}" for n, x, b in zip(lu1.NAMES, xs, lu1.BASE) if x != b), xs))


@dataclass(frozen=True)
class System:
    """Guards `c · x + side · input ≤ 0`, one input for each guard."""

    unknowns: int
    guards: tuple[tuple[Numbers, int], ...]

    def possible(self, back: Numbers) -> bool:
        """All points are tried but for the last unknown, for which each guard is a bound."""
        rows = [(cs, side * k) for (cs, side), k in zip(self.guards, back[::-1])]
        for xs in itertools.product(range(BOX + 1), repeat=self.unknowns - 1):
            lo, hi = 0, BOX
            for cs, k in rows:
                c, rest = cs[-1], k + sum(c * x for c, x in zip(cs, xs))
                if c > 0:
                    hi = min(hi, -rest // c)
                elif c < 0:
                    lo = max(lo, -(-rest // -c))
                elif rest > 0:
                    hi = -1
            if lo <= hi:
                return True
        return False

    def fractions(self, back: Numbers) -> bool:
        """Whether fractions satisfy the guards: the unknowns are eliminated one by one (Fourier and Motzkin)."""
        n = self.unknowns
        rows = {(*cs, side * k) for (cs, side), k in zip(self.guards, back[::-1])} | {tuple(-int(j == i) for j in range(n + 1)) for i in range(n)}
        for i in range(n):
            up, down = [r for r in rows if r[i] > 0], [r for r in rows if r[i] < 0]
            rows = {r for r in rows if r[i] == 0} | {tuple(-d[i] * x + u[i] * y for x, y in zip(u, d)) for u in up for d in down}
        return all(r[n] <= 0 for r in rows)

    def lean(self, q: str) -> str:
        def side(cs: Iterable[int], k: str) -> str:
            return " + ".join([f"{c} * x{i}" for i, c in enumerate(cs) if c > 0] + [k] * bool(k)) or "0"
        free = "; ".join([f"let k{j} : N := free" for j in range(len(self.guards))] + [f"let x{i} : N := free" for i in range(self.unknowns)])
        atoms = [f"atom!({side(cs, f'k{j}' if s > 0 else '')} ≤ {side([-c for c in cs], f'k{j}' if s < 0 else '')})" for j, (cs, s) in enumerate(self.guards)]
        public = " ".join(f"k{j}" for j in range(len(self.guards)))
        return (f"@[logic] def {q} : N :=\n  {free}\n  {' &> '.join([*atoms, 'x0'])}\n#logic_graph {q} public {public}\n"
                f"#logic_neg_table {q} rules [guardAtom, letFree, guardsClash, freeN]\n")


def systems(r: random.Random, group: str = "systems") -> Iterator[Ask]:
    for turn in itertools.count():
        n, m = r.randint(2, 3), r.randint(3, 5)
        guards = tuple((tuple(r.randint(-5, 5) for _ in range(n)), r.choice((-1, 1))) for _ in range(m))
        ks = tuple(r.randint(0, 20) for _ in range(m))
        s = System(n, guards)
        if all(any(cs) for cs, _ in guards) and (group == "systems" or s.fractions(ks[::-1])) and not s.possible(ks[::-1]):
            q = f"{group}{turn}"
            yield Ask(group, f"{q} {guards} {ks}", f"{q}.replyAny (Request.any ({q}.input {' '.join(map(str, ks))})) {RUN}", tuple(f"k{j}" for j in reversed(range(m))),
                      ks[::-1], cache(s.possible), s.lean(q), boxed=True)


def halves(r: random.Random) -> Iterator[Ask]:
    return systems(r, "halves")


def asks() -> list[Ask]:
    out = [desk(f"desks x{m}", k, d.times(m)) for m in (1, 4) for k, d in lu3.DESKS.items() if k[0] in "bD"]
    out += [week(f"weeks x{m}", w.scaled(m)) for m in (1, 4, 60) for w in lu1.weeks()]
    out += places()
    for make in (new_desks, new_weeks, systems, halves):
        found: dict[str, Ask] = {}
        for a in make(random.Random(f"{SEED} {make.__name__}")):
            found.setdefault(a.key, a)
            if len(found) == HELD:
                break
        out += found.values()
    return out


def ask(out: Path, group: str) -> None:
    chosen = [(i, a) for i, a in enumerate(asks()) if a.group.startswith(group)]
    head = "import Amounts\nimport Cleap.Bridge.LU1Client\nimport Cleap.Bridge.LU3Client\n"
    client = (HERE.parent / "m33" / "Client.lean").read_text()
    imports = "\n".join(re.findall(r"^import (?!Request).*$", client, re.M)) + "\n"
    files: dict[str, str] = {}
    for part in range(JOBS):
        mine = [x for x in chosen if x[1].group != "places"][part::JOBS]
        opened = "open Cleap.Std (N)\nopen Cleap.Bridge.NegTable Cleap.Bridge.LU1Client Cleap.Bridge.LU3Client\n"
        files[f"ask{part}"] = head + opened + "".join(f'{a.declared}m157_ask "{i}" {a.lean}\n' for i, a in mine)
    files["places"] = head + imports + "".join(f'{a.declared}m157_ask "{i}" {a.lean}\n' for i, a in chosen if a.group == "places")

    def lean(name: str) -> str:
        path = out / f"{name}.lean"
        path.write_text(files[name])
        r = subprocess.run(["lake", "env", "lean", "-Dbackward.match.sparseCases=false", str(path)], cwd=HERE, capture_output=True, text=True, check=False)
        if r.returncode:
            print(name, r.stdout[-2000:], r.stderr[-2000:], file=sys.stderr)
        return r.stdout

    with ThreadPoolExecutor(JOBS) as pool:
        said = "".join(pool.map(lean, files))
    replies = {int(r["key"]): r["reply"] for x in said.splitlines() if x.startswith("M157\t") for r in [json.loads(x.removeprefix("M157\t"))]}
    missing = [a.key for i, a in chosen if i not in replies]
    if missing:
        sys.exit(f"no line for {missing}")
    (out / "runs.jsonl").write_text("".join(json.dumps({"index": i, "group": a.group, "key": a.key, **replies[i]}, ensure_ascii=False) + "\n" for i, a in chosen))
    print(f"{len(chosen)} requests")


def judge(a: Ask, e: dict[str, object]) -> str:
    """What is wrong with one amount, by looking for results without Lean. Empty if nothing is."""
    assert a.possible is not None
    i, amount, number, up = e["input"], e["amount"], e["number"], e["atLeast"]
    assert isinstance(i, int) and isinstance(amount, int) and isinstance(number, int)
    way = 1 if up else -1

    def at(n: int) -> bool:
        assert a.possible is not None
        return n >= 0 and a.possible((*a.today[:i], n, *a.today[i + 1:]))

    if number - a.today[i] != way * amount:
        return "not the distance"
    # An amount can be large at scale 60. Then so many numbers are tried on the way, the last ones first.
    steps = range(amount - 1, 0, -1)
    if any(at(a.today[i] + way * k) for k in steps[:200]):
        return "a smaller change has a result"
    if e["how"] == "exactly" and not at(number) and not a.boxed:
        return "no result at the bound"
    if e["how"] in ("short", "never") and at(number):
        return "a result at the bound"
    return ""


def tables(path: Path) -> None:
    every = asks()
    rows = [json.loads(x) for x in path.read_text().splitlines()]
    wrong = [f"week_possible at {w.hours}" for w in (*lu1.weeks(), *(lu1.Week("", a.today[::-1]) for a in every if a.group == "new weeks")) if week_possible(w.hours[::-1]) != lu1.possible(w)]
    print(f"{'group':12s} {'asked':>5s} {'yes':>4s} {'other':>5s} {'value':>5s} | {'no':>4s} {'always':>6s} {'suited':>6s} {'exact':>5s} | {'exactly':>7s} {'short':>5s} {'open':>4s} {'never':>5s} {'withheld':>8s} {'unused':>6s} | divided, suited")
    ways: Counter[str] = Counter()
    reasons: Counter[tuple[str, str]] = Counter()
    unsuited: list[str] = []
    for group in dict.fromkeys(r["group"] for r in rows):
        mine = [r for r in rows if r["group"] == group]
        ends: Counter[str] = Counter()
        no = [r for r in mine if r["said"] == "no" and not r["value"]]
        suited = [r for r in no if any(e["how"] in AMOUNTS for e in r["endings"])]
        always = [r for r in no if re.fullmatch(r"\[[0, ]*\] [1-9]\d*", r["weighted"])]
        exact = [r for r in no if any(e["how"] == "exactly" for e in r["endings"])]
        for r in mine:
            a = every[r["index"]]
            assert (a.group, a.key) == (r["group"], r["key"])
            if r["said"] not in ("yes", "no"):
                ways[f"{group}: {r['said'][:110]}"] += 1
            if a.possible is not None and r["said"] in ("yes", "no") and a.possible(a.today) != (r["said"] == "yes") and not (a.boxed and r["said"] == "yes"):
                wrong.append(f"{group}, {a.key}: says {r['said']}")
            for e in r.get("endings", ()):
                how = e["how"]
                kind = how if how in (*AMOUNTS, "never") else "unused" if how.startswith("(noInput") else "withheld"
                ends[kind] += 1
                if kind == "withheld":
                    reasons[group, re.sub(r"\(Int\.negSucc \d+\)|\d+", "·", how)] += 1
                if how.startswith("fault"):
                    wrong.append(f"{group}, {a.key}: {how}")
                elif kind in (*AMOUNTS, "never") and a.possible is not None and (problem := judge(a, e)):
                    wrong.append(f"{group}, {a.key}, {a.names[e['input']]}: {problem}")
        unsuited += [f"{group}, {r['key']}: {r['weighted']}" for r in no if r not in suited and r not in always]
        said = Counter(r["said"] if r["said"] in ("yes", "no") else "other" for r in mine)
        divided = [r for r in no if r["divides"]]
        print(f"{group:12s} {len(mine):5d} {said['yes']:4d} {said['other']:5d} {sum(r['said'] == 'no' and r['value'] for r in mine):5d} | {len(no):4d} {len(always):6d} {len(suited):6d} {len(exact):5d} | {ends['exactly']:7d} "
              f"{ends['short']:5d} {ends['open']:4d} {ends['never']:5d} {ends['withheld']:8d} {ends['unused']:6d} | {len(divided)}, {sum(r in suited for r in divided)}")
        if group in ("new desks", "new weeks") and len(suited) < ENOUGH * (len(no) - len(always)):
            print(f"  under {ENOUGH:.0%}")
    print("\nwithheld, without the inputs that the derivation doesn't use:")
    for (group, reason), n in sorted(reasons.items()):
        print(f"  {n:4d} {group}: {reason}")
    print("\nno amount for any input:" + "".join(f"\n  {x}" for x in unsuited))
    print("\nnot answered by the search:")
    for way, n in sorted(ways.items()):
        print(f"  {n:4d} {way}")
    print(f"\nwrong: {len(wrong)}" + "".join(f"\n  {x}" for x in wrong))
    if wrong:
        sys.exit(1)


def main(args: list[str]) -> None:
    match args:
        case ["ask", out, *group]:
            Path(out).mkdir(parents=True, exist_ok=True)
            ask(Path(out).resolve(), "".join(group))
        case ["tables", path]:
            tables(Path(path))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
