#!/usr/bin/env python3
"""Step M73: the requests of the measurement, and the check of the runs of `m73` (PROTOCOL.md).

    measure.py cases DIR   writes DIR/*.in
    measure.py check DIR   checks each reply of DIR/*.out again and prints the counts

What step M44 leaves is made again with `scripts/m44/measure.py`, and the rows of a class with `scripts/m61/measure.py`."""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Any, NamedTuple

HERE = Path(__file__).resolve().parent


def load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, HERE.parent / name / "measure.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


m61: Any = load("m61")
m44: Any = m61.m44
m45: Any = m61.m45
from check import draws  # type: ignore[import-not-found]  # noqa: E402
from join import derived  # type: ignore[import-not-found]  # noqa: E402

Row = tuple[list[int], int]
Point = tuple[int, ...]
RANKS = ("written", "smallest", "looked", "nearest")
ORDERS = ("upwards", "near", "moved")
CAP = 256
WITHIN = (1, 2, 4, 8, 16)


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]

    def line(self) -> str:
        return f"{self.name}\t{self.unknowns}\t{';'.join(map(m44.show, self.guards))}\n"


def maker(seed: int) -> Callable[[int, int], int]:
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)
    return rnd


def small(letter: str, seed: int, even: bool) -> Iterator[Request]:
    rnd = maker(seed)
    for i in range(2000):
        n, m = rnd(2, 4), rnd(3, 6)
        guards = [([rnd(-3, 3) for _ in range(n)], rnd(-6, 6)) for _ in range(m)]
        yield Request(f"{letter}:{i}", n, [(cs[:-1] + [2 * rnd(-1, 1)], k) for cs, k in guards] if even else guards)


def wide(letter: str, seed: int) -> Iterator[Request]:
    rnd = maker(seed)
    for i in range(900):
        n, m, d = rnd(5, 7), rnd(5, 10), rnd(2, 4)
        yield Request(f"{letter}:{i}", n, [([rnd(-3, 3) for _ in range(n - 1)] + [d * rnd(-1, 1)], rnd(-6, 6)) for _ in range(m)])


def requests() -> dict[str, list[Request]]:
    missed = next(r for r in m45.requests()["even"] if r.name == "Q:734")
    return {"mixed": [*small("U", 731, False), *small("V", 732, False)], "even": [*small("W", 733, True), *small("X", 734, True)], "wide": list(wide("Y", 735)),
            "missed": [Request(*missed)]}


class Said(NamedTuple):
    reply: str
    evidence: str
    classes: int
    steps: int


class Hard(NamedTuple):
    """A system on which the finder gives up."""
    request: Request
    said: dict[str, Said]

    def column(self, i: int, order: str) -> Said:
        return self.said[f"at {i}/{order}"]


def solves(r: Request, y: Point) -> bool:
    return len(y) == r.unknowns and min(y) >= 0 and all(m44.total(g, y) <= 0 for g in r.guards)


def check_said(r: Request, s: Said) -> tuple[int, int]:
    """Checks a point or a tree. For a tree the number of leaves and that of all cases."""
    assert s.classes <= CAP
    if s.reply == "point":
        assert solves(r, tuple(map(int, s.evidence.split(",")))), (r.name, s)
    if s.reply != "excluded":
        return 0, 0
    tokens = iter(s.evidence.split(" "))
    d, qs = m44.needs(r.guards, int(next(tokens)))
    others = r.unknowns - 1
    found = list(m61.leaves(d, (None,) * others, tokens))
    assert next(tokens, None) is None
    for at, text in found:
        assert derived((others, [m61.class_row(d, at, q) for q in qs]), text), (r.name, at)
    if d ** others <= m61.FULL:
        for y in product(range(d), repeat=others):
            assert sum(all(c is None or c == x for c, x in zip(at, y, strict=True)) for at, _ in found) == 1
    if r.unknowns <= 4:
        assert not any(solves(r, y) for y in product(range(m61.SMALL), repeat=r.unknowns)), r.name
    return len(found), d ** others


def holds(d: int, q: Any, y: Point) -> bool:
    if isinstance(q, m44.Pair):
        return bool(-(-m44.total(q.lower, y) // d) * d + m44.total(q.upper, y) <= 0)
    return bool(m44.total(q, y) <= 0)


def check_hint(r: Request, i: int, y: Point) -> int:
    """The point satisfies the rows, and no hidden number completes it. Its score for `nearest`."""
    d, qs = m44.needs(r.guards, i)
    assert min(y) >= 0 and all(holds(d, q, y) for q in qs if not isinstance(q, m44.Pair))
    bad = [q for q in qs if not holds(d, q, y)]
    assert bad and m44.least(r.guards, i, y) == "-"
    due = [min((sum(c % d != 0 for c in b[0]) for b in (q.lower, q.upper))) for q in bad]
    return int(d ** min((k for k in due if k), default=0))


def predicted(h: Hard, rank: str, order: str) -> tuple[str, int]:
    """The reply and the classes of a pair of advice, from the looks and the columns alone. The limit isn't reached in what is compared."""
    r = h.request
    columns = list(range(1, r.unknowns))
    magnitude = {i: m44.needs(r.guards, i)[0] for i in columns}
    used = 0
    looks = rank in ("looked", "nearest")
    if looks:
        for i in columns:
            used += 1
            if h.said[f"root {i}"].reply in ("point", "excluded"):
                return h.said[f"root {i}"].reply, used
    if rank == "smallest":
        columns.sort(key=lambda i: magnitude[i])
    if rank == "nearest":
        def score(i: int) -> int:
            root = h.said[f"root {i}"]
            return check_hint(r, i, tuple(map(int, root.evidence.split(",")))) if root.reply == "hint" else int(magnitude[i] ** (r.unknowns - 1))
        columns.sort(key=score)
    for i in columns:
        at = h.column(i, order)
        used += at.classes - looks
        if at.reply != "stopped":
            return at.reply, used
    return "stopped", used


def in_turns(h: Hard, order: str) -> int:
    """The classes if the hidden unknowns took turns, one class each, until one of them has an answer. Computed from the columns alone, no run."""
    columns = [h.column(i, order) for i in range(1, h.request.unknowns)]
    first, at = min((c.classes, k) for k, c in enumerate(columns) if c.reply != "stopped")
    return sum(min(c.classes, first if k <= at else first - 1) for k, c in enumerate(columns))


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"{sum(ys)} (median {ys[len(ys) // 2]}, 95% {ys[len(ys) * 95 // 100]}, most {ys[-1]})"


def show(title: str, hard: list[Hard]) -> None:
    print(f"\n{title}: {len(hard)} systems on which the finder gives up")
    if not hard:
        return
    roots = Counter(s.reply for h in hard for k, s in h.said.items() if k.startswith("root"))
    print(f"  looks at the hidden unknowns with nothing fixed: {dict(roots)}; systems with a point at some look {sum(any(s.reply == 'point' for k, s in h.said.items() if k.startswith('root')) for h in hard)}"
          f", with a hint and no point {sum(any(s.reply == 'hint' for k, s in h.said.items() if k.startswith('root')) and not any(s.reply == 'point' for k, s in h.said.items() if k.startswith('root')) for h in hard)}")

    def line(name: str, xs: list[Said]) -> None:
        within = ", ".join(str(sum(x.classes <= k and x.reply != "stopped" for x in xs)) for k in WITHIN)
        print(f"  {name:17} answers {sum(x.reply != 'stopped' for x in xs)}; classes {spread([x.classes for x in xs])}; steps {sum(x.steps for x in xs)}; within {WITHIN}: {within}")
    for rank in RANKS:
        for order in ORDERS:
            line(f"{rank}/{order}", [h.said[f"{rank}/{order}"] for h in hard])
    for order in ORDERS:
        columns = [[h.column(i, order) for i in range(1, h.request.unknowns)] for h in hard]
        line(f"best/{order}", [min((c for c in cs if c.reply != "stopped"), key=lambda c: c.classes, default=cs[0]) for cs in columns])
        flat = [c for cs in columns for c in cs]
        line(f"each/{order}", flat)
        print(f"    without an answer: {Counter(c.evidence.split(':')[1] for c in flat if c.reply == 'stopped')}")
    print(f"  taking turns, computed from the columns: classes {spread([in_turns(h, 'upwards') for h in hard])}")
    for order in ("near", "moved"):
        pairs = [(h.column(i, "upwards"), h.column(i, order)) for h in hard for i in range(1, h.request.unknowns)]
        print(f"  {order} against upwards, {len(pairs)} columns alone: fewer classes {sum(b.classes < a.classes for a, b in pairs)}, more {sum(b.classes > a.classes for a, b in pairs)}")
    for a, b in [("written", "looked"), ("looked", "nearest"), ("written", "nearest"), ("written", "smallest")]:
        cs = [(h.said[f"{a}/upwards"].classes, h.said[f"{b}/upwards"].classes) for h in hard]
        print(f"  {b} against {a}: fewer classes {sum(y < x for x, y in cs)}, more {sum(y > x for x, y in cs)}")


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    everything: list[Hard] = []
    count: Counter[str] = Counter()
    for name, rs in requests().items():
        said: dict[str, dict[str, Said]] = {}
        for text in (out / f"{name}.out").read_text().splitlines():
            who, what, reply, evidence, classes, steps = text.split("\t")
            assert what not in said.setdefault(who, {})
            said[who][what] = Said(reply, evidence, int(classes), int(steps))
        assert list(said) == [r.name for r in rs]
        finder = Counter(s["finder"].reply for s in said.values())
        trees: list[tuple[int, int]] = []
        hard: list[Hard] = []
        for r in rs:
            mine = said[r.name]
            direct = mine["finder"].reply
            for what, s in mine.items():
                if what == "finder":
                    continue
                count["replies"] += 1
                if what.startswith("root"):
                    if s.reply == "hint":
                        check_hint(r, int(what[5:]), tuple(map(int, s.evidence.split(","))))
                        count["hints"] += 1
                    continue
                tree = check_said(r, s)
                if s.reply == "excluded":
                    trees.append(tree)
                assert not (direct == "excluded" and s.reply == "point")
            assert len({s.reply for w, s in mine.items() if s.reply in ("point", "excluded")}) <= 1, r.name
            if direct == "stopped":
                h = Hard(r, mine)
                hard.append(h)
                for rank in RANKS:
                    for order in ORDERS:
                        s = mine[f"{rank}/{order}"]
                        guess = predicted(h, rank, order)
                        if guess[1] <= CAP:
                            assert guess == (s.reply, s.classes), (r.name, rank, order, guess, s)
                            count["predicted"] += 1
                        else:
                            assert s.reply == "stopped"
                            count["at the limit"] += 1
        print(f"\n{name}: {len(rs)} systems; the finder on the original rows: {dict(finder)}")
        asked = [s for x in said.values() if x["finder"].reply == "excluded" for w, s in x.items() if w != "finder"]
        if asked:
            print(f"  where it excludes, two pairs of advice: {dict(Counter(s.reply for s in asked))}; leaves {sum(a for a, _ in trees)} for {sum(b for _, b in trees)} cases, most in a tree {max(a for a, _ in trees)}")
        show(name, hard)
        if name != "missed":
            everything += hard
        else:
            for what, s in hard[0].said.items() if hard else []:
                print(f"    {what}: {s}")
    show("all new sets", everything)
    print(f"\n{dict(count)}; all agree")


if __name__ == "__main__":
    main()
