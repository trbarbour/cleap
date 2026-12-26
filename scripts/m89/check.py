#!/usr/bin/env python3
"""Step M89: the requests of the measurement, the check of the replies, and the tables (PROTOCOL.md).

    check.py cases DIR            writes DIR/m52.*.in and DIR/m53.*.in
    check.py replies DIR LIMIT    computes each reply of DIR/*.out again and counts them
    check.py times DIR            the sums of the medians in DIR/*.times"""
import importlib.util
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from itertools import permutations, product
from math import gcd
from pathlib import Path
from statistics import median
from types import ModuleType
from typing import NamedTuple

HERE = Path(__file__).resolve().parent


def script(name: str, path: str) -> ModuleType:
    """Another step's script. Two of them have the same file name, so they are loaded by their path."""
    spec = importlib.util.spec_from_file_location(name, HERE.parent / path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


m35, m44 = script("m35cases", "m35/cases.py"), script("m44measure", "m44/measure.py")

Row = tuple[list[int], int]
WAYS = {"m52": ("driver", "end", "made", "cleaned"), "m53": ("driver", "end", "made")}


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]


def requests() -> dict[str, list[Request]]:
    """The old sets of steps M35 and M44, and new ones of the same shapes from seeds that nothing else uses."""
    old = {f"m52.{k}": rs for k, rs in m35.requests().items()} | {f"m53.{k}": rs for k, rs in m44.requests().items()}
    new = {"m52.held": [*m35.dense("Y", 89, 1000, 2), *m35.few("Z", 90, 1000, False)], "m53.held": m44.made("Y", 91, 3, 6)}
    return {k: [Request(r.name, r.unknowns, r.guards) for r in rs] for k, rs in (old | new).items()}


def never(r: Row) -> bool:
    return r[1] > 0 and min(r[0], default=0) >= 0


def norm(r: Row) -> Row:
    g = gcd(*r[0])
    return ([c // g for c in r[0]], -(-r[1] // g)) if g else r


def pointwise(rows: list[Row]) -> list[Row]:
    """Step M42's rule: a row goes if it always holds, or if a row that is left after it is at least as large everywhere."""
    out: list[Row] = []

    def over(s: Row, r: Row) -> bool:
        return s[1] >= r[1] and all(a >= b for a, b in zip(s[0], r[0], strict=True))
    for r in reversed(rows):
        if over(([0] * len(r[0]), 0), r) or any(over(s, r) for s in out):
            continue
        out = [r, *(s for s in out if not over(r, s))]
    return out


def around(rows: list[Row]) -> list[Row]:
    return pointwise([norm(r) for r in pointwise(rows)])


def driver52(guards: list[Row], n: int, order: tuple[int, ...], limit: int) -> Iterator[tuple[str, bool]]:
    """After each link: what the driver says there if it says anything, and whether a row can't hold."""
    names, made = list(range(n)), guards
    for x in order:
        rows = around(made)
        assert any(map(never, rows)) == any(map(never, made))
        i = names.index(x)
        if any(abs(cs[i]) > 1 for cs, _ in rows):
            yield "coefficient", any(map(never, rows))
            return
        free, lower, upper = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, -1, 1))
        needed = len(free) + len(upper) + len(lower) * len(upper)
        yield f"rows:{needed}" if needed > limit else "", any(map(never, rows))
        if needed > limit:
            return
        made = free + upper + [([a + b for a, b in zip(lo, up, strict=True)], k + m) for lo, k in lower for up, m in upper]
        names.remove(x)
    yield "complete", any(map(never, around(made)))


def driver53(guards: list[Row], n: int, order: tuple[int, ...], limit: int) -> Iterator[tuple[str, bool]]:
    names, rows = list(range(n)), guards
    for x in order:
        i = names.index(x)
        low, up = (sum(s * cs[i] > 0 for cs, _ in rows) for s in (-1, 1))
        needed = len(rows) - low + low * up
        yield f"rows:{needed}" if needed > limit else "", any(map(never, rows))
        if needed > limit:
            return
        left = m44.needs(rows, i)[1]
        plain = [q for q in left if not isinstance(q, m44.Pair)]
        if len(plain) < len(left):
            yield "residual", any(map(never, plain))
            return
        rows = plain
        names.remove(x)
    yield "complete", any(map(never, rows))


DRIVERS: dict[str, Callable[[list[Row], int, tuple[int, ...], int], Iterator[tuple[str, bool]]]] = {"m52": driver52, "m53": driver53}


class Order(NamedTuple):
    before: str
    """What the driver says."""
    links: int
    """The links until it says so."""
    found: int | None
    """The links until a row came up that can't hold."""

    @property
    def kind(self) -> str:
        return self.before.split(":")[0]


def expected(driver: str, o: Order, bad_end: bool) -> list[str]:
    made = o.before if o.found is None else f"impossible:{o.found}"
    # `end` sees the last rows of a run that comes to its end. Step M53's outcome has them for every end.
    end = f"impossible:{o.links}" if bad_end and (driver == "m53" or o.before == "complete") else o.before
    return [o.before, end, made] + ([made] if driver == "m52" else [])


def solved(r: Request) -> bool:
    """Whether a point with small numbers is a solution."""
    side = {2: 40, 3: 14, 4: 7, 5: 5, 6: 4}[r.unknowns]
    return any(all(sum(c * x for c, x in zip(cs, z, strict=True)) + k <= 0 for cs, k in r.guards) for z in product(range(side), repeat=r.unknowns))


def replies(out: Path, limit: int) -> None:
    total = 0
    for name, rs in requests().items():
        driver = name.split(".")[0]
        lines = iter((out / f"{name}.out").read_text().splitlines())
        seen: list[list[Order]] = []
        for r in rs:
            mine: list[Order] = []
            for order in permutations(range(1, r.unknowns)):
                steps = list(DRIVERS[driver](r.guards, r.unknowns, order, limit))
                bad = [b for _, b in steps]
                # Once such a row is there, it stays.
                assert bad == sorted(bad)
                o = Order(steps[-1][0], len(steps) - 1, bad.index(True) if any(bad) else None)
                line = next(lines).split("\t")
                assert line == [r.name, ",".join(map(str, order)), *expected(driver, o, bad[-1])], (line, o)
                mine.append(o)
            if any(o.found is not None for o in mine):
                assert not solved(r), r
            seen.append(mine)
        assert next(lines, None) is None
        total += sum(map(len, seen))
        table(name, seen)
        if name == "m52.known":
            for r, mine in zip(rs, seen, strict=True):
                if any(o.found is not None for o in mine):
                    print(f"  {r.name}: found in {sum(o.found is not None for o in mine)} of {len(mine)} orders")
    print(f"{total} orders agree")


def table(name: str, seen: list[list[Order]]) -> None:
    all_ = [o for mine in seen for o in mine]
    found = [o for o in all_ if o.found is not None]
    print(f"{name}: {len(seen)} requests, {len(all_)} orders")
    print(f"  replies before: {dict(Counter(o.kind for o in all_))}")
    print(f"  now impossible: {dict(Counter(o.kind for o in found))}")
    print(f"  links until the row: {dict(sorted(Counter(o.found for o in found if o.found is not None).items()))}")
    ended = [o for o in found if o.before == "complete"]
    print(f"  links that the driver did after it: {dict(sorted(Counter(o.links - (o.found or 0) for o in found).items()))}, of these in complete orders {sum(o.links - (o.found or 0) for o in ended)}")
    some = [mine for mine in seen if any(o.found is not None for o in mine)]
    print(f"  requests with the reply in some order {len(some)}, in every order {sum(all(o.found is not None for o in mine) for mine in some)}, "
          f"where no order was complete {sum(all(o.before != 'complete' for o in mine) for mine in some)}")
    print(f"  requests where the written order says it: {sum(mine[0].found is not None for mine in seen)}, and was complete: "
          f"{sum(mine[0].found is not None and mine[0].before == 'complete' for mine in seen)}")


def times(out: Path) -> None:
    for name in requests():
        driver = name.split(".")[0]
        ways = WAYS[driver]
        spent: dict[str, dict[str, float]] = {w: {} for w in ways}
        for line in (out / f"{name}.times").read_text().splitlines():
            request, way, _, *ns = line.split("\t")
            spent[way][request] = median(map(int, ns)) / 1e6
        found: set[str] = set()
        size: Counter[str] = Counter()
        for line in (out / f"{name}.out").read_text().splitlines():
            request, _, *said = line.split("\t")
            size[request] += 1
            if said[2].startswith("impossible"):
                found.add(request)
        for title, keys in [("all", list(size)), ("with the reply", [k for k in size if k in found]), ("without it", [k for k in size if k not in found])]:
            if not keys:
                continue
            print(f"{name}, {title}: {len(keys)} requests; ms " + ", ".join(f"{w} {sum(spent[w][k] for k in keys):.1f}" for w in ways))
            for w in ways[1:]:
                more = [spent[w][k] - spent["driver"][k] for k in keys]
                print(f"    {w} against driver: slower in {sum(d > 0 for d in more)}, by more than 5% in "
                      f"{sum(d > 0.05 * spent['driver'][k] for d, k in zip(more, keys, strict=True))}, by at most {max(more):.3f} ms; faster by at most {-min(more):.3f} ms")


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(f"{r.name}\t{r.unknowns}\t{';'.join(','.join(map(str, cs)) + ':' + str(k) for cs, k in r.guards)}\n" for r in rs))
    elif sys.argv[1] == "replies":
        replies(out, int(sys.argv[3]))
    else:
        times(out)


if __name__ == "__main__":
    main()
