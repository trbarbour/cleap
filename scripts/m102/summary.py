#!/usr/bin/env python3
"""Step M102: the tables of doc/reports/REPORT-M102.md, from the raw data.

    summary.py DIR          prints what stands in summary.txt
    summary.py DIR slow     prints the client requests that lost more than 100 ms in the three rounds

Times are in milliseconds, before and after the change."""
import sys
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

SIDES = ("before", "after")
STEPS = ("elaborating", "reading", "evidence", "statement", "kernel", "again")


@dataclass(frozen=True)
class Command:
    time: float
    objects: int
    text: str
    kind: str


@dataclass(frozen=True)
class Parts:
    time: float
    steps: tuple[float, ...]
    text: str


Key = tuple[str, str]


def read_client(*paths: Path) -> tuple[dict[Key, list[Command]], dict[Key, list[Parts]]]:
    commands: dict[Key, list[Command]] = defaultdict(list)
    parts: dict[Key, list[Parts]] = defaultdict(list)
    for x in (x for p in paths if p.exists() for x in p.read_text().splitlines()):
        side, _, key, arm, whole, second, text, *kind = x.split("\t")
        if arm == "command":
            commands[key, side].append(Command(int(whole) / 1000, int(second), text, kind[0]))
        else:
            parts[key, side].append(Parts(int(whole) / 1000, tuple(int(s) / 1000 for s in second.split()), text))
    return commands, parts


def read_generated(path: Path) -> dict[Key, list[Parts]]:
    out: dict[Key, list[Parts]] = defaultdict(list)
    for x in path.read_text().splitlines():
        side, _, key, _, how, whole, steps, text, _ = x.split("\t")
        assert how == "shown", x
        out[key, side].append(Parts(int(whole) / 1000, tuple(int(s) / 1000 for s in steps.split()), text))
    return out


def names(runs: dict[Key, list[Command]] | dict[Key, list[Parts]]) -> list[str]:
    return sorted({k for k, _ in runs})


def table[T](runs: dict[Key, list[T]], keys: list[str], rows: list[tuple[str, Callable[[T], float]]]) -> dict[str, float]:
    """The totals and medians of each row, and the change of the first row for each request."""
    first: dict[str, float] = {}
    for name, f in rows:
        value = {s: [median(map(f, runs[k, s])) for k in keys] for s in SIDES}
        b, a = (sum(value[s]) for s in SIDES)
        print(f"  {name:12} {b:12,.0f} {a:12,.0f}  {100 * (a - b) / b if b else 0:+6.1f}%   median {median(value['before']):8,.0f} {median(value['after']):8,.0f}")
        first = first or {k: y - x for k, x, y in zip(keys, value["before"], value["after"])}
    return first


def extremes(delta: dict[str, float]) -> None:
    print(f"  over 100 ms slower: {sum(d > 100 for d in delta.values())}; over 100 ms faster: {sum(d < -100 for d in delta.values())}")
    order = sorted(delta, key=delta.__getitem__)
    for k in order[:4] + order[-4:]:
        print(f"    {delta[k]:+9,.0f}  {k}")


def steps() -> list[tuple[str, Callable[[Parts], float]]]:
    def at(i: int) -> Callable[[Parts], float]:
        return lambda p: p.steps[i]
    return [("whole", lambda p: p.time)] + [(s, at(i)) for i, s in enumerate(STEPS)]


def main(here: Path) -> None:
    whole: list[tuple[str, Callable[[Command], float]]] = [("time", lambda c: c.time), ("objects/1000", lambda c: c.objects)]
    commands, parts = read_client(here / "client.tsv", here / "again.tsv")
    keys = names(commands)
    same = sum(len({c.text for s in SIDES for c in commands[k, s]} | {p.text for s in SIDES for p in parts[k, s]}) == 1 for k in keys)
    print(f"Client: {len(keys)} requests, {same} with one message. Before, after, change; each request's median")
    delta = table(commands, keys, whole)
    extremes(delta)
    print("The same by its steps")
    table(parts, keys, steps())
    print("By kind of reply")
    for kind in sorted({c[0].kind for c in commands.values()}):
        some = [k for k in keys if commands[k, "before"][0].kind == kind]
        print(f" {kind}: {len(some)}")
        table(commands, some, whole)
    made = read_generated(here / "generated.tsv")
    keys = names(made)
    print(f"\nGenerated: {len(keys)} requests, {sum(len({p.text for s in SIDES for p in made[k, s]}) == 1 for k in keys)} with one message")
    extremes(table(made, keys, steps()))


if __name__ == "__main__":
    here = Path(sys.argv[1])
    if sys.argv[2:] == ["slow"]:
        commands, _ = read_client(here / "client.tsv")
        for k in names(commands):
            b, a = (median(c.time for c in commands[k, s]) for s in SIDES)
            if a - b > 100:
                print(k)
    else:
        main(here)
