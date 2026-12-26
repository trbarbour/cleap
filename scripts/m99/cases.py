#!/usr/bin/env python3
"""Step M99: the streams for `m99`, as PROTOCOL.md describes them: step M70's requests, and changes from a fixed seed.

    cases.py DIR

A line: the name, the unknowns, the rows at the start, and the steps. A step is its class and its edits, in the words of `Edit`."""
import subprocess
import sys
from pathlib import Path
from random import Random
from typing import Callable

Row = tuple[list[int], int]
SETS = ("known", "fresh", "wide", "m45", "thousands")
STRONG = ("new", "double", "order", "tighter")
MIXED = (*STRONG, "delete", "looser", "input")


def show(row: Row) -> str:
    return ",".join(map(str, row[0])) + f":{row[1]}"


def read(text: str) -> tuple[str, int, list[Row]]:
    name, value, n, rows = text.rstrip("\n").split("\t")
    guards = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in rows.split(";"))]
    if value != "any":
        one = [int(j == 0) for j in range(int(n))]
        guards += [(one, -int(value)), ([-c for c in one], int(value))]
    return f"{name}/{value}", int(n), guards


def stream(rows: list[Row], classes: tuple[str, ...], other: Callable[[], Row], random: Random) -> list[str]:
    now = list(rows)
    out: list[str] = []

    def change(k: int, by: int) -> str:
        now[k] = (now[k][0], now[k][1] + by)
        return f"c {k} {show(now[k])}"

    for kind in random.sample(classes, len(classes)):
        k = random.randrange(len(now))
        edits: list[str] = []
        if kind in ("new", "double"):
            row = other() if kind == "new" else now[k]
            at = random.randrange(len(now) + 1)
            now.insert(at, row)
            edits.append(f"i {at} {show(row)}")
        elif kind == "order":
            for i in range(len(now) - 1, 0, -1):
                j = random.randrange(i + 1)
                now[i], now[j] = now[j], now[i]
                edits.append(f"s {i} {j}")
        elif kind == "tighter":
            edits.append(change(k, 1 + random.randrange(2)))
        elif kind == "looser":
            edits.append(change(k, -1 - random.randrange(2)))
        elif kind == "delete":
            del now[k]
            edits.append(f"d {k}")
        else:
            by = random.choice((-2, -1, 1, 2))
            edits.append(change(k, by))
            if len(now) > 1:
                edits.append(change((k + 1 + random.randrange(len(now) - 1)) % len(now), -by))
        out.append(f"{kind} " + "+".join(edits))
    return out


def main() -> None:
    out = Path(sys.argv[1])
    subprocess.run([sys.executable, "-B", str(Path(__file__).resolve().parent.parent / "m70" / "cases.py"), str(out)], check=True)
    random = Random(99)
    for name in SETS:
        requests = [read(text) for text in (out / f"{name}.in").open()]
        by_width: dict[int, list[Row]] = {}
        for _, n, rows in requests:
            by_width.setdefault(n, []).extend(rows)
        for kind, classes in (("strong", STRONG), ("mixed", MIXED)):
            with (out / f"{name}.{kind}").open("w") as file:
                for r, n, rows in requests:
                    steps = stream(rows, classes, lambda: random.choice(by_width[n]), random)
                    file.write(f"{r}\t{n}\t{';'.join(map(show, rows))}\t{'|'.join(steps)}\n")


if __name__ == "__main__":
    main()
