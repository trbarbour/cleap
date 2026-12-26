#!/usr/bin/env python3
"""Step M50: one process for each point and way. PROTOCOL.md has the terms, the sizes and the limits.

    measure.py DIR sizes     DIR/sizes.tsv: kind, shape, size, way, what came of it, seconds and kilobytes of the process, and what Point.lean prints
    measure.py DIR wider     where today's check ends, with 13 GB; DIR/wider.tsv
    measure.py DIR points    DIR/points.tsv of step M40, by both ways; DIR/replay.tsv

`run.sh` sets LEAN_PATH."""
import re
import resource
import subprocess
import sys
import threading
import time
from collections.abc import Iterator
from dataclasses import dataclass
from os import waitstatus_to_exitcode, wait4
from pathlib import Path

OPTIONS = ["-j1", "-Dbackward.match.sparseCases=false", "-DmaxHeartbeats=0"]
SIZES = [0, 1, 10, 100, 1000, *(2**i + d for i in (12, 13, 14) for d in (-1, 0, 1)), 29999, 30000, 30001, *(2**i + d for i in (15, 16) for d in (-1, 0, 1)), 2**17]
WIDER = [29999, 30000, 30001, 32767, 32768, 32769, 36000, 40000, 42000, 45000, 52000]
BEYOND = [10**6, 2**32, 2**64, 10**30, 2**1000]
SECONDS, BYTES = 60.0, 8 * 10**9


@dataclass(frozen=True)
class Point:
    """Coefficients and numbers have the innermost unknown first. `refused` is the guard that must fail."""
    guards: tuple[tuple[tuple[int, ...], int], ...]
    numbers: tuple[int, ...]
    refused: int | None = None

    def holds(self) -> bool:
        fails = [i for i, (cs, k) in enumerate(self.guards, 1) if sum(c * y for c, y in zip(cs, self.numbers, strict=True)) + k > 0]
        return (fails[0] if fails else None) == self.refused


def unit(n: int, i: int, c: int = 1) -> tuple[int, ...]:
    return tuple(c if j == i else 0 for j in range(n))


def chain(m: int, last: int | None = None) -> tuple[tuple[tuple[int, ...], int], ...]:
    return (((-1, 0, 0), m), ((1, -1, 0), 0), ((0, 2, -1), 0), ((0, 0, 1), -(2 * m if last is None else last)))


def ten(m: int) -> Point:
    step = m // 20
    differ = [(tuple(-1 if j == i else 1 if j == i + 1 else 0 for j in range(10)), step) for i in range(9)]
    return Point((*differ, (unit(10, 0), -m), (unit(10, 9, -1), m - 9 * step)), tuple(m - i * step for i in range(10)))


def shape(name: str, m: int) -> Point:
    match name:
        case "chain":
            return Point(chain(m), (m, m, 2 * m))
        case "one":
            return Point((((-1,), m), ((1,), -m)), (m,))
        case "uses":
            return Point((((-1,), m), *((((1,), -m),) * 20)), (m,))
        case "ten":
            return ten(m)
        case "coefficient":
            return Point((((m,), -3 * m), ((-m,), 3 * m)), (3,))
    raise ValueError(name)


def refusals(m: int) -> dict[str, Point]:
    return {"one less": Point(chain(m), (m - 1, m - 1, 2 * m - 2), 1), "order": Point(chain(m), (2 * m, m, m), 2),
            "last guard": Point(chain(m, 2 * m - 1), (m, m, 2 * m), 4)}


def cases() -> Iterator[tuple[str, str, int, str, Point]]:
    for m in SIZES:
        for way in ("today", "term", "rows", "numbers", "count"):
            yield "found", "chain", m, way, shape("chain", m)
    for name in ("one", "uses", "ten", "coefficient"):
        for m in (0, 100, 1000, 8192, 30000):
            for way in ("today", "rows", "numbers"):
                yield "found", name, m, way, shape(name, m)
    for m in BEYOND:
        for way in (("today",) if m == 10**6 else ()) + ("rows", "numbers"):
            yield "found", "chain", m, way, shape("chain", m)
    for m in (100, 1000, 30000, 10**30):
        for name, p in refusals(m).items():
            for way in (("today", "term") if m <= 30000 else ()) + ("rows", "numbers"):
                yield name, "chain", m, way, p


def lean(file: Path, seconds: float, space: int = BYTES) -> tuple[int | None, float, int, str]:
    """Exit code (none: stopped at the limit), seconds, kilobytes, output."""
    start = time.monotonic()
    process = subprocess.Popen(["lean", *OPTIONS, str(file)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                               preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (space, space)))
    late = threading.Event()

    def stop() -> None:
        late.set()
        process.kill()

    timer = threading.Timer(seconds, stop)
    timer.start()
    assert process.stdout
    out = process.stdout.read()
    _, status, usage = wait4(process.pid, 0)
    timer.cancel()
    process.returncode = waitstatus_to_exitcode(status)
    return None if late.is_set() else process.returncode, time.monotonic() - start, usage.ru_maxrss, out


def measure(out: Path, target: Path, todo: Iterator[tuple[str, str, int, str, Point]], space: int) -> None:
    file = out / "One.lean"
    file.write_text("import Point\n")
    _, seconds, kilobytes, _ = lean(file, SECONDS, space)
    with target.open("w") as f:
        print("empty", "-", 0, "-", "ended", f"{seconds:.3f}", kilobytes, sep="\t", file=f, flush=True)
        for kind, name, m, way, p in todo:
            assert p.holds(), (kind, name, m)
            guards = ";".join(f"{','.join(map(str, cs))}:{k}" for cs, k in p.guards)
            numbers = ",".join(map(str, p.numbers))
            file.write_text(f'import Point\nm50 "{way}" "{len(p.numbers)}" "{guards}" "{numbers}" "{p.refused or ""}" {3 if m <= 5000 or m > 10**6 else 1}\n')
            code, seconds, kilobytes, text = lean(file, SECONDS, space)
            found = re.search(r"^M50\t(.*)$", text, re.M)
            first = (text.strip().splitlines() or [""])[0].replace("\t", " ")[:160]
            how = "over" if code is None else "checked" if code == 0 and found else f"exit {code}: {first}"
            print(kind, name, m, way, how, f"{seconds:.3f}", kilobytes, found[1] if found else "", sep="\t", file=f, flush=True)


def sizes(out: Path) -> None:
    measure(out, out / "sizes.tsv", cases(), BYTES)


def wider(out: Path) -> None:
    """Where today's check ends: the smallest shape around 30,000 and beyond, with more space."""
    todo = (("found", "one", m, "today", shape("one", m)) for m in WIDER)
    measure(out, out / "wider.tsv", todo, 13 * 10**9)


def points(out: Path) -> None:
    file = out / "Replay.lean"
    file.write_text(f'import Point\nm50_points "{out / "points.tsv"}"\n')
    code, _, _, text = lean(file, 3600)
    assert code == 0, text[-2000:]
    (out / "replay.tsv").write_text("".join(x + "\n" for x in text.splitlines()))


if __name__ == "__main__":
    {"sizes": sizes, "wider": wider, "points": points}[sys.argv[2]](Path(sys.argv[1]).resolve())
