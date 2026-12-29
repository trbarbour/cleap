#!/usr/bin/env python3
"""Step M175: what `orders` and `reach` found.

    summary.py pack DIR FILE     # every line of every run in DIR, and what `reach` said, as FILE
    summary.py unpack FILE DIR   # the other way round
    summary.py SET.in...         # reads SET.1.out, SET.2.out and so on, the runs of `orders`, and SET.reach

For each set: a line of counts for each setting, every request that a setting loses, and every one that takes over 100 ms longer (medians of the runs). Then what step M175's condition says beside what the
search replied. It stops if two runs have other replies, or a reserved division didn't bring the contradiction."""
import lzma
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETTINGS = ("now", "all", "easy", "both", "again", "after")


class Run(NamedTuple):
    reply: str
    steps: int
    micros: int
    beats: int


def read(file: Path) -> dict[str, dict[str, Run]]:
    out: dict[str, dict[str, Run]] = {}
    for line in file.read_text(encoding="utf-8").splitlines():
        name, *cells = line.split("\t")
        assert len(cells) == 4 * len(SETTINGS) and name not in out, line
        out[name] = {s: Run(cells[4 * i], *map(int, cells[4 * i + 1:4 * i + 4])) for i, s in enumerate(SETTINGS)}
    return out


def medians(runs: list[dict[str, dict[str, Run]]]) -> list[tuple[str, dict[str, Run]]]:
    def one(name: str, s: str) -> Run:
        rs = [run[name][s] for run in runs]
        assert len({(r.reply, r.steps) for r in rs}) == 1, f"{name}: the runs differ"
        return rs[0]._replace(micros=round(median(r.micros for r in rs)), beats=round(median(r.beats for r in rs)))
    assert all(run.keys() == runs[0].keys() for run in runs)
    return [(name, {s: one(name, s) for s in SETTINGS}) for name in runs[0]]


def condition(file: Path, replies: dict[str, dict[str, Run]]) -> None:
    table: Counter[tuple[str, str, str]] = Counter()
    for line in file.read_text(encoding="utf-8").splitlines():
        name, count, *said = line.split("\t")
        if int(count) == 0:
            continue
        for s, x in zip(("now", "all", "easy", "both"), said, strict=True):
            reply = replies[name][s].reply
            assert x != "+" or reply == "n", f"{name}: {s} has a reserved division and no contradiction"
            table[s, x, reply] += 1
    print("\nsetting\tcondition\treply\trequests with a division that shows a contradiction")
    for (s, x, reply), k in sorted(table.items()):
        print(f"{s}\t{x}\t{reply}\t{k}")


def summary(file: Path) -> None:
    base = file.with_suffix("")
    files = sorted(base.parent.glob(f"{base.name}.[0-9].out"))
    rows = medians([read(f) for f in files])
    print(f"\n== {base.name}: {len(files)} runs")
    print(f"{len(rows)} requests")
    print("setting\tno\tyes\topen\tlost no\tlost yes\tgained no\tgained yes\tmedian ms\t99% ms\tlongest ms\tsum s\tbeats (millions)")
    for s in SETTINGS:
        kinds = Counter(r[s].reply for _, r in rows)
        lost = Counter(r["now"].reply for _, r in rows if r["now"].reply != "-" and r[s].reply == "-")
        gained = Counter(r[s].reply for _, r in rows if r["now"].reply == "-" and r[s].reply != "-")
        times = sorted(r[s].micros / 1000 for _, r in rows)
        print("\t".join(map(str, (s, kinds["n"], kinds["y"], kinds["-"], lost["n"], lost["y"], gained["n"], gained["y"], f"{median(times):.2f}", f"{times[len(times) * 99 // 100]:.1f}",
                                  f"{times[-1]:.0f}", f"{sum(times) / 1000:.1f}", f"{sum(r[s].beats for _, r in rows) / 1000:.0f}"))))
    print("\nlost\tthe command's reply\tlost by")
    for name, r in rows:
        by = [s for s in SETTINGS if r["now"].reply != "-" and r[s].reply == "-"]
        if by:
            print(f"{name}\t{r['now'].reply}\t{','.join(by)}")
    for s in ("easy", "both", "after"):
        slower = [(r[s].micros - r["now"].micros, name, r[s].reply) for name, r in rows if r[s].micros - r["now"].micros > 100_000]
        print(f"\nover 100 ms longer with {s}: {len(slower)}, of them {sum(x[2] == '-' for x in slower)} without an answer")
        print("; ".join(f"{name} {extra / 1000:.0f} ms ({reply})" for extra, name, reply in sorted(slower, reverse=True)))
    condition(base.with_suffix(".reach"), dict(rows))


def pack(folder: Path, file: Path) -> None:
    with lzma.open(file, "wt", encoding="utf-8", preset=9 | lzma.PRESET_EXTREME) as out:
        for run in sorted([*folder.glob("*.[0-9].out"), *folder.glob("*.reach")]):
            out.writelines(f"{run.name}\t{line}\n" for line in run.read_text(encoding="utf-8").splitlines())


def unpack(file: Path, folder: Path) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    runs: dict[str, list[str]] = {}
    with lzma.open(file, "rt", encoding="utf-8") as lines:
        for line in lines:
            name, rest = line.split("\t", 1)
            runs.setdefault(name, []).append(rest)
    for name, rows in runs.items():
        (folder / name).write_text("".join(rows), encoding="utf-8")


def main() -> None:
    match sys.argv[1:]:
        case []:
            sys.exit(__doc__)
        case ["pack", folder, file]:
            return pack(Path(folder), Path(file))
        case ["unpack", file, folder]:
            return unpack(Path(file), Path(folder))
    for file in sys.argv[1:]:
        summary(Path(file))


if __name__ == "__main__":
    main()
