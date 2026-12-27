"""Step M132: compares the runs that Runs.lean prints. PROTOCOL.md says what is compared.

    python3 -B scripts/m132/summary.py RUNS

It exits with 1 if a request is missing or if a run has a fault."""

import statistics
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

SETTINGS = ("usual", "read20", "both40")


@dataclass(frozen=True)
class Run:
    group: str
    median: int
    fault: str


def read(path: Path) -> dict[tuple[str, str, str], Run]:
    """The runs by request, way and setting."""
    runs: dict[tuple[str, str, str], Run] = {}
    for line in path.read_text().splitlines():
        if not line.startswith("run\t"):
            continue
        _, tag, way, setting, group, *times, fault = line.split("\t")
        if len(times) != 3:
            raise ValueError(line)
        runs[tag, way, setting] = Run(group, sorted(map(int, times))[1], fault)
    return runs


def compare(name: str, pairs: list[tuple[int, int]]) -> None:
    """The second of each pair against the first, in microseconds."""
    if not pairs:
        return
    ratios = [b / a for a, b in pairs]
    gaps = [(b - a) / 1000 for a, b in pairs]
    print(f"cost\t{name}\t{len(pairs)}\tratio {statistics.median(ratios):.2f} ({min(ratios):.2f} to {max(ratios):.2f})"
          f"\tms {statistics.median(gaps):+.1f} ({min(gaps):+.1f} to {max(gaps):+.1f})\tsum {sum(b for _, b in pairs) / sum(a for a, _ in pairs):.2f}")


def main(path: Path) -> int:
    runs = read(path)
    tags = list(dict.fromkeys(tag for tag, _, _ in runs))
    wanted = {(tag, way, setting) for tag in tags for setting in SETTINGS for way in ("every", "recovered")} | {(tag, "command", "usual") for tag in tags}
    if len(tags) != 46 or set(runs) != wanted:
        print(f"{len(tags)} requests, {len(runs)} rows: not the whole run")
        return 1
    print("answers\tcommand\t" + str(dict(Counter(runs[t, "command", "usual"].group for t in tags))))
    for setting in SETTINGS:
        for way in ("every", "recovered"):
            print(f"answers\t{way}, {setting}\t" + str(dict(Counter(runs[t, way, setting].group for t in tags))))
    for setting in SETTINGS:
        for group in ("accepted", "read", "proved", "unexplained", "undecided"):
            chosen = [t for t in tags if runs[t, "recovered", setting].group == group]
            for way in ("every", "recovered"):
                compare(f"{setting}, {group}: {way} / command", [(runs[t, "command", "usual"].median, runs[t, way, setting].median) for t in chosen])
            compare(f"{setting}, {group}: recovered / every", [(runs[t, "every", setting].median, runs[t, "recovered", setting].median) for t in chosen])
    slowest = max(runs, key=lambda k: runs[k].median)
    print(f"slowest\t{' '.join(slowest)}\t{runs[slowest].median / 1000:.0f} ms")
    faults = [(*k, r.fault) for k, r in runs.items() if r.fault != "ok"]
    for fault in faults:
        print("fault\t" + "\t".join(fault))
    print(f"faults\t{len(faults)}")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
