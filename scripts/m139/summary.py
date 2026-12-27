"""Step M139: reads the lines of Runs.lean and prints the comparison of PROTOCOL.md. Exits with 1 if a claim fails.

    python3 -B scripts/m139/summary.py RUNS
"""

import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Final

WAYS: Final = ["command", "raw", "whole", "linked"]
ROUTES: Final = WAYS[1:]


def main() -> int:
    groups: dict[str, dict[str, str]] = {}
    times: dict[str, dict[str, float]] = {}
    faults: list[str] = []
    for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
        _, tag, way, group, *us, state = line.split("\t")
        groups.setdefault(tag, {})[way] = group
        times.setdefault(tag, {})[way] = statistics.median(int(t) for t in us) / 1000
        if state != "ok":
            faults.append(f"{tag}, {way}: {state}")
    # The check stopped where `whole` or `linked` prove a reason or say "undecided".
    stopped = {tag for tag, g in groups.items() if {g["whole"], g["linked"]} & {"proved", "undecided"}}
    for tag, g in groups.items():
        if g["raw"] != g["command"]:
            faults.append(f"{tag}: raw says {g['raw']}, the command {g['command']}")
        for way in ["whole", "linked"]:
            if tag in stopped and g[way] not in ("proved", "undecided") or tag not in stopped and g[way] != g["raw"]:
                faults.append(f"{tag}: {way} says {g[way]}")
    print(f"{len(groups)} requests, the check stopped in {len(stopped)}")
    for way in WAYS:
        print(f"  {way}: " + ", ".join(f"{n} {k}" for k, n in sorted(Counter(g[way] for g in groups.values()).items())))
    kinds = {
        "not stopped": [t for t in groups if t not in stopped],
        "stopped, a reason is read": [t for t in stopped if groups[t]["raw"] == "read"],
        "stopped, no reason": [t for t in stopped if groups[t]["raw"] == "undecided"],
    }
    print("ratio to the command at the median, with the range")
    for kind, tags in kinds.items():
        for way in ROUTES:
            rs = [times[t][way] / times[t]["command"] for t in tags]
            if rs:
                print(f"  {kind} ({len(rs)}), {way}: {statistics.median(rs):.3f} ({min(rs):.3f} to {max(rs):.3f})")
    print("request, answers of raw / whole / linked, ms of the command and the routes")
    for tag in sorted(groups, key=lambda t: (t not in stopped, list(groups).index(t))):
        late = [w for w in ROUTES if times[tag][w] - times[tag]["command"] > 100]
        mark = f"\t100 ms slower: {', '.join(late)}" if late else ""
        print(f"  {tag}\t{'/'.join(groups[tag][w] for w in ROUTES)}\t" + "\t".join(f"{times[tag][w]:.0f}" for w in WAYS) + mark)
    print("\n".join(faults) if faults else "every claim holds")
    return 1 if faults else 0


if __name__ == "__main__":
    raise SystemExit(main())
