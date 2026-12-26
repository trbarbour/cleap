#!/usr/bin/env python3
"""Step M67: the tables of doc/reports/REPORT-M67.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Times are milliseconds in the kernel: the median of three runs for a client request, the mean of two for a generated one."""
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

Key = tuple[str, str]
LIMIT_LOSS = 100.0


def rows(path: Path, kind: str) -> list[list[str]]:
    return [x.split("\t")[1:] for x in path.read_text().splitlines() if x.startswith(kind + "\t")]


def spread(xs: list[float]) -> str:
    ys = sorted(xs)
    return f"{median(ys):8,.1f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:9,.1f} {ys[-1]:9,.1f}   total {sum(ys) / 1000:7.2f} s"


def main(here: Path) -> None:
    times: dict[tuple[Key, str, str], list[float]] = defaultdict(list)
    sizes: dict[tuple[Key, str, str], int] = {}
    for source, key, _, claim, way, micros, nodes in rows(here / "raw.txt", "COST"):
        k = (Path(source).stem, key)
        times[k, claim, way].append(int(micros) / 1000)
        sizes[k, claim, way] = int(nodes)
    cost = {k: median(v) for k, v in times.items()}
    for (k, _, _), v in times.items():
        assert len(v) == (3 if k[0] == "client" else 2), k
    have = {(Path(s).stem, key): kinds.split() for s, key, _, kinds in rows(here / "raw.txt", "HAVE")}
    print("How each rule's failure is shown, by the number of rules")
    for source in ("client", "wide", "equalities", "permuted"):
        lists = [v for (s, _), v in have.items() if s == source]
        print(f"  {source:11} {len(lists):3} requests: {dict(Counter(x for v in lists for x in v))}; nothing run again on {sum(not {'run', 'search'} & set(v) for v in lists)}")
    for group, sources in (("client", {"client"}), ("generated", {"wide", "equalities", "permuted"})):
        for claim, ways in (("whole", ("evidence",)), ("freeN", ("evidence",)), ("guardsClash", ("evidence", "first", "search"))):
            for way in ways:
                keys = [k for (k, c, w) in cost if c == claim and w == way and k[0] in sources]
                pairs = [(cost[k, claim, "replay"], cost[k, claim, way], k) for k in keys]
                total = sum(b for _, b, _ in pairs) / sum(a for a, _, _ in pairs)
                print(f"\n{group}, {claim}: {way} against a replay, {len(keys)} requests; median, 95%, most; ratio of the totals {total:.2f}")
                print(f"  {'replay':10} {spread([a for a, _, _ in pairs])}")
                print(f"  {way:10} {spread([b for _, b, _ in pairs])}")
                size = sorted(sizes[k, claim, way] for k in keys)
                print(f"  size of the evidence: median {median(size):.0f}, most {size[-1]}")
                lost = sorted(((b - a, k) for a, b, k in pairs), reverse=True)
                print(f"  slower on {sum(x > 0 for x, _ in lost)}, by over 100 ms on {sum(x > LIMIT_LOSS for x, _ in lost)}; at worst {lost[0][0]:.1f} ms, {lost[0][1][1]}")
                for a, b, k in sorted(pairs, reverse=True)[:3]:
                    print(f"    {a:9,.0f} to {b:7,.0f} ms  {k[1]}  [{' '.join(have[k])}]")
    print("\nControls, all refused by the kernel")
    refused = rows(here / "controls.txt", "SPOIL")
    assert all(x[3] == "refused" for x in refused)
    for what, n in Counter(x[2] for x in refused).items():
        print(f"  {what:14} {n}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
