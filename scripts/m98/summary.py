#!/usr/bin/env python3
"""Step M98: counts the replies of `m98` and compares what the kernel pays.

    summary.py DIR"""
import sys
from collections import Counter
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ("known", "fresh", "wide", "m45", "thousands", "boxes")
TIMES = ("building", "direct", "carried", "carrying", "searching")


class Reply(NamedTuple):
    name: str
    directly: str
    after: str
    links: int
    last: int
    lines: int
    linesDirect: int | None


def read(path: Path) -> list[tuple[Reply, dict[str, str]]]:
    head, *lines = path.read_text().splitlines()
    names = head.split("\t")
    out: list[tuple[Reply, dict[str, str]]] = []
    for text in lines:
        c = dict(zip(names, text.split("\t")))
        case = "lines" in c
        reply = Reply(c["name"], c["directly"], c["after"], int(c["links"]), int(c["last"]) if case else 0, int(c["lines"]) if case else 0,
                      int(c["linesDirect"]) if case and c["linesDirect"] != "-" else None)
        out.append((reply, {k: c[k] for k in TIMES} if case else {}))
    return out


def compare(what: str, old: list[float], new: list[float]) -> None:
    if not old:
        return
    print(f"  {what}, {len(old)} cases: {sum(old):.0f} and {sum(new):.0f} ms, ratio {sum(new) / sum(old):.2f}; the second takes longer in {sum(b > a for a, b in zip(old, new, strict=True))}; "
          f"median ratio {median(b / a for a, b in zip(old, new, strict=True)):.2f}, most {max(b / a for a, b in zip(old, new, strict=True)):.2f}")


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        runs = [read(where / f"{name}.{k}") for k in (1, 2, 3)]
        replies = [r for r, _ in runs[0]]
        assert all([r for r, _ in run] == replies for run in runs), name
        print(f"\n== {name}: {len(replies)} requests")
        for (a, b), k in sorted(Counter((r.directly, r.after) for r in replies).items()):
            print(f"  directly {a}, after the chain {b}: {k}")
        print("  only after the chain:", ", ".join(r.name for r in replies if r.after == "excluded" and r.directly != "excluded") or "none")
        rows = [(r, [run[i][1] for run in runs]) for i, r in enumerate(replies) if runs[0][i][1]]
        if not rows:
            continue

        def ms(ts: list[dict[str, str]], k: str) -> float | None:
            cells = [t[k] for t in ts]
            return median(int(c) for c in cells) / 1e6 if all(c.isdigit() for c in cells) else None

        def pairs(a: str, b: str) -> tuple[list[float], list[float]]:
            both = [(x, y) for _, ts in rows if (x := ms(ts, a)) is not None and (y := ms(ts, b)) is not None]
            return [x for x, _ in both], [y for _, y in both]

        with_direct = [r for r, _ in rows if r.linesDirect is not None]
        print(f"  {len(rows)} cases, {len(with_direct)} with a direct derivation: {sum(r.linesDirect or 0 for r in with_direct)} lines directly and {sum(r.lines for r in with_direct)} carried; "
              f"{sum(r.last for r, _ in rows)} lines before and {sum(r.lines for r, _ in rows)} after the translation")
        for a, b in (("building", "direct"), ("building", "carried"), ("direct", "carried"), ("carried", "carrying"), ("carried", "searching")):
            compare(f"{a} and {b}", *pairs(a, b))
        print("  not finished by the kernel:", sum(ts[0]["searching"] == "refused" for _, ts in rows))


if __name__ == "__main__":
    main()
