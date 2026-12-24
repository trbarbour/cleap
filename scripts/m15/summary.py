#!/usr/bin/env python3
"""Step M15: the counts of doc/reports/REPORT-M15.md from the output of `run.sh`.

    summary.py DIR [--write]

Reads DIR/SET.*.part and compares the requests that every table leaves open with `residual.tsv` beside this file, one line for each:
system, value, outcome, and the multipliers or the numbers. `--write` writes that file instead. The replay of the certificates is
`check.py`, in arithmetic of its own, and `Replay.lean`, in Lean's kernel."""
import ast
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import NamedTuple

FROZEN = Path(__file__).resolve().parent / "residual.tsv"


class Request(NamedTuple):
    system: str
    value: int
    old: str        # the reply without `freeN`
    pairs: str      # with `freeN`, by pairs
    elimination: str
    by_pairs: str   # the sum with the value's equation: multipliers or `-`
    by_elim: str
    times: tuple[int, int, int, int]  # propose and check, pairs and elimination
    search_pairs: str  # the search with sums of step M13, asked only of the residual ones
    search_elim: str

    @property
    def residual(self) -> bool:
        return self.pairs.startswith("open") and self.elimination.startswith("open")

    @property
    def certificate(self) -> str:
        return self.by_pairs if self.by_pairs != "-" else self.by_elim

    @property
    def outcome(self) -> tuple[str, str]:
        if self.certificate != "-":
            return "sum", self.certificate
        if self.search_elim == "no, one cycle":
            return "cycle", "-"
        if self.search_elim.startswith("no, "):
            return "cases", self.search_elim.removeprefix("no, ")
        if self.search_elim.startswith("yes "):
            return "result", self.search_elim.removeprefix("yes ")
        assert self.search_elim == "open", self
        return "open", "-"


def read(where: Path) -> tuple[list[Request], Counter[str]]:
    requests: list[Request] = []
    kinds: Counter[str] = Counter()
    for part in where.glob("*.part"):
        for line in part.open():
            f = line.rstrip("\n").split("\t")
            if f[0] == "#":
                kinds[f[2]] += int(f[3])
                continue
            assert f[3] == "true", f"{f[0]} at {f[1]}: the rows built from the request aren't those of the text"
            assert "WRONG" not in f[15:17], line
            requests.append(Request(f[0], int(f[1]), f[4], f[5], f[6], f[7], f[11],
                                    (int(f[9]), int(f[10]), int(f[13]), int(f[14])), f[15], f[16]))
    requests.sort(key=lambda r: (r.system[0], int(r.system[2:]), r.value))
    return requests, kinds


def show(title: str, counts: Counter) -> None:
    print(title)
    for key, k in sorted(counts.items(), key=str):
        print(f"  {k:6}  {key if isinstance(key, str) else ' | '.join(map(str, key))}")


def main() -> None:
    requests, kinds = read(Path(sys.argv[1]))
    show(f"{sum(kinds.values())} requests, by the reply without freeN", kinds)
    show("the open ones: that reply | with freeN by pairs | by elimination",
         Counter((r.old, r.pairs, r.elimination) for r in requests))
    show("with the value's equation, over all open ones: closed by freeN | a sum by pairs | by elimination",
         Counter((not r.residual, r.by_pairs != "-", r.by_elim != "-") for r in requests))
    left = [r for r in requests if r.residual]
    show(f"{len(left)} open in every table, in {len({r.system for r in left})} systems", Counter(r.outcome[0] for r in left))
    show("  by set | value | outcome", Counter((r.system[0], r.value, r.outcome[0]) for r in left))
    show("  by reply without freeN | outcome", Counter((r.old, r.outcome[0]) for r in left))
    def kind(t: str) -> str:
        return "a result" if t.startswith("yes") else "cases" if t.endswith("nodes") else t.split("[")[0].strip()

    show("  the search of step M13 by pairs | by elimination", Counter((kind(r.search_pairs), kind(r.search_elim)) for r in left))
    sums = [ast.literal_eval(r.certificate) for r in left if r.outcome[0] == "sum"]
    assert all(ls[-2] or ls[-1] for ls in sums), "a certificate that doesn't read the equation"
    top = sorted(max(ls) for ls in sums)
    print(f"certificates: {min(map(len, sums))} to {max(map(len, sums))} multipliers; the largest at most 8 in "
          f"{sum(m <= 8 for m in top)}, median {statistics.median(top)}, at most {top[-1]}; "
          f"the value as an upper bound in {sum(ls[-2] > 0 for ls in sums)}, as a lower one in {sum(ls[-1] > 0 for ls in sums)}, "
          f"as both in {sum(ls[-2] > 0 and ls[-1] > 0 for ls in sums)}")
    for i, what in enumerate(["pairs, propose", "pairs, check", "elimination, propose", "elimination, check"]):
        us = sorted(r.times[i] for r in left)
        print(f"  {what}: median {statistics.median(us)} us, 99th percentile {us[len(us) * 99 // 100]}, longest {us[-1]}")
    text = "".join(f"{r.system}\t{r.value}\t{r.outcome[0]}\t{r.outcome[1]}\n" for r in left)
    if "--write" in sys.argv:
        FROZEN.write_text(text)
    else:
        assert text == FROZEN.read_text(), "the requests or their outcomes differ from residual.tsv"
        print("the same as residual.tsv")


if __name__ == "__main__":
    main()
