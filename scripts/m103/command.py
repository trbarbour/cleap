#!/usr/bin/env python3
"""Step M103: `#logic_neg_show` with and without the proof in place of the test, on the 216 client requests. PROTOCOL.md says what counts.

    command.py DIR            four rounds; DIR/command.tsv
    command.py DIR KEY…       eight more of these requests; DIR/command-repeats.tsv
    command.py DIR work       one more round of all; DIR/work.tsv. Its last two columns count
    command.py DIR summary    what came of it, and which requests to repeat

It needs `lake build` here and in scripts/m33 (`M33` and `m33`), and LEAN_PATH from `lake env`. Nothing else may run meanwhile. A line has the round, the key, microseconds with the test and with the proof, and (since `work`) heartbeats with both."""
import sys
from collections import defaultdict
from importlib import util
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)


def compare(out: Path, name: str, rounds: int, only: list[str]) -> None:
    with (out / name).open("w") as f:
        for i in range(rounds):
            r = m65.lean(out, "import Command\nimport Client\n" + "\n".join(m65.sections(f"m103_command {i}", only or None)) + "\n", 3600)
            assert r.code == 0, r.out[-3000:]
            rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
            assert len(rows) == (len(only) if only else 216)
            print(*rows, sep="\n", file=f, flush=True)


def summary(out: Path) -> None:
    test: dict[str, list[float]] = defaultdict(list)
    proof: dict[str, list[float]] = defaultdict(list)
    for name in ("command.tsv", "command-repeats.tsv"):
        if (out / name).exists():
            for x in (out / name).read_text().splitlines():
                _, key, a, b, *_ = x.split("\t")
                test[key].append(int(a) / 1000)
                proof[key].append(int(b) / 1000)
    a, b = ({k: median(v) for k, v in t.items()} for t in (test, proof))
    print(f"{len(a)} requests, the same message each time")
    for name, t in (("with the test", a), ("with the proof", b)):
        print(f"{name}: all {sum(t.values()) / 1000:.1f} s, median {median(t.values()):.0f} ms")
    lost = sorted(((b[k] - a[k], k) for k in a), reverse=True)
    print(f"faster: {sum(d < 0 for d, _ in lost)}; difference at the median: {median(d for d, _ in lost):+.1f} ms")
    for d, k in lost[:8] + lost[-5:]:
        print(f"{d:+9.1f} ms  {a[k]:9.1f} -> {b[k]:9.1f}  {k}")
    if (out / "work.tsv").exists():
        beats = [(int(x[4]), int(x[5]), x[1]) for x in (y.split("\t") for y in (out / "work.tsv").read_text().splitlines())]
        ratio = sorted((j / i - 1, i, k) for i, j, k in beats)
        print(f"heartbeats: {sum(i for i, _, _ in beats)} -> {sum(j for _, j, _ in beats)}; most more, most less:")
        for d, i, k in ratio[::-1][:4] + ratio[:2]:
            print(f"{d:+9.1%}  of {i}  {k}")
        print(f"most more among those of over 5 million: {max(x for x in ratio if x[1] > 5_000_000)}")
    print("to repeat:", *(k for d, k in lost if d > 100 or d > 0.05 * a[k]), sep="\n")


if __name__ == "__main__":
    here = Path(sys.argv[1]).resolve()
    here.mkdir(parents=True, exist_ok=True)
    if sys.argv[2:] == ["summary"]:
        summary(here)
    elif sys.argv[2:] == ["work"]:
        compare(here, "work.tsv", 1, [])
    elif len(sys.argv) > 2:
        compare(here, "command-repeats.tsv", 8, sys.argv[2:])
    else:
        compare(here, "command.tsv", 4, [])
