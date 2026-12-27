#!/usr/bin/env python3
"""Step M120: the commands of Reading.lean on the 216 client requests of step M33. PROTOCOL.md says what counts.

    measure.py DIR read ROUNDS          each way of reading, the parts and the kernel; DIR/read.tsv
    measure.py DIR command ROUNDS       the whole command with each way; DIR/command.tsv
    measure.py DIR NAME ROUNDS KEY…     either of them for these requests only; added to DIR/NAME.tsv
    measure.py DIR each                 every part read for itself; DIR/each.tsv
    measure.py DIR summary              what came of it

It needs `lake build` here and in scripts/m33 (`M33` and `m33`), and LEAN_PATH from `lake env`. Nothing else may run meanwhile."""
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

KINDS = ("READ", "PART", "KERNEL", "COMMAND", "EACH")
PARTS = ("outcome", "record", "status", "detail", "cuts", "names", "round", "leftOut", "answer", "operands", "decode", "text")


def lean(out: Path, command: str, keys: list[str]) -> list[str]:
    r = m65.lean(out, "import Reading\nimport Client\n" + "\n".join(m65.sections(command, keys or None)) + "\n", 3600)
    assert r.code == 0, r.out[-3000:]
    return [x for x in r.out.splitlines() if x.split("\t")[0] in KINDS]


def rounds(out: Path, name: str, count: int, keys: list[str]) -> None:
    file = out / f"{name}.tsv"
    if not keys:
        file.unlink(missing_ok=True)
    done = {x.split("\t")[1] for x in file.read_text().splitlines()} if file.exists() else set()
    for i in range(len(done), len(done) + count):
        made = lean(out, f"m120_{name} {i}", keys)
        with file.open("a") as f:
            print(*made, sep="\n", file=f)


def table(file: Path, kind: str) -> dict[str, dict[str, tuple[float, int]]]:
    """For each name and request the median time in ms, and the heartbeats of its first round."""
    seen: dict[tuple[str, str], list[tuple[int, int]]] = defaultdict(list)
    for x in file.read_text().splitlines():
        k, _, key, name, t, b, *_ = x.split("\t")
        if k == kind:
            seen[name, key].append((int(t), int(b)))
    made: dict[str, dict[str, tuple[float, int]]] = defaultdict(dict)
    for (name, key), v in seen.items():
        made[name][key] = (median(t for t, _ in v) / 1000, v[0][1])
    return made


def arms(t: dict[str, dict[str, tuple[float, int]]], base: str) -> None:
    for name, v in t.items():
        times, beats = [x for x, _ in v.values()], [b for _, b in v.values()]
        lost = sorted(((v[k][0] - t[base][k][0], k) for k in v), reverse=True)
        print(f"  {name:9} {len(v)} requests, all {sum(times) / 1000:6.1f} s, median {median(times):4.0f} ms, {sum(beats) / 1e6:7.1f} million heartbeats; more than 100 ms slower than {base}: "
              + (f"{sum(d > 100 for d, _ in lost)}: " + ", ".join(f"{k} {t[base][k][0]:.0f} -> {v[k][0]:.0f}" for d, k in lost[:6] if d > 100) if lost[0][0] > 100 else "none"))


def summary(out: Path) -> None:
    if (out / "read.tsv").exists():
        print("Reading:")
        arms(table(out / "read.tsv", "READ"), "together")
        print("The parts, one after another with their caches kept:")
        t = table(out / "read.tsv", "PART")
        for name in PARTS:
            v = t[name]
            top = max(v, key=lambda k: v[k][1])
            print(f"  {name:9} {sum(x for x, _ in v.values()) / 1000:7.2f} s, {sum(b for _, b in v.values()) / 1e6:7.2f} million heartbeats; most: {top}, {v[top][1] / 1e6:.2f}")
        keys = t["status"].keys()
        reading = {k: sum(t[name][k][1] for name in ("outcome", "record", "status", "detail", "cuts", "names", "round")) for k in keys}
        for name in ("status", "cuts", "detail"):
            share = sorted((t[name][k][1] / reading[k], k) for k in keys)
            print(f"  {name}: a share of the reading of {share[0][0]:.0%} to {share[-1][0]:.0%}, {median(x for x, _ in share):.0%} at the median")
        print("The kernel:")
        arms(table(out / "read.tsv", "KERNEL"), "one")
    if (out / "command.tsv").exists():
        print("The whole command:")
        arms(table(out / "command.tsv", "COMMAND"), "today")


if __name__ == "__main__":
    here = Path(sys.argv[1]).resolve()
    here.mkdir(parents=True, exist_ok=True)
    match sys.argv[2:]:
        case ["summary"]:
            summary(here)
        case ["each"]:
            (here / "each.tsv").write_text("\n".join(lean(here, "m120_each", [])) + "\n")
        case [("read" | "command") as name, count, *keys]:
            rounds(here, name, int(count), keys)
        case _:
            sys.exit(__doc__)
