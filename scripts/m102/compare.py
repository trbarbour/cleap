#!/usr/bin/env python3
"""Step M102: the same requests in two checkouts. PROTOCOL.md has the requests and the limits.

    compare.py OUT BEFORE AFTER client      all client requests, three rounds; OUT/client.tsv
    compare.py OUT BEFORE AFTER generated   the 44 generated requests that step M81 could show, each in a new process, twice; OUT/generated.tsv
    compare.py OUT BEFORE AFTER again KEY…  these client requests eight more times; OUT/again.tsv

BEFORE and AFTER are checkouts in which this directory is built. One process at a time; the checkouts take turns."""
import os
import subprocess
import sys
from importlib import util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m65compare", HERE.parent / "m65" / "compare.py")
assert spec and spec.loader
m65 = util.module_from_spec(spec)
spec.loader.exec_module(m65)
SIDES = ("before", "after")


def use(tree: Path) -> None:
    """The list of client requests comes from this checkout, since only BEFORE and AFTER are built. It is the same in both."""
    vars(m65)["M33"] = tree / "scripts/m33"


def run(out: Path, tree: Path, text: str, limit: float) -> list[str]:
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=tree / "scripts/m102", capture_output=True, text=True, check=True).stdout.strip()
    os.environ["LEAN_PATH"] = path
    r = m65.lean(out, text, limit)
    assert r.code == 0, f"{tree}: exit {r.code}: {r.out[-2000:]}"
    return [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]


def client(out: Path, trees: dict[str, Path], rounds: int, only: list[str] | None, name: str) -> None:
    with (out / name).open("w") as f:
        for i in range(rounds):
            made = m65.sections(f"m102_client {i}", only)
            for side in SIDES if i % 2 == 0 else SIDES[::-1]:
                rows = run(out, trees[side], "import Clock102\nimport Client\n" + "\n".join(made) + "\n", 3600)
                assert len(rows) == 2 * (216 if only is None else len(only)), len(rows)
                print(*(f"{side}\t{x}" for x in rows), sep="\n", file=f, flush=True)


def generated(out: Path, trees: dict[str, Path]) -> None:
    shown = [x.split("\t")[2] for x in (HERE.parent / "m81/generated.tsv").read_text().splitlines() if x.split("\t")[3:5] == ["shown", "shown"]]
    with (out / "generated.tsv").open("w") as f:
        for i in range(2):
            for n, (source, key) in enumerate(x for x in m65.sample() if x[1] in shown):
                for side in SIDES if (n + i) % 2 == 0 else SIDES[::-1]:
                    for row in run(out, trees[side], f'import Compare81\nm81_system "{out / source}.in" "{key}" "shown"\n', 300):
                        print(side, i, *row.split("\t")[1:], sep="\t", file=f, flush=True)


if __name__ == "__main__":
    out, *both = (Path(x).resolve() for x in sys.argv[1:4])
    trees = dict(zip(SIDES, both, strict=True))
    use(trees["before"])
    match sys.argv[4]:
        case "client": client(out, trees, 3, None, "client.tsv")
        case "generated": generated(out, trees)
        case "again" if len(sys.argv) == 5: (out / "again.tsv").write_text("")  # no request lost enough
        case "again": client(out, trees, 8, sys.argv[5:], "again.tsv")
        case other: raise SystemExit(f"no part {other}")
