#!/usr/bin/env python3
"""Step M82: the same requests by `#logic_neg_show` in two checkouts. PROTOCOL.md has the requests and the limits.

    compare.py OUT BEFORE AFTER client      all client requests, three rounds; OUT/client.tsv
    compare.py OUT BEFORE AFTER generated   the generated requests of step M65 once, and wide:80 five times; OUT/generated.tsv
    compare.py OUT BEFORE AFTER again KEY…  these client requests eight more times; OUT/again.tsv

BEFORE and AFTER are checkouts in which `scripts/m82` is built. One process at a time; the checkouts take turns."""
import os
import subprocess
import sys
from functools import partial
from importlib import util
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = util.spec_from_file_location("m47compare", HERE.parent / "m47" / "compare.py")
assert spec and spec.loader
m47 = util.module_from_spec(spec)
spec.loader.exec_module(m47)
SIDES = ("before", "after")


def run(out: Path, tree: Path, text: str, limit: float) -> list[str]:
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=tree / "scripts/m82", capture_output=True, text=True, check=True).stdout.strip()
    os.environ["LEAN_PATH"] = path
    r = m47.lean(out, text, limit)
    rows = [x.split("\t", 1)[1] for x in r.out.splitlines() if x.startswith("RUN\t")]
    return rows or [f"\t\t{'over' if r.code is None else f'exit {r.code}'}\t0\t\t0"]


def client(out: Path, trees: dict[str, Path], rounds: int, only: list[str], name: str) -> None:
    with (out / name).open("w") as f:
        for i in range(rounds):
            made = m47.sections(f"m82_client {i}")
            if only:
                made = ["\n".join(x for x in s.split("\n") if "m82_client" not in x or any(f'"{k}"' in x for k in only)) for s in made]
                made = [s for s in made if "m82_client" in s]
            for side in SIDES if i % 2 == 0 else SIDES[::-1]:
                rows = run(out, trees[side], "import Clock\nimport Client\n" + "\n".join(made) + "\n", 3600)
                assert len(rows) == (len(only) or 216), rows[-1]
                print(*(f"{side}\t{x}" for x in rows), sep="\n", file=f, flush=True)


def generated(out: Path, trees: dict[str, Path]) -> None:
    keys = [tuple(x.split("\t")) for x in (HERE / "keys.tsv").read_text().splitlines()]
    with (out / "generated.tsv").open("w") as f:
        for n, (source, key) in enumerate(keys + 4 * [k for k in keys if k[1].startswith("wide:80(")]):
            for side in SIDES if n % 2 == 0 else SIDES[::-1]:
                [row] = run(out, trees[side], f'import Clock\nm47_system "{out / source}.in" "{key}" "today"\n', 150)
                print(side, n, key, *row.split("\t")[1:], sep="\t", file=f, flush=True)


if __name__ == "__main__":
    out, before, after = (Path(x).resolve() for x in sys.argv[1:4])
    trees = dict(zip(SIDES, (before, after)))
    parts = {"client": partial(client, out, trees, 3, [], "client.tsv"), "generated": partial(generated, out, trees), "again": partial(client, out, trees, 8, sys.argv[5:], "again.tsv")}
    parts[sys.argv[4]]()
