#!/usr/bin/env python3
"""outside.py OUT: gives the declarations that the change frees of choice to two checkers that aren't Lean's kernel.

Reads OUT/roots.tsv (`run.sh judge`). `leanexport` writes them from the rebuilt tree with all they rest on, and
`con-ron` and `nanoda` check the file. `nanoda` is told that only `propext` and `Quot.sound` are permitted. As a
control the first of them is exported from the release too, where `nanoda` must refuse it, for choice.

Left out: names with a numeric or unusual component, which the exporter's command line can't express, and roots that
use an axiom of a test on purpose. The number of each is printed.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Final

CHOICE: Final = '"Classical" "choice"'
PERMITTED: Final = {'"propext"', '"Quot" "sound"'}
PLAIN: Final = re.compile(r'"([A-Za-z_][\w\'!?]*)"')
#: `con-ron` wants core's operations on numbers before what is compiled from them.
FIRST: Final = tuple(f"Nat.{f}" for f in ("div", "mod", "gcd", "land", "lor", "xor", "log2", "shiftLeft",
                                           "shiftRight", "div_eq", "mod_eq"))


def plain(encoded: str) -> str | None:
    parts = [PLAIN.fullmatch(p) for p in encoded.split(" ")]
    return ".".join(p.group(1) for p in parts if p) if all(parts) else None


def export(toolchain: Path, tree: Path, modules: list[str], names: list[str], file: Path) -> None:
    env = {"PATH": f"{toolchain}/bin:/usr/bin:/bin", "LEAN_PATH": str(tree / ".lake/build/lib/lean")}
    with file.open("w") as f:
        subprocess.run([str(toolchain / "bin/leanexport"), *modules, "--", *names], env=env, stdout=f, check=True)


def nanoda(toolchain: Path, file: Path) -> tuple[int, str]:
    config = file.with_suffix(".json")
    config.write_text(json.dumps({
        "export_file_path": str(file), "permitted_axioms": ["Quot.sound", "propext"],
        "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True, "num_threads": 2}))
    r = subprocess.run([str(toolchain / "bin/nanoda_bin"), str(config)], capture_output=True, text=True, check=False)
    return r.returncode, (r.stdout + r.stderr).strip()


def main(out: Path, release: Path) -> int:
    toolchain = out / "toolchain"
    names, modules, unusual, fixtures = [], set(), 0, 0
    for line in (out / "roots.tsv").read_text(encoding="utf-8").splitlines():
        name, module, _kind, _baseline, stock, _frozen, rebuilt, *_ = line.split("\t")
        if CHOICE not in stock or CHOICE in rebuilt or rebuilt == "absent":
            continue
        n, m = plain(name), plain(module)
        if n is None or m is None:
            unusual += 1
        elif not set(filter(None, rebuilt.split(","))) <= PERMITTED:
            fixtures += 1
        else:
            names.append(n)
            modules.add(m)
    print(f"{len(names)} freed declarations; left out: {unusual} by name, {fixtures} with an axiom of a test")
    file = out / "freed.ndjson"
    export(toolchain, out / "rebuilt", sorted(modules), [*FIRST, *names], file)
    ron = subprocess.run([str(toolchain / "bin/con-ron"), "--verified", str(file)], capture_output=True, text=True,
                         check=False)
    print((ron.stdout + ron.stderr).strip())
    code, said = nanoda(toolchain, file)
    print(f"nanoda: exit {code} {said}")
    control = out / "control.ndjson"
    export(release, out / "release", sorted(modules), [names[0]], control)
    refused, why = nanoda(release, control)
    print(f"control, {names[0]} on the release: nanoda exit {refused}: {why.splitlines()[0] if why else ''}")
    return 0 if names and ron.returncode == 0 and code == 0 and refused != 0 and "Classical.choice" in why else 1


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1]), Path(sys.argv[2])))
