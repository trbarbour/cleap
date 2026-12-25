#!/usr/bin/env python3
"""Step I37: what `lake build -o` costs the build job, and whether the live set can be had without it.

    scripts/i37/live_set.py TREE STORE [--rounds N]

TREE is a worktree of its own, built once (its .lake is deleted and made again); STORE is a Lake artifact store that holds
that build (it is read, and copied by hard links). Needs the toolchain on PATH, 3 GB beside TREE and a quiet machine.

CI's build job runs `lake build --wfail -o LIVE`, since prune-lake-cache.py keeps what LIVE lists. For LIVE, Lake packs each
module's outputs into one `.ltar` file (`Module.packLtar` in Lake/Build/Module.lean), also for a module that it only fetched,
and the pruner then deletes these files. The same input hashes stand in the build directory, as `depHash` of the trace file
that Lake writes for every target it built or fetched.

It times both commands in turn from an empty build directory, first with every output in the store and then with the modules
that read the whole library left out, as after a landing. Then it prunes two copies of the store, one by each list.
Exit: 0 if both give the same keys and the same store; 1 if not.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Mapping
from pathlib import Path
from typing import Final

import landing_path

PRUNER: Final = Path(__file__).resolve().parent.parent / "prune-lake-cache.py"
MARK: Final = '"2026-03-17"'      # the live list's first line, for Lake of Lean 4.36.0


def from_traces(build: Path) -> dict[str, str]:
    """Input hash to what the live list would say, from the trace files of a build directory that began empty."""
    live: dict[str, str] = {}
    for path in sorted(build.rglob("*.trace")):
        trace = json.loads(path.read_text(encoding="utf-8"))
        outputs, key = trace["outputs"], trace["depHash"]
        assert isinstance(key, str) and isinstance(outputs, (dict, str)), f"{path}: another format"
        # the pruner asks of a module's entry only that it names a packed file
        live[key] = "none.ltar" if isinstance(outputs, dict) else outputs
    return live


def from_list(path: Path) -> dict[str, str]:
    first, *rest = path.read_text(encoding="utf-8").splitlines()
    assert first == MARK, f"the live list begins with {first}"
    return dict(map(json.loads, rest))


def build(tree: Path, store: Path, live: Path | None) -> tuple[float, int]:
    """Seconds, and modules compiled, of a build from an empty build directory."""
    shutil.rmtree(tree / ".lake", ignore_errors=True)
    began = time.monotonic()
    r = subprocess.run(["lake", "build", "--wfail", *(["-o", str(live)] if live else [])], cwd=tree, text=True, capture_output=True,
                       env={**os.environ, "LAKE_CACHE_DIR": str(store), "LAKE_ARTIFACT_CACHE": "true"})
    assert r.returncode == 0, r.stdout[-3000:] + r.stderr[-3000:]
    return time.monotonic() - began, r.stdout.count("] Built ")


def copy(store: Path, to: Path) -> Path:
    shutil.rmtree(to, ignore_errors=True)
    shutil.copytree(store, to, copy_function=os.link)
    return to


def prune(store: Path, live: Mapping[str, str], work: Path) -> list[str]:
    path = work / "live.jsonl"
    path.write_text("\n".join([MARK, *(json.dumps([k, v]) for k, v in sorted(live.items()))]) + "\n", encoding="utf-8")
    subprocess.run([sys.executable, str(PRUNER), str(store), str(path)], check=True)
    return sorted(str(p.relative_to(store)) for p in store.rglob("*") if p.is_file())


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("tree", type=Path)
    parser.add_argument("store", type=Path)
    parser.add_argument("--rounds", type=int, default=2)
    args = parser.parse_args()
    tree: Path = args.tree.resolve()
    with tempfile.TemporaryDirectory(dir=tree.parent, prefix="i37-") as tmp:
        work = Path(tmp)
        listed = work / "listed.jsonl"
        full = copy(args.store.resolve(), work / "full")
        _, compiled = build(tree, full, listed)
        assert compiled == 0, f"the store lacked {compiled} modules"
        packed, traced = from_list(listed), from_traces(tree / ".lake" / "build")
        print(f"keys: {len(packed)} by -o, {len(traced)} by the trace files, {len(packed.keys() ^ traced.keys())} in one only", flush=True)
        wanted = prune(copy(full, work / "a"), packed, work)
        same = packed.keys() == traced.keys() and wanted == prune(copy(full, work / "b"), traced, work)
        print(f"the pruned stores are {'the same' if same else 'DIFFERENT'}: {len(wanted)} files", flush=True)

        lib = tree / ".lake" / "build" / "lib" / "lean"
        whole = [json.loads(p.read_text(encoding="utf-8"))["depHash"] for p in lib.rglob("*.trace")
                 if landing_path.WHOLE_TREE.match(str(p.relative_to(lib).with_suffix("")).replace("/", "."))]
        after = copy(work / "a", work / "after")
        for k in whole:
            for record in after.glob(f"outputs/*/{k}.json"):
                record.unlink()
        for name, base in (("nothing to compile", work / "a"), (f"{len(whole)} whole-library modules to compile", after)):
            for n in range(args.rounds):
                for arm in ((None, listed) if n % 2 == 0 else (listed, None)):
                    seconds, compiled = build(tree, copy(base, work / "run"), arm)
                    print(f"{name}: {'with -o' if arm else 'without'} {seconds:.1f} s, compiled {compiled}", flush=True)
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
