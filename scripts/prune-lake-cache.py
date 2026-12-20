#!/usr/bin/env python3
"""CB2 (doc/integration/merge-log.md, section 3.2): prune Lake's artifact store to one build's live set.

Lake 4.25's artifact cache (LAKE_ARTIFACT_CACHE) keeps a content-addressed store:
  <store>/outputs/<scope>/<inputHash>.json   input hash -> the build's output artifact names
  <store>/artifacts/<contentHash>.<ext>      the artifacts themselves
`lake build -o <live.jsonl>` writes the mappings the build touched (built or fetched). CI saves the store
after a green build; without pruning it would grow with every commit until GitHub's cache quota evicts it.

This keeps exactly the mappings named in <live.jsonl> and the artifacts they reference, and deletes the
rest. Over-pruning costs only time (a missing mapping or artifact is a cache miss, and Lake rebuilds), but
the script still checks its preconditions and postconditions, so a malformed live file cannot empty the
store.

Usage: prune-lake-cache.py [--dry-run] <store> <live.jsonl>
Exit 0 on success, 1 on a failed precondition or postcondition, 2 on bad arguments.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import NoReturn

SCHEMA_VERSION = "2025-09-10"  # Lake 4.25's CacheMap.schemaVersion (Lake/Config/Cache.lean)


def die(code: int, msg: str) -> NoReturn:
    print(f"prune-lake-cache: {msg}", file=sys.stderr)
    sys.exit(code)


@dataclass(frozen=True)
class LiveSet:
    inputs: frozenset[str]     # input hashes whose mappings stay
    artifacts: frozenset[str]  # artifact file names those mappings reference


def artifact_names(value: object) -> set[str]:
    """Every string inside a mapping's output description: Lake names artifacts by file name."""
    if isinstance(value, str):
        return {value}
    if isinstance(value, list):
        return set().union(*(artifact_names(v) for v in value)) if value else set()
    if isinstance(value, dict):
        return set().union(*(artifact_names(v) for v in value.values())) if value else set()
    return set()  # numbers, booleans and null name no artifact


def is_plain_name(name: str) -> bool:
    return name != "" and "/" not in name and name not in (".", "..")


def read_live(path: Path) -> LiveSet:
    lines = [l for l in path.read_text().splitlines() if l.strip()]
    if not lines:
        die(1, f"{path}: empty; refusing to prune")
    try:
        version = json.loads(lines[0])
    except json.JSONDecodeError as e:
        die(1, f"{path}: line 1 is not JSON: {e}")
    if version != SCHEMA_VERSION:
        die(1, f"{path}: schema {version!r}, expected {SCHEMA_VERSION!r} (Lake changed its format?)")
    inputs: set[str] = set()
    arts: set[str] = set()
    for i, line in enumerate(lines[1:], start=2):
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as e:
            die(1, f"{path}: line {i} is not JSON: {e}")
        if not (isinstance(entry, list) and len(entry) == 2 and isinstance(entry[0], str)):
            die(1, f"{path}: line {i} is not [inputHash, outputs]")
        names = artifact_names(entry[1])
        bad = [n for n in names if not is_plain_name(n)]
        if not is_plain_name(entry[0]) or bad:
            die(1, f"{path}: line {i} names a path, not a file name: {entry[0]!r} {bad}")
        inputs.add(entry[0])
        arts |= names
    if not inputs:
        die(1, f"{path}: no mappings; refusing to prune")
    return LiveSet(frozenset(inputs), frozenset(arts))


def main(argv: list[str]) -> int:
    dry = "--dry-run" in argv
    args = [a for a in argv if a != "--dry-run"]
    if len(args) != 2:
        die(2, "usage: prune-lake-cache.py [--dry-run] <store> <live.jsonl>")
    store, live_path = Path(args[0]), Path(args[1])
    outputs_dir, artifacts_dir = store / "outputs", store / "artifacts"
    if not outputs_dir.is_dir() or not artifacts_dir.is_dir():
        die(1, f"{store}: not a Lake artifact store (no outputs/ and artifacts/)")
    live = read_live(live_path)

    # Precondition: the build that wrote the live file left every artifact it names in the store.
    present = {p.name for p in artifacts_dir.iterdir() if p.is_file()}
    missing = sorted(live.artifacts - present)
    if missing:
        die(1, f"{len(missing)} live artifacts are not in the store, e.g. {missing[:3]}")

    mapping_files = [p for d in outputs_dir.iterdir() if d.is_dir() for p in d.iterdir() if p.is_file()]
    found_inputs = {p.stem for p in mapping_files if p.suffix == ".json"}
    unmapped = sorted(live.inputs - found_inputs)
    if unmapped:
        die(1, f"{len(unmapped)} live mappings are not in the store, e.g. {unmapped[:3]}")

    drop_maps = [p for p in mapping_files if not (p.suffix == ".json" and p.stem in live.inputs)]
    drop_arts = sorted(present - live.artifacts)
    if not dry:
        for p in drop_maps:
            p.unlink()
        for n in drop_arts:
            (artifacts_dir / n).unlink()

        # Postcondition: the store holds exactly the live set.
        after_arts = {p.name for p in artifacts_dir.iterdir() if p.is_file()}
        after_maps = {p.stem for d in outputs_dir.iterdir() if d.is_dir() for p in d.iterdir() if p.is_file()}
        if after_arts != set(live.artifacts) or after_maps != set(live.inputs):
            die(1, "store does not hold exactly the live set after pruning")

    verb = "would drop" if dry else "dropped"
    print(f"prune-lake-cache: kept {len(live.inputs)} mappings and {len(live.artifacts)} artifacts; "
          f"{verb} {len(drop_maps)} mappings and {len(drop_arts)} artifacts")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
