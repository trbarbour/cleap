#!/usr/bin/env python3
"""CB1 (doc/CHECKS.md; doc/integration/merge-log.md section 3.2): prune Lake's artifact store to one build's
live set.

Lake 4.25's artifact cache (LAKE_ARTIFACT_CACHE) keeps a content-addressed store:
  <store>/outputs/<scope>/<inputHash>.json   input hash -> the build's output description
  <store>/artifacts/<contentHash>.<ext>      the artifacts themselves
`lake build -o <live.jsonl>` writes, after a schema line, one [inputHash, outputs] pair per target the build
touched (built or fetched). CI saves the store after a green build; without pruning it would grow with every
commit until GitHub's cache quota evicts it.

Invariant established (checked as a postcondition): the store holds exactly the live mappings, each with the
output description the live file gives for its input, and exactly the artifacts those descriptions name.

The whole plan is computed and validated before anything is deleted, so a refusal leaves the store as it
was, and a second run on a pruned store deletes nothing. Over-pruning would only cost time (a missing mapping
or artifact is a cache miss and Lake rebuilds), but the checks refuse anything outside the format below.

Output description (Lake 4.25, Lake/Build/ModuleArtifacts.lean `ModuleOutputDescrs.toJson`, and a single
`ArtifactDescr` for object files, libraries and executables), one of:
  - a file name (string);
  - an object with keys "o" (nonempty list of file names), "i" and "c" (file names), and optionally "r" and
    "b" (file names), and no other key.
A file name is a nonempty string with no "/" and not "." or "..".

The store has one scope (the package, KicsLean): a second directory under outputs/ is refused, since live
entries carry no scope to match it against.

Usage: prune-lake-cache.py [--dry-run] <store> <live.jsonl>
Exit 0 on success, 1 on a refused input or a failed postcondition, 2 on bad arguments.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import NoReturn

SCHEMA_VERSION = "2025-09-10"  # Lake 4.25's CacheMap.schemaVersion (Lake/Config/Cache.lean)
MODULE_REQUIRED = {"o", "i", "c"}
MODULE_OPTIONAL = {"r", "b"}

Json = object  # a decoded JSON value


class Refused(Exception):
    pass


def die(code: int, msg: str) -> NoReturn:
    print(f"prune-lake-cache: {msg}", file=sys.stderr)
    sys.exit(code)


def is_file_name(x: Json) -> bool:
    return isinstance(x, str) and x != "" and "/" not in x and x not in (".", "..")


def artifacts_of(where: str, outputs: Json) -> frozenset[str]:
    """The artifact file names an output description names; refuses anything outside the format."""
    if isinstance(outputs, str):
        if not is_file_name(outputs):
            raise Refused(f"{where}: {outputs!r} is not a file name")
        return frozenset({outputs})
    if isinstance(outputs, dict):
        keys = set(outputs)
        if not MODULE_REQUIRED <= keys or not keys <= MODULE_REQUIRED | MODULE_OPTIONAL:
            raise Refused(f"{where}: module outputs with keys {sorted(keys)}")
        olean = outputs["o"]
        if not (isinstance(olean, list) and olean and all(is_file_name(n) for n in olean)):
            raise Refused(f"{where}: \"o\" is not a nonempty list of file names")
        names: set[str] = set(olean)
        for k in keys - {"o"}:
            v = outputs[k]
            if not isinstance(v, str) or not is_file_name(v):
                raise Refused(f"{where}: {k!r} is not a file name")
            names.add(v)
        return frozenset(names)
    raise Refused(f"{where}: outputs are neither a file name nor module outputs: {json.dumps(outputs)[:80]}")


@dataclass(frozen=True)
class Live:
    outputs: dict[str, Json]  # input hash -> its output description (one per input)


def read_live(path: Path) -> Live:
    lines = [l for l in path.read_text().splitlines() if l.strip()]
    if not lines:
        raise Refused(f"{path}: empty")
    try:
        version = json.loads(lines[0])
    except json.JSONDecodeError as e:
        raise Refused(f"{path}: line 1 is not JSON: {e}")
    if version != SCHEMA_VERSION:
        raise Refused(f"{path}: schema {version!r}, expected {SCHEMA_VERSION!r}")
    outputs: dict[str, Json] = {}
    for i, line in enumerate(lines[1:], start=2):
        where = f"{path}: line {i}"
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as e:
            raise Refused(f"{where}: not JSON: {e}")
        if not (isinstance(entry, list) and len(entry) == 2 and is_file_name(entry[0])):
            raise Refused(f"{where}: not [inputHash, outputs]")
        key, out = entry
        artifacts_of(where, out)  # validates the description
        if key in outputs and outputs[key] != out:
            raise Refused(f"{where}: input {key} listed twice with different outputs")
        outputs[key] = out
    if not outputs:
        raise Refused(f"{path}: no mappings")
    return Live(outputs)


@dataclass(frozen=True)
class Plan:
    drop_mappings: list[Path]
    drop_artifacts: list[Path]
    kept_mappings: int
    kept_artifacts: frozenset[str]


def plan(store: Path, live: Live) -> Plan:
    """What to delete so that the store holds exactly the live set; refuses if that set is not all there."""
    outputs_dir, artifacts_dir = store / "outputs", store / "artifacts"
    if not outputs_dir.is_dir() or not artifacts_dir.is_dir():
        raise Refused(f"{store}: not a Lake artifact store (no outputs/ and artifacts/)")
    scopes = list(outputs_dir.iterdir())
    if len(scopes) != 1 or not scopes[0].is_dir():
        raise Refused(f"{outputs_dir}: expected exactly one scope directory, found {sorted(p.name for p in scopes)}")
    scope = scopes[0]

    mapping_files = {p.name: p for p in scope.iterdir()}
    drop_mappings = [p for name, p in sorted(mapping_files.items())
                     if not (name.endswith(".json") and name[:-5] in live.outputs)]
    kept: set[str] = set()
    for key, out in sorted(live.outputs.items()):
        p = mapping_files.get(key + ".json")
        if p is None or not p.is_file():
            raise Refused(f"live mapping {key} is not in the store")
        try:
            stored = json.loads(p.read_text())
        except json.JSONDecodeError as e:
            raise Refused(f"{p}: not JSON: {e}")
        if stored != out:
            raise Refused(f"{p}: the store's outputs for this input differ from the live file's")
        kept |= artifacts_of(str(p), stored)

    present = {p.name: p for p in artifacts_dir.iterdir()}
    missing = sorted(n for n in kept if n not in present or not present[n].is_file())
    if missing:
        raise Refused(f"{len(missing)} artifacts of live mappings are not in the store, e.g. {missing[:3]}")
    drop_artifacts = [p for n, p in sorted(present.items()) if n not in kept]
    if any(p.is_dir() for p in drop_mappings + drop_artifacts):
        raise Refused("a directory where the store has only files")
    return Plan(drop_mappings, drop_artifacts, len(live.outputs), frozenset(kept))


def main(argv: list[str]) -> int:
    dry = "--dry-run" in argv
    args = [a for a in argv if a != "--dry-run"]
    if len(args) != 2:
        die(2, "usage: prune-lake-cache.py [--dry-run] <store> <live.jsonl>")
    store, live_path = Path(args[0]), Path(args[1])
    try:
        live = read_live(live_path)
        todo = plan(store, live)
    except Refused as e:
        die(1, f"refused, store unchanged: {e}")

    if not dry:
        for p in todo.drop_mappings + todo.drop_artifacts:
            p.unlink()
        # Postcondition: the store now holds exactly the live set (planning again finds nothing to drop).
        try:
            again = plan(store, live)
        except Refused as e:
            die(1, f"postcondition failed after pruning: {e}")
        if again.drop_mappings or again.drop_artifacts or again.kept_artifacts != todo.kept_artifacts:
            die(1, "postcondition failed: the store does not hold exactly the live set after pruning")

    verb = "would drop" if dry else "dropped"
    print(f"prune-lake-cache: kept {todo.kept_mappings} mappings and {len(todo.kept_artifacts)} artifacts; "
          f"{verb} {len(todo.drop_mappings)} mappings and {len(todo.drop_artifacts)} artifacts")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
