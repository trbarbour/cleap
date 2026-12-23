#!/usr/bin/env python3
"""CB1 (doc/CHECKS.md; doc/integration/merge-log.md section 3.2): prune Lake's artifact store to one build's
live set.

Lake's artifact cache (LAKE_ARTIFACT_CACHE) keeps a content-addressed store:
  <store>/outputs/<scope>/<inputHash>.json   input hash -> the build's record: which files it made
  <store>/artifacts/<contentHash>.<ext>      the files themselves
`lake build -o <live.jsonl>` writes the live list: a version mark on the first line, then one [inputHash, what] pair per
target the build touched (built or fetched). CI saves the store after a green build; without pruning it would grow with
every commit until GitHub's cache quota evicts it.

Invariant established (checked as a postcondition): the store holds exactly the records of the live inputs, each in
agreement with the live list, and exactly the files that those records name.

The whole plan is computed and validated before anything is deleted, so a refusal leaves the store as it was, and a
second run on a pruned store deletes nothing. Over-pruning would only cost time (a missing record or file is a cache
miss and Lake rebuilds), but the checks refuse anything outside the formats below.

Two formats (step I16, doc/TASK-I16.md B1), each with a reader of its own, chosen by the version marks alone:

  2025-09-10, Lake of Lean 4.25.0.
    Live list: `what` is the record itself, and the store's record must be the same.
    Record: a file name (an object file, a library, an executable), or a module's object: "o" (nonempty list), "i", "c",
    optionally "r", "b".
  2026-03-17, Lake of Lean 4.36.0 and 4.37.1.
    Live list: `what` is one file name: for a module, the packed file `<hash>.ltar` that `-o` makes; else the file itself.
    Record: an envelope {"schemaVersion": "2026-02-25", "service": null, "data": ...}. The data is a file name, or a
    module's object: "m" (a Boolean), "o" (nonempty list), "i", "c", optionally "r", "rs", "b", "l".
    What is live comes from the live list, which files to keep from the records alone (B2). A fetch reads the separate
    files, so a packed file goes (B3) unless a record names it ("l"; none of ours has: Lake writes it only when it builds
    in a directory where a packed file was left).

A file name is a nonempty string with no "/" and not "." or "..". Neither format's record is read unless it is live: a
store may hold leftovers of the other toolchain, and they are dropped.

The store has one scope (the package, KicsLean): a second directory under outputs/ is refused, since live entries carry
no scope to match it against.

Usage: prune-lake-cache.py [--dry-run] <store> <live.jsonl>
Exit 0 on success, 1 on a refused input or a failed postcondition, 2 on bad arguments.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

Json = object  # a decoded JSON value


class Refused(Exception):
    pass


def die(code: int, msg: str) -> NoReturn:
    print(f"prune-lake-cache: {msg}", file=sys.stderr)
    sys.exit(code)


def is_file_name(x: Json) -> bool:
    return isinstance(x, str) and x != "" and "/" not in x and x not in (".", "..")


def decode(where: str, text: str) -> Json:
    try:
        value: Json = json.loads(text)
    except json.JSONDecodeError as e:
        raise Refused(f"{where}: not JSON (cut short?): {e}")
    return value


@dataclass(frozen=True)
class Module:
    """A module's record: the files it names."""
    files: frozenset[str]


@dataclass(frozen=True)
class Single:
    """The record of a target with one file."""
    file: str


Outputs = Module | Single


def files_of(out: Outputs) -> frozenset[str]:
    return out.files if isinstance(out, Module) else frozenset({out.file})


def outputs_of(where: str, value: Json, optional: frozenset[str], marked: bool) -> Outputs:
    """The files a record's data names; refuses any other shape. `marked`: a module says whether its file begins with
    `module` ("m")."""
    if isinstance(value, str):
        if not is_file_name(value):
            raise Refused(f"{where}: {value!r} is not a file name")
        return Single(value)
    if not isinstance(value, dict):
        raise Refused(f"{where}: outputs are neither a file name nor module outputs: {json.dumps(value)[:80]}")
    keys = set(value)
    required = {"o", "i", "c"} | ({"m"} if marked else set())
    if not required <= keys or not keys <= required | optional:
        raise Refused(f"{where}: module outputs with keys {sorted(keys)}")
    if marked and not isinstance(value["m"], bool):
        raise Refused(f"{where}: \"m\" is not a Boolean")
    olean = value["o"]
    if not (isinstance(olean, list) and olean and all(is_file_name(n) for n in olean)):
        raise Refused(f"{where}: \"o\" is not a nonempty list of file names")
    names: set[str] = set(olean)
    for k in sorted(keys - {"o", "m"}):
        if not is_file_name(value[k]):
            raise Refused(f"{where}: {k!r} is not a file name")
        names.add(value[k])
    return Module(frozenset(names))


@dataclass(frozen=True)
class Format:
    """One format of the live list and of the records that go with it."""
    live_mark: str                                          # the live list's first line
    check_live: Callable[[str, Json], None]                 # refuses a malformed `what`
    read_record: Callable[[str, Json], Outputs]             # (where, record)
    agrees: Callable[[Json, Json, Outputs], bool]           # (what, record, the record as read)


def old_outputs(where: str, value: Json) -> Outputs:
    return outputs_of(where, value, frozenset({"r", "b"}), marked=False)


def old_live(where: str, what: Json) -> None:
    old_outputs(where, what)


RECORD_MARK: Final = "2026-02-25"  # Lake 4.36.0's and 4.37.1's CacheOutput.schemaVersion


def new_live(where: str, what: Json) -> None:
    if not is_file_name(what):
        raise Refused(f"{where}: {json.dumps(what)[:80]} is not a file name")


def new_record(where: str, record: Json) -> Outputs:
    mark = record.get("schemaVersion") if isinstance(record, dict) else None
    if mark != RECORD_MARK:
        raise Refused(f"{where}: a record with the version mark {mark!r}, expected {RECORD_MARK!r}")
    assert isinstance(record, dict)
    if set(record) != {"schemaVersion", "service", "data"} or record["service"] is not None:
        raise Refused(f"{where}: a record from a cache service, or with other keys: {sorted(record)}")
    return outputs_of(where, record["data"], frozenset({"r", "rs", "b", "l"}), marked=True)


def new_agrees(what: Json, _record: Json, out: Outputs) -> bool:
    if isinstance(out, Single):
        return what == out.file
    return isinstance(what, str) and what.endswith(".ltar")


FORMATS: Final = (
    Format("2025-09-10", old_live, old_outputs, lambda what, record, _: what == record),
    Format("2026-03-17", new_live, new_record, new_agrees),
)


@dataclass(frozen=True)
class Live:
    format: Format
    entries: dict[str, Json]  # input hash -> what the live list says of it (one per input)


def read_live(path: Path) -> Live:
    try:
        lines = [l for l in path.read_text().splitlines() if l.strip()]
    except FileNotFoundError:
        raise Refused(f"{path}: no such live list")
    if not lines:
        raise Refused(f"{path}: empty")
    mark = decode(f"{path}: line 1", lines[0])
    known = [f for f in FORMATS if f.live_mark == mark]
    if not known:
        raise Refused(f"{path}: a live list with the version mark {mark!r}, expected one of {[f.live_mark for f in FORMATS]}")
    fmt = known[0]
    entries: dict[str, Json] = {}
    for i, line in enumerate(lines[1:], start=2):
        where = f"{path}: line {i}"
        entry = decode(where, line)
        if not (isinstance(entry, list) and len(entry) == 2 and is_file_name(entry[0])):
            raise Refused(f"{where}: not [inputHash, outputs]")
        key, what = entry
        fmt.check_live(where, what)
        if key in entries and entries[key] != what:
            raise Refused(f"{where}: input {key} listed twice with different outputs")
        entries[key] = what
    if not entries:
        raise Refused(f"{path}: no mappings")
    return Live(fmt, entries)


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
                     if not (name.endswith(".json") and name[:-5] in live.entries)]
    kept: set[str] = set()
    for key, what in sorted(live.entries.items()):
        p = mapping_files.get(key + ".json")
        if p is None or not p.is_file():
            raise Refused(f"live mapping {key} is not in the store")
        record = decode(str(p), p.read_text())
        out = live.format.read_record(str(p), record)
        if not live.format.agrees(what, record, out):
            raise Refused(f"{p}: the store's outputs for this input differ from the live file's")
        kept |= files_of(out)

    present = {p.name: p for p in artifacts_dir.iterdir()}
    missing = sorted(n for n in kept if n not in present or not present[n].is_file())
    if missing:
        raise Refused(f"{len(missing)} artifacts of live mappings are not in the store, e.g. {missing[:3]}")
    drop_artifacts = [p for n, p in sorted(present.items()) if n not in kept]
    if any(p.is_dir() for p in drop_mappings + drop_artifacts):
        raise Refused("a directory where the store has only files")
    return Plan(drop_mappings, drop_artifacts, len(live.entries), frozenset(kept))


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
