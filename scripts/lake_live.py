#!/usr/bin/env python3
"""A store's live set from the trace files of one finished build, without `lake build -o` (step I38). Stage 1 of its adoption
(Tim, 25 December; section 6 of doc/reports/REPORT-I38.md): the build job and the early builds compare it with today's list,
which still decides everything. Only `begin` and `compare` run there.

    lake_live.py begin   TOKEN [--build .lake/build]             before the build: refuses a build directory that is there
    lake_live.py compare TOKEN STORE [--build D]                 after a green build and prune-lake-cache.py: would this list
                                                                 have left the very same store? Changes nothing, exits 0
    lake_live.py collect TOKEN --status N --out LIVE [--build D] after a build: N is its exit code
    lake_live.py prune   STORE LIVE [--dry-run]                  as prune-lake-cache.py, with this list
    lake_live.py digest  STORE                                   one hash of every path and content, to compare two stores

What may be read. Lake writes one trace file for every target that it built or fetched, beside the target's outputs. So the
trace files of a build directory are that build's live set if and only if the directory began empty and the build went
through. `begin` leaves a token as evidence of the first, `collect` wants the exit code 0 for the second, and it refuses a
trace older than the token. early_build.py deletes the build directory when it changes to an early store, so the traces that
are left there are the last build's, whichever build won.

Each trace is read strictly: its version mark, its keys, the shape of its hash, and the kind of target that its place says
(`kind_of`). Each output file must have its trace, and each trace its output files. A key seen twice must say the same.

The pruning itself is prune-lake-cache.py's, with all its refusals and its postcondition, on a third kind of list: an entry
says `module` or `file` and names the outputs, and the store's record must name exactly the same.

Anything unclear is an error (exit 1), and then nothing is written or deleted. `compare` alone reports it and exits 0, since
no verdict may hang on it yet: one line `live-sets: {"outcome": ...}` in the log, with `same`, `different` or `refused`, and the
same in the job's summary. Any outcome but `same` ends the rollout until it is explained.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys
import time
from collections.abc import Iterable, Mapping
from dataclasses import asdict, dataclass, replace
from pathlib import Path
from types import ModuleType
from typing import Final, Literal

Json = object
Kind = Literal["module", "file"]

TRACE_MARK: Final = "2025-09-10"        # Lake 4.36.0's BuildMetadata.schemaVersion
TRACE_KEYS: Final = frozenset({"schemaVersion", "depHash", "inputs", "outputs", "log", "synthetic"})
LIST_MARK: Final = "i38-traces-1"
HASH: Final = re.compile(r"[0-9a-f]{16}")


def load_pruner() -> ModuleType:
    spec = importlib.util.spec_from_file_location("prune_lake_cache", Path(__file__).resolve().parent / "prune-lake-cache.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module         # its dataclasses look their module up
    spec.loader.exec_module(module)
    return module


PRUNER: Final = load_pruner()


class Refused(Exception):
    pass


@dataclass(frozen=True)
class Entry:
    kind: Kind
    outputs: Json               # as the trace and the store's record state them

    def files(self) -> frozenset[str]:
        return read_outputs("an entry", self.kind, self.outputs)


def read_outputs(where: str, kind: Kind, outputs: Json) -> frozenset[str]:
    """The names of the output files, if the outputs have the shape of their kind."""
    try:
        read = PRUNER.outputs_of(where, outputs, frozenset({"r", "rs", "b"}), marked=True)
    except PRUNER.Refused as e:
        raise Refused(str(e)) from e
    if isinstance(read, PRUNER.Module) != (kind == "module"):
        raise Refused(f"{where}: the outputs of a {'file' if kind == 'module' else 'module'} where a {kind} is expected")
    files: frozenset[str] = PRUNER.files_of(read)
    return files


def kind_of(path: Path) -> Kind:
    """What a trace file belongs to, by its place in the build directory. A place not listed is refused: a new kind of target
    must be looked at first."""
    parts, name = path.parts, path.name
    if name.endswith(".ir.trace") or not name.endswith(".trace"):
        raise Refused(f"{path}: a trace of a separate code generation, or of a build that wasn't allowed; not supported")
    if parts[:2] == ("lib", "lean") and len(parts) > 2:
        return "module"
    if (parts[0] == "bin" and len(parts) == 2) or (parts[0] == "lib" and len(parts) == 2) or \
            (parts[0] == "ir" and re.search(r"\.o(\.export|\.noexport)?\.trace$", name)):
        return "file"
    raise Refused(f"{path}: no known kind of target has its trace here")


def unique(pairs: list[tuple[str, Json]]) -> dict[str, Json]:
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("a key stated twice")
    return out


def read_trace(where: Path, text: str) -> tuple[str, Entry]:
    kind = kind_of(where)
    try:
        trace: Json = json.loads(text, object_pairs_hook=unique)
    except ValueError as e:
        raise Refused(f"{where}: not a trace (cut short?): {e}") from e
    if not isinstance(trace, dict) or trace.get("schemaVersion") != TRACE_MARK:
        raise Refused(f"{where}: a trace with another version mark than {TRACE_MARK}")
    if trace.keys() != TRACE_KEYS:
        raise Refused(f"{where}: a trace with the keys {sorted(trace)}")
    key = trace["depHash"]
    if not isinstance(key, str) or HASH.fullmatch(key) is None:
        raise Refused(f"{where}: the input hash is {key!r}")
    read_outputs(str(where), kind, trace["outputs"])
    return key, Entry(kind, trace["outputs"])


# ---------------------------------------------------------------------------------------------------------------
# Outputs without a trace, and the reverse.

def outputs_with_traces(files: frozenset[Path]) -> dict[Path, Path]:
    """Each file that only a target of its own can have made, with the trace that must then be there."""
    out: dict[Path, Path] = {}
    for f in files:
        in_lib = f.parts[:2] == ("lib", "lean") and len(f.parts) > 2
        if in_lib and f.suffix == ".olean":
            out[f] = f.with_suffix(".trace")
        elif not in_lib and f.suffix not in (".trace", ".hash", ".rsp") and (
                f.parts[0] in ("bin", "lib") or re.search(r"\.o(\.export|\.noexport)?$", f.name)):
            out[f] = f.with_name(f.name + ".trace")
    return out


def check_pairs(files: frozenset[Path], traces: frozenset[Path]) -> None:
    wanted = outputs_with_traces(files)
    if bare := sorted(f for f, t in wanted.items() if t not in traces):
        raise Refused(f"{len(bare)} outputs have no trace, e.g. {bare[0]}")
    if lone := sorted(traces - frozenset(wanted.values())):
        raise Refused(f"{len(lone)} traces have no output, e.g. {lone[0]}")


# ---------------------------------------------------------------------------------------------------------------

def begin(token: Path, build: Path) -> None:
    if build.exists():
        raise Refused(f"{build} is there before the build: its traces would be taken for this build's")
    token.write_text(json.dumps({"build": str(build.resolve())}), encoding="utf-8")


def collect(token: Path, build: Path, status: int) -> dict[str, Entry]:
    """The live set of the build that ended with `status` and began after `token`."""
    if status != 0:
        raise Refused(f"the build ended with {status}: it has no live set")
    try:
        began, said = token.stat().st_mtime_ns, json.loads(token.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        raise Refused(f"no evidence that the build directory began empty: {e}") from e
    if said != {"build": str(build.resolve())}:
        raise Refused(f"the token is for another build directory: {said}")
    files = frozenset(p.relative_to(build) for p in build.rglob("*") if p.is_file())
    traces = frozenset(f for f in files if ".trace" in f.name)
    live: dict[str, Entry] = {}
    for t in sorted(traces):
        if (build / t).stat().st_mtime_ns < began:
            raise Refused(f"{t} is older than the build")
        key, entry = read_trace(t, (build / t).read_text(encoding="utf-8"))
        if live.setdefault(key, entry) != entry:
            raise Refused(f"{t}: the input {key} has other outputs in another trace")
    check_pairs(files, traces)
    if not live:
        raise Refused(f"{build} has no trace")
    return live


def render(live: Mapping[str, Entry]) -> str:
    lines: Iterable[Json] = [LIST_MARK, *([k, {"kind": e.kind, "outputs": e.outputs}] for k, e in sorted(live.items())), len(live)]
    return "".join(json.dumps(x, sort_keys=True) + "\n" for x in lines)


def parse(text: str) -> dict[str, Entry]:
    try:
        first, *rest = [json.loads(line, object_pairs_hook=unique) for line in text.splitlines()]
    except ValueError as e:
        raise Refused(f"the live list isn't whole: {e}") from e
    if first != LIST_MARK or len(rest) < 2 or rest[-1] != len(rest) - 1:
        raise Refused(f"a live list that begins with {first!r}, has no entry, or doesn't end with the number of its entries")
    live: dict[str, Entry] = {}
    for x in rest[:-1]:
        match x:
            case [str(key), {"kind": ("module" | "file") as kind, "outputs": outputs, **others}] if HASH.fullmatch(key) and not others:
                if key in live:
                    raise Refused(f"the input {key} is listed twice")
                live[key] = Entry(kind, outputs)
                live[key].files()
            case _:
                raise Refused(f"an entry of another form: {json.dumps(x)[:80]}")
    return live


def _agrees(what: Json, record: Json, _: Json) -> bool:
    assert isinstance(what, Entry) and isinstance(record, dict)
    return bool(record["data"] == what.outputs)


FORMAT: Final = PRUNER.Format(LIST_MARK, lambda where, what: None, PRUNER.new_record, _agrees)


def prune(store: Path, live: Mapping[str, Entry], dry: bool = False) -> tuple[int, int, int, int]:
    """Deletes from `store` all but the live set, by prune-lake-cache.py's own plan and postcondition. Returns the mappings
    and files kept, and those dropped. Refuses before anything is deleted."""
    listed = PRUNER.Live(FORMAT, dict(live))
    try:
        todo = PRUNER.plan(store, listed)
    except PRUNER.Refused as e:
        raise Refused(str(e)) from e
    if not dry:
        for p in todo.drop_mappings + todo.drop_artifacts:
            p.unlink()
        again = PRUNER.plan(store, listed)
        assert not again.drop_mappings and not again.drop_artifacts and again.kept_artifacts == todo.kept_artifacts
    return todo.kept_mappings, len(todo.kept_artifacts), len(todo.drop_mappings), len(todo.drop_artifacts)


@dataclass(frozen=True)
class Compared:
    outcome: Literal["same", "different", "refused"]
    records: int = 0
    files: int = 0
    extra_records: int = 0              # what this list would drop of what today's list kept
    extra_files: int = 0
    why: str = ""
    seconds: float = 0.0


def compare(token: Path, build: Path, store: Path) -> Compared:
    """Today's list has pruned `store`. A record that it kept and this list lacks would be dropped here; one that it dropped and
    this list has is missing, which `prune` refuses, as it does a record with other outputs. So `same` says that both lists
    leave the same store. A fault of the comparison itself is `refused` too: no build may fail by it."""
    began = time.monotonic()
    try:
        counts = prune(store, collect(token, build, 0), dry=True)
        told = Compared("same" if counts[2:] == (0, 0) else "different", *counts)
    except Exception as e:  # noqa: BLE001
        told = Compared("refused", why=f"{type(e).__name__}: {e}"[:500])
    return replace(told, seconds=round(time.monotonic() - began, 2))


def sentence(c: Compared) -> str:
    match c.outcome:
        case "same":
            return f"CB4: Lake's trace files give the same live set as -o: {c.records} records, {c.files} files ({c.seconds} s)"
        case "different":
            return (f"CB4: Lake's trace files give ANOTHER live set than -o: they lack {c.extra_records} records and {c.extra_files} files. "
                    "Today's list decided; stop the rollout (REPORT-I38, section 6)")
        case "refused":
            return f"CB4: the live set of Lake's trace files was REFUSED: {c.why}. Today's list decided; stop the rollout (REPORT-I38, section 6)"


def digest(store: Path) -> tuple[int, str]:
    """The number of files, and the hash of the list of their paths and contents. Times and archive order don't enter."""
    files = sorted((p.relative_to(store).as_posix(), p) for p in store.rglob("*") if p.is_file())
    whole = hashlib.sha256()
    for name, path in files:
        with path.open("rb") as f:
            whole.update(f"{name}\0{hashlib.file_digest(f, 'sha256').hexdigest()}\n".encode())
    return len(files), whole.hexdigest()


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    b, m, c, p, d = (sub.add_parser(n) for n in ("begin", "compare", "collect", "prune", "digest"))
    for s in (b, m, c):
        s.add_argument("token", type=Path)
        s.add_argument("--build", type=Path, default=Path(".lake/build"))
    m.add_argument("store", type=Path)
    c.add_argument("--status", type=int, required=True)
    c.add_argument("--out", type=Path, required=True)
    p.add_argument("store", type=Path)
    d.add_argument("store", type=Path)
    p.add_argument("live", type=Path)
    p.add_argument("--dry-run", action="store_true")
    a = parser.parse_args(argv)
    try:
        if a.command == "begin":
            begin(a.token, a.build)
        elif a.command == "compare":
            told = compare(a.token, a.build, a.store)
            print("live-sets: " + json.dumps(asdict(told)))
            print(("" if told.outcome == "same" else "::warning::") + sentence(told).replace("\n", " "))
            if where := os.environ.get("GITHUB_STEP_SUMMARY"):
                with open(where, "a", encoding="utf-8") as out:
                    out.write(sentence(told) + "\n")
        elif a.command == "digest":
            print("store-digest: {} files, sha256 {}".format(*digest(a.store)))
        elif a.command == "collect":
            text = render(collect(a.token, a.build, a.status))
            assert render(parse(text)) == text
            a.out.write_text(text, encoding="utf-8")
        else:
            kept = prune(a.store, parse(a.live.read_text(encoding="utf-8")), a.dry_run)
            print("lake_live: kept {} mappings and {} files; {} {} and {}".format(*kept[:2], "would drop" if a.dry_run else "dropped", *kept[2:]))
    except (Refused, OSError) as e:
        print(f"lake_live: refused, nothing changed: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
