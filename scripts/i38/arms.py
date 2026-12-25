#!/usr/bin/env python3
"""Step I38: the two ways to a pruned store, side by side, and their comparison by content.

Arm "a" is today's: `lake build --wfail -o LIST`, then prune-lake-cache.py. Arm "b" is the candidate: `lake build --wfail`,
then lake_live.py. Each has a tree and a store of its own; stores are copied, never linked. A run is one CI build job: an
empty build directory, the build (raced against an early store if one is given), and only if it is green the pruning.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal

SCRIPTS: Final = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS))
import lake_live  # noqa: E402
ArmName = Literal["a", "b"]
ARMS: Final[tuple[ArmName, ArmName]] = ("a", "b")


def environment(store: Path) -> dict[str, str]:
    """The caller's, with this store as Lake's only one."""
    clean = {k: v for k, v in os.environ.items() if not k.startswith("LAKE")}
    return {**clean, "LAKE_CACHE_DIR": str(store), "LAKE_ARTIFACT_CACHE": "true", "LEAN_ABORT_ON_PANIC": "1"}


@dataclass(frozen=True)
class Outcome:
    status: int
    built: tuple[str, ...]              # the targets compiled, in order
    seconds: Mapping[str, float]        # build, collect, prune
    list_bytes: int
    text: str                           # the build's output

    @property
    def green(self) -> bool:
        return self.status == 0


def built(text: str) -> tuple[str, ...]:
    return tuple(line.split("] Built ", 1)[1].split(" (")[0].strip() for line in text.splitlines() if "] Built " in line)


def run(arm: ArmName, tree: Path, store: Path, work: Path, early: Path | None = None,
        during: Callable[[], None] | None = None, extra: tuple[str, ...] = ()) -> Outcome:
    """One build job on `store`, which it leaves pruned if it is green and as the build left it if not. `work` is the arm's
    own directory for lists. `early`: the directory in which an early store may appear as `store`."""
    outputs, listed, token = tree / ".lake" / "build", work / "list", work / "token"
    assert not outputs.exists(), "a build job begins with a fresh checkout"
    listed.unlink(missing_ok=True)
    command = ["lake", "build", "--wfail", *extra]
    if arm == "a":
        command += ["-o", str(listed)]
    else:
        lake_live.begin(token, outputs)
    if early is not None:
        command = [sys.executable, str(SCRIPTS / "early_build.py"), "race", "--early", str(early), "--store", str(store), "--", *command]
    began = time.monotonic()
    process = subprocess.Popen(command, cwd=tree, env=environment(store), text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if during is not None:
        during()
    text, _ = process.communicate()
    seconds = {"build": time.monotonic() - began}
    if process.returncode == 0:
        began = time.monotonic()
        if arm == "b":
            listed.write_text(lake_live.render(lake_live.collect(token, outputs, process.returncode)), encoding="utf-8")
        seconds["collect"] = time.monotonic() - began
        began = time.monotonic()
        if arm == "a":
            subprocess.run([sys.executable, str(SCRIPTS / "prune-lake-cache.py"), str(store), str(listed)], check=True, stdout=subprocess.DEVNULL)
        else:
            lake_live.prune(store, lake_live.parse(listed.read_text(encoding="utf-8")))
        seconds["prune"] = time.monotonic() - began
    return Outcome(process.returncode, built(text), seconds, listed.stat().st_size if listed.exists() else 0, text)


# ---------------------------------------------------------------------------------------------------------------

def fresh_copy(store: Path, to: Path) -> Path:
    """A copy whose files share nothing with the original."""
    shutil.rmtree(to, ignore_errors=True)
    shutil.copytree(store, to)
    assert all(p.stat().st_nlink == 1 for p in to.rglob("*") if p.is_file())
    return to


def digests(store: Path) -> dict[str, str]:
    """Every path of the store with the SHA-256 of its content."""
    return {str(p.relative_to(store)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(store.rglob("*")) if p.is_file()}


@dataclass(frozen=True)
class Difference:
    keys: tuple[str, ...]               # inputs that one store alone has a record for
    records: tuple[str, ...]            # inputs with other records
    files: tuple[str, ...]              # artifacts that one store alone has
    contents: tuple[str, ...]           # artifacts of one name with other contents

    @property
    def none(self) -> bool:
        return not (self.keys or self.records or self.files or self.contents)


def compare(a: Path, b: Path) -> Difference:
    da, db = digests(a), digests(b)
    alone, other = da.keys() ^ db.keys(), {p for p in da.keys() & db.keys() if da[p] != db[p]}

    def split(paths: set[str], records: bool) -> tuple[str, ...]:
        return tuple(sorted(p for p in paths if p.startswith("outputs/") == records))
    return Difference(split(alone, True), split(other, True), split(alone, False), split(other, False))


def consume(tree: Path, store: Path) -> tuple[int, str]:
    """A clean consumer: `lake build --no-build --wfail` in a fresh build directory, with no network and this store alone. Lake
    exits with 3 if it would have to build. The tree must hold no .lake."""
    assert not (tree / ".lake").exists()
    before = digests(store)
    r = subprocess.run(["unshare", "--map-root-user", "--net", "lake", "build", "--no-build", "--wfail"], cwd=tree, env=environment(store),
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode == 0:
        assert digests(store) == before, "a consumer changed the store"
    return r.returncode, r.stdout


def records(store: Path) -> dict[str, lake_live.Json]:
    return {p.stem: json.loads(p.read_text(encoding="utf-8")) for p in store.glob("outputs/*/*.json")}
