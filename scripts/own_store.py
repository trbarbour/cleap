#!/usr/bin/env python3
"""What a pull request's own store holds: only the files that its base's store lacks (step I46, doc/trace/I46.md;
doc/CHECKS.md CB1).

A build store is a directory of files named by content or by the hash of a module's inputs. The whole of it is about 1 GB
and GitHub keeps 10 GB of caches for a repository, so ten pull requests that each saved the whole pushed `main`'s store
out, and `main` compiled everything again. A pull request now saves its difference to the store it started from.

Usage, in ci.yml's job `build`, around a build on STORE:
    scripts/own_store.py lay  OWN STORE LIST    before it: lists the base's STORE in LIST, then adds OWN's files to STORE
    scripts/own_store.py take STORE LIST OWN    after the prune: makes OWN the files of STORE that aren't in LIST
    scripts/own_store.py --self-test

`lay` never replaces a file of the base: a name stands for one content, and if two files differ the base's stays, because it
comes from a green run that has landed. `take` compares names only and starts OWN afresh. A missing OWN is an empty one.
"""
from __future__ import annotations

import os
import shutil
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Moved:
    files: int
    bytes: int


def names(store: Path) -> frozenset[str]:
    """The files of a store, as paths relative to it. Links and other things have no place in one."""
    found: set[str] = set()
    for p in store.rglob("*"):
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            raise ValueError(f"{p} is neither a plain file nor a directory")
        if p.is_file():
            found.add(p.relative_to(store).as_posix())
    return frozenset(found)


def copy(which: frozenset[str], source: Path, target: Path) -> Moved:
    """Copies the named files, with their times. None of them may be in the target already."""
    size = 0
    for name in sorted(which):
        to = target / name
        assert not to.exists(), f"{to} would be replaced"
        to.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source / name, to)
        size += to.stat().st_size
    return Moved(len(which), size)


def lay(own: Path, store: Path, listing: Path) -> Moved:
    store.mkdir(parents=True, exist_ok=True)
    base = names(store)
    if any("\n" in name for name in base):
        raise ValueError("a file name with a line break can't be listed")
    listing.write_text("".join(f"{name}\n" for name in sorted(base)), encoding="utf-8")
    added = copy(names(own) - base, own, store) if own.is_dir() else Moved(0, 0)
    assert base <= names(store), "a file of the base's store is gone"
    return added


def take(store: Path, listing: Path, own: Path) -> Moved:
    base = frozenset(listing.read_text(encoding="utf-8").splitlines())
    if own.exists():
        shutil.rmtree(own)
    own.mkdir(parents=True)
    taken = copy(names(store) - base, store, own)
    assert names(store) <= names(own) | base, "the base's store and the own one don't make up the build's store"
    return taken


def self_test() -> None:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        store, own, listing = root / "store", root / "own", root / "list"

        def write(at: Path, files: dict[str, str]) -> None:
            for name, text in files.items():
                (at / name).parent.mkdir(parents=True, exist_ok=True)
                (at / name).write_text(text)

        # The first run: nothing of its own yet. The build adds two files and the prune takes one of the base's away.
        write(store, {"artifacts/a.olean": "a", "outputs/x/1.json": "1"})
        assert lay(own, store, listing) == Moved(0, 0)
        write(store, {"artifacts/b.olean": "bb", "outputs/x/2.json": "2"})
        (store / "artifacts/a.olean").unlink()
        assert take(store, listing, own) == Moved(2, 3)
        assert names(own) == {"artifacts/b.olean", "outputs/x/2.json"}

        # The second run, on a newer base that has one of the two files with another content: the base's stays.
        shutil.rmtree(store)
        write(store, {"artifacts/c.olean": "c", "outputs/x/2.json": "base"})
        assert lay(own, store, listing) == Moved(1, 2)
        assert (store / "outputs/x/2.json").read_text() == "base"
        # What the own store brought counts as own again, though this run didn't build it.
        assert take(store, listing, own) == Moved(1, 2) and names(own) == {"artifacts/b.olean"}

        # Without any base the own store is the whole one, and a run that adds nothing leaves an empty one.
        shutil.rmtree(store)
        assert lay(own, store, listing) == Moved(1, 2) and listing.read_text() == ""
        assert take(store, listing, own) == Moved(1, 2)
        lay(root / "missing", store, listing)
        assert take(store, listing, own) == Moved(0, 0) and own.is_dir()

        os.symlink("a", store / "link")
        try:
            names(store)
        except ValueError:
            pass
        else:
            raise AssertionError("a link in a store was accepted")
    print("own_store: self-test passed")


def main(args: list[str]) -> int:
    if args == ["--self-test"]:
        self_test()
    elif len(args) == 4 and args[0] in ("lay", "take"):
        first, second, third = (Path(a).expanduser() for a in args[1:])
        moved = (lay if args[0] == "lay" else take)(first, second, third)
        print(f"own_store: {args[0]}: {moved.files} files, {moved.bytes / 1e6:.1f} MB")
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
