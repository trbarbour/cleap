#!/usr/bin/env python3
"""Step I29: would a refresh of this change leave a generated list wrong? **Read-only, offline, and no substitute for CI.**

Merges `BASE` into `HEAD` as GitHub would, in a scratch object store and a scratch directory, and asks the merged tree's own
tools whether its generated lists are what they would write: `lake exe inventory` and `scripts/gen-e3-company.py`. Then it
lets them write, there, and says what is left. Usage, in a clone that has the commits:

    scripts/i29/preflight.py [--text] [--json] [--cache DIR] BASE HEAD

    --text    the textual merge alone: no Lean, about a third of a second, and it misses what a head has wrong by itself
    --cache   keeps the built inventory programs, by the hash of what they are built from

It writes nothing to the repository, neither to a worktree nor to its objects, and never fetches or pushes. It runs programs
of the merged tree, without the caller's credentials, so use it for branches of this repository only.

    exit 0    CLEAN     nothing to repair in the lists that it knows
    exit 1    REWRITE   the tools repair everything
              JOIN      hand-written lists conflict, both sides only add, and a trial that keeps both sides passes
              PERSON    anything else: somebody must look
    exit 2    UNKNOWN   an input was unavailable (a commit, Lean), `BASE` moved meanwhile, or this program failed. Not a mismatch, and not clean

doc/reports/REPORT-I29.md says what was measured and what this misses.
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import traceback
from collections import Counter
from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal

sys.dont_write_bytecode = True      # the checkout that this runs from is somebody's worktree too
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import integrate       # noqa: E402
import lean_header     # noqa: E402

E3: Final = frozenset({"Cleap/Bridge/E3CompanyV5.lean", "Cleap/Bridge/E3CompanyV7.lean"})     # what gen-e3-company.py writes
E3_TOOL: Final = "scripts/gen-e3-company.py"
# What the inventory program may write, for the textual check, which can't ask it. A test holds this to the program's own list.
INVENTORY_WRITES: Final = frozenset({"Audit/InventoryExamples.lean", "Cleap/Bridge/AuditAllImports.lean", "Cleap/Bridge/E5Fixtures.lean"})
# The hand-written lists that the tools check. Only here can a trial that keeps both sides show anything.
HAND_LISTS: Final = frozenset({"Audit/Inventory.lean", "Audit/Library.lean", "CleapTests.lean"})
# In git until step I43, by which the build writes these three; a later program lists none. This one is read from the base when
# the program is built: the program says that it reads its examples from the entry files and never from here.
COMPILED_LIST: Final = "Audit/InventoryExamples.lean"
BUILD_FILES: Final = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
LISTS_PACKAGE: Final = "lists/lakefile.lean"     # since step I43
MATERIAL: Final = ("*.lean", "Audit", "scripts/*.py", *BUILD_FILES)      # what the two tools read
LIMIT_S: Final = 600


class Unavailable(Exception):
    """An input or a tool that isn't here. It says nothing about the change."""


# ---------------------------------------------------------------------------------------------------------------
# The verdict, from facts (pure).

Kind = Literal["CLEAN", "REWRITE", "JOIN", "PERSON", "UNKNOWN"]
EXIT: Final[Mapping[Kind, int]] = {"CLEAN": 0, "REWRITE": 1, "JOIN": 1, "PERSON": 1, "UNKNOWN": 2}


@dataclass(frozen=True)
class Edit:
    """What the tools change in one file of the merged tree."""
    path: str
    added: int
    removed: int
    order_only: bool       # the same lines in another order
    blob: str              # git's name for the text that they write


@dataclass(frozen=True)
class Tools:
    before: tuple[str, ...]            # what the tools say of the tree as merged
    edits: tuple[Edit, ...]            # what they then write
    after: tuple[str, ...]             # what they say once they have written
    inventory_writes: frozenset[str]   # the files whose rewriting keeps the review (rule 5 of doc/CHECKS.md)


@dataclass(frozen=True)
class Facts:
    conflicted: frozenset[str]         # in GitHub's merge
    additive: frozenset[str]           # of these, the hand-written lists where both sides only add lines
    left: frozenset[str]               # still conflicted when the lines of both sides are kept
    tools: Tools | str | None          # a string: why they couldn't be asked; None: not asked (--text)


@dataclass(frozen=True)
class Verdict:
    kind: Kind
    why: tuple[str, ...]
    repair: str                        # who does what, and whether the review stays


def judge(f: Facts) -> Verdict:
    assert f.additive <= f.conflicted & HAND_LISTS and f.left <= f.conflicted
    inventory = f.tools.inventory_writes if isinstance(f.tools, Tools) else INVENTORY_WRITES
    written = inventory | E3
    hand = f.conflicted - written
    why = [f"conflict in {p}" + ("" if p in written else ", where both sides only add" if p in f.additive else ", an edit" if p in HAND_LISTS else ", where no tool can check a join") for p in sorted(f.conflicted)]
    if isinstance(f.tools, Tools):
        why += list(f.tools.before)
    if hand - f.additive or f.left:
        return Verdict("PERSON", tuple(why), "a person resolves the conflict; new review")
    if isinstance(f.tools, str):
        return Verdict("UNKNOWN", (f.tools, *why), "run again where the input is available")
    if f.tools is None:
        if hand:
            return Verdict("JOIN", tuple(why), "a person joins the lists, then the tools write theirs; new review")
        if f.conflicted:
            return Verdict("REWRITE", tuple(why), "the tools write their files")
        return Verdict("CLEAN", (), "none seen in the text; the lists weren't generated")
    if f.tools.after:
        return Verdict("PERSON", (*why, *(f"left after the tools wrote: {m}" for m in f.tools.after)), "a person repairs what the tools can't; new review")
    if hand:
        return Verdict("JOIN", tuple(why), "a person joins the lists, then the tools write theirs; new review")
    touched = f.conflicted | {e.path for e in f.tools.edits}
    if touched:
        kept = touched <= f.tools.inventory_writes
        return Verdict("REWRITE", tuple(why), "the tools write their files; " + ("the review stays (rule 5)" if kept else "new review, since the company modules aren't the inventory's"))
    assert not f.tools.before, "a complaint that went away though nothing was written"
    return Verdict("CLEAN", (), "none")


# ---------------------------------------------------------------------------------------------------------------
# The repository, read only.

def quiet_env(home: str) -> dict[str, str]:
    """The environment of the tools: no token, no configuration of the caller."""
    return {"PATH": os.environ.get("PATH", os.defpath), "HOME": home, "LANG": "C.UTF-8", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_TERMINAL_PROMPT": "0", "PYTHONDONTWRITEBYTECODE": "1"}


@dataclass(frozen=True)
class Repo:
    """A clone, whose objects are read and to which none are added: what git must write goes to `scratch`."""
    path: str
    scratch: str
    objects: str

    @staticmethod
    def open(path: str, scratch: str) -> Repo:
        r = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-path", "objects"], cwd=path, capture_output=True, text=True, check=False)
        if r.returncode != 0:
            raise Unavailable(f"{path} is no git repository")
        os.makedirs(os.path.join(scratch, "objects"), exist_ok=True)
        return Repo(path, scratch, r.stdout.strip())

    def run(self, *args: str, text: str | None = None, ok: tuple[int, ...] = (0,)) -> subprocess.CompletedProcess[bytes]:
        env = {**quiet_env(self.scratch), "GIT_OBJECT_DIRECTORY": os.path.join(self.scratch, "objects"), "GIT_ALTERNATE_OBJECT_DIRECTORIES": self.objects,
               "GIT_NO_LAZY_FETCH": "1", "GIT_OPTIONAL_LOCKS": "0"}
        r = subprocess.run(["git", *args], cwd=self.path, env=env, input=None if text is None else text.encode(), capture_output=True, check=False)
        if r.returncode not in ok:
            raise Unavailable(f"git {args[0]}: {r.stderr.decode(errors='replace').strip()[:300]}")
        return r

    def out(self, *args: str, text: str | None = None) -> str:
        return self.run(*args, text=text).stdout.decode().strip()

    def commit(self, rev: str) -> str:
        r = self.run("rev-parse", "--verify", "--quiet", "--end-of-options", f"{rev}^{{commit}}", ok=(0, 1, 128))
        sha = r.stdout.decode().strip()
        if r.returncode != 0 or not sha:
            raise Unavailable(f"the commit {rev} isn't in this clone; fetch it first")
        return sha

    def merge(self, base: str, head: str, union: frozenset[str] = frozenset()) -> tuple[str, frozenset[str]]:
        """The merged tree and the conflicted paths, as GitHub merges (no attributes); in `union` the lines of both sides
        are kept instead."""
        attributes = integrate.EMPTY_TREE
        if union:
            blob = self.out("hash-object", "-w", "--stdin", text="".join(f'"{p}" merge=union\n' for p in sorted(union)))
            attributes = self.out("mktree", text=f"100644 blob {blob}\t.gitattributes\n")
        r = self.run("--attr-source", attributes, "merge-tree", "--write-tree", "--name-only", "--no-messages", "-z", head, base, ok=(0, 1))
        tree, *paths = [x for x in r.stdout.decode().split("\0") if x]
        assert (r.returncode == 1) == bool(paths)
        return tree, frozenset(paths)

    def changed(self, a: str, b: str) -> dict[str, tuple[int, int]]:
        """Each path that differs, with its lines added and removed (a binary file: removed 1, so it is never additive)."""
        out: dict[str, tuple[int, int]] = {}
        for l in self.run("diff", "--no-renames", "--numstat", "-z", a, b).stdout.decode().split("\0"):
            if l:
                add, rem, path = l.split("\t", 2)
                out[path] = (0, 1) if add == "-" else (int(add), int(rem))
        return out

    def owners(self, since: str, base: str, path: str) -> tuple[str, ...]:
        """The landings on `base` since `since` that touched the path, newest first."""
        log = self.out("log", "--first-parent", "--format=%h %s", f"{since}..{base}", "--", path)
        return tuple(m.group(0) if (m := re.search(r"#\d+", l)) else l.split(" ", 1)[0] for l in log.splitlines())

    def files(self, tree: str) -> dict[str, str]:
        """path → blob."""
        out = self.run("ls-tree", "-r", "-z", tree).stdout.decode().split("\0")
        return {l.split("\t", 1)[1]: l.split()[2] for l in out if l}

    def extract(self, tree: str, to: str, *paths: str) -> None:
        with tarfile.open(fileobj=io.BytesIO(self.run("archive", "--format=tar", tree, "--", *paths).stdout)) as t:
            t.extractall(to, filter="data")

    def text(self, tree: str, path: str) -> str:
        return self.run("show", f"{tree}:{path}").stdout.decode(errors="replace")


# ---------------------------------------------------------------------------------------------------------------
# The tools of the merged tree.

def closure(repo: Repo, tree: str, base: str) -> dict[str, str]:
    """The modules of the project that the inventory program is made of: path → blob. The compiled list is the base's."""
    files = repo.files(tree)
    out: dict[str, str] = {}
    todo = ["Audit/InventoryMain.lean"]
    while todo:
        p = todo.pop()
        if p in out:
            continue
        if p not in files:
            raise (Unavailable if tree == base else Broken)(f"the tree has no {p}")
        out[p] = files[p]
        try:
            header = lean_header.parse(repo.text(base if p == COMPILED_LIST else tree, p))
        except lean_header.HeaderError as e:
            if tree == base:
                raise Unavailable(f"the base's own {p} has a header that can't be read: {e}") from e
            closure(repo, base, base)            # raises Unavailable if the fault isn't the merge's
            raise Broken(f"{p} has a header that can't be read once merged: {e}") from e
        todo += [q for m in header.modules() if (q := m.replace(".", "/") + ".lean") in files]
    return out


def lean_env(tree: str) -> dict[str, str]:
    """The environment of `lean` and `lake` for the tree's toolchain. Elan's own `lean` finds its toolchains through the caller's
    HOME and downloads what is missing, so it is never run: an installed toolchain is looked up where elan keeps it."""
    name = Path(tree, "lean-toolchain").read_text().strip()
    env = {**quiet_env(tree), "LAKE_NO_CACHE": "1"}
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    installed = home / "toolchains" / name.replace("/", "--").replace(":", "---") / "bin"
    if (installed / "lean").exists():
        env["PATH"] = f"{installed}{os.pathsep}{env['PATH']}"
    found = shutil.which("lean", path=env["PATH"])
    if found is None or shutil.which("lake", path=env["PATH"]) is None:
        raise Unavailable(f"no `lean` and `lake` for {name} on the PATH: the lists weren't generated")
    if Path(found).with_name("elan").exists():
        raise Unavailable(f"elan has no {name} installed, and this check downloads nothing: the lists weren't generated")
    said = in_time(["lean", "--version"], tree, env)
    if f"version {name.rsplit(':v', 1)[-1]}," not in said.stdout:
        raise Unavailable(f"{name} isn't here: {(said.stdout or said.stderr).strip()[:120]}")
    return env


def in_time(command: list[str], tree: str, env: Mapping[str, str]) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(command, cwd=tree, env=env, capture_output=True, text=True, check=False, timeout=LIMIT_S)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Unavailable(f"{command[0]}: {e}") from e


class Broken(Exception):
    """The merged tree's program doesn't compile, though the base's does."""


BUILDING: Final = threading.RLock()      # so that preflights side by side don't build one program twice


def program(repo: Repo, tree: str, base: str, cache: str) -> str:
    """The merged tree's own `inventory`, since its hand lists are compiled into it. Built apart from the tree, with the
    generated list of the base in place of the merged one, which may not even parse."""
    parts, texts = closure(repo, tree, base), repo.files(tree)
    named = {p: b for p, b in parts.items() if p != COMPILED_LIST} | {p: texts[p] for p in (*BUILD_FILES, LISTS_PACKAGE) if p in texts}
    key = hashlib.sha256(json.dumps(sorted(named.items())).encode()).hexdigest()[:24]
    cache = os.path.abspath(cache)       # the program is run from another directory
    kept = os.path.join(cache, f"inventory-{key}")
    with BUILDING:
        if not os.path.exists(kept):
            build(repo, tree, base, named, kept, cache)
    return kept


def build(repo: Repo, tree: str, base: str, named: Mapping[str, str], kept: str, cache: str) -> None:
    with tempfile.TemporaryDirectory(prefix="i29-build-", dir=repo.scratch) as d:
        repo.extract(tree, d, *named)
        if COMPILED_LIST in repo.files(base):
            Path(d, COMPILED_LIST).write_text(repo.text(base, COMPILED_LIST))
        r = in_time(["lake", "build", "inventory"], d, lean_env(d))
        if r.returncode != 0:
            said = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l]
            if tree != base:
                program(repo, base, base, cache)      # raises Unavailable if the fault isn't the merge's
                raise Broken(f"the inventory's hand-written lists don't compile once merged: {said[0][:300] if said else r.returncode}")
            raise Unavailable(f"the inventory program of the base doesn't build here: {said[:1]}")
        os.makedirs(cache, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as t:
            t.write(Path(d, ".lake/build/bin/inventory").read_bytes())
        os.chmod(t.name, 0o755)
        os.replace(t.name, kept)


def run_tool(tree: str, *command: str) -> tuple[int, tuple[str, ...]]:
    r = in_time([*command], tree, quiet_env(tree))
    return r.returncode, tuple((r.stdout + r.stderr).replace(tree + "/scripts/../", "").replace(tree + "/", "").splitlines())


def complaints(tree: str, exe: str) -> tuple[str, ...]:
    """What the inventory, the company check and the duplicate check say of the tree; () when it conforms."""
    out: list[str] = []
    for command, name in (((exe, "."), "inventory"), ((sys.executable, E3_TOOL, "--check"), "check-e3-company")):
        code, said = run_tool(tree, *command)
        if code == 0:
            continue
        # Both tools are pure functions of the tree. So one that ran and failed, in words or by an exception, speaks of the tree.
        if code not in (1, 2) or not said:
            raise Unavailable(f"{name}: exit {code}: {said[-1][:300] if said else 'no output'}")
        out += [l for l in said if l.startswith(name + ":")] or [f"{name}: stopped: {said[-1][:300]}"]
    try:
        listed = lean_header.parse(Path(tree, "CleapTests.lean").read_text(errors="replace")).modules()       # no tool looks for a module imported twice
    except (lean_header.HeaderError, FileNotFoundError):
        assert out, "the company check reads this file too"
        listed = []
    twice = sorted(m for m, n in Counter(listed).items() if n > 1)
    return (*out, *(f"CleapTests.lean imports {m} twice" for m in twice))


def blob_of(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def snapshot(tree: str) -> dict[str, bytes]:
    """Bytes, since the inventory compares them: a line's ending is part of it."""
    return {str(p.relative_to(tree)): p.read_bytes() for p in Path(tree).rglob("*.lean")}


def ask_tools(repo: Repo, tree: str, base: str, cache: str) -> Tools:
    exe = program(repo, tree, base, cache)
    with tempfile.TemporaryDirectory(prefix="i29-tree-", dir=repo.scratch) as d:
        repo.extract(tree, d, *MATERIAL)
        _, listed = run_tool(d, exe, "--list-generated")
        before = complaints(d, exe)
        if not before:
            return Tools((), (), (), frozenset(listed))      # each tool checks for equality with what it would write
        old = snapshot(d)
        # The company modules first: they are made from hand-written files alone, and the inventory lists them only if they exist.
        run_tool(d, sys.executable, E3_TOOL)
        if listed:
            run_tool(d, exe, "--write", ".")        # its exit says again what `after` will say
        new, after = snapshot(d), complaints(d, exe)
    assert old.keys() <= new.keys(), "a tool removed a module"
    edits = []
    for p in sorted(new):
        if old.get(p) != new[p]:                    # a generated module that the merge lacks is all additions
            a, b = Counter(old.get(p, b"").splitlines(True)), Counter(new[p].splitlines(True))
            edits.append(Edit(p, (b - a).total(), (a - b).total(), a == b, blob_of(new[p])))
    writes = frozenset(listed)
    assert {e.path for e in edits} <= writes | E3, "a tool wrote another file"
    return Tools(before, tuple(edits), after, writes)


# ---------------------------------------------------------------------------------------------------------------
# One preflight.

@dataclass(frozen=True)
class Affected:
    path: str
    ours: tuple[int, int]              # lines added and removed by the change, since the common ancestor
    theirs: tuple[int, int]            # and by `main`
    owners: tuple[str, ...]            # the landings that did it
    trial: str | None                  # git's name for the file as the trial leaves it; None: there is none


@dataclass(frozen=True)
class Report:
    """No time in it: the same commits give the same report."""
    base: str
    head: str
    since: str                         # the common ancestor
    facts: Facts
    verdict: Verdict
    affected: tuple[Affected, ...]

    def commands(self) -> tuple[str, ...]:
        merge = f"git --attr-source {integrate.EMPTY_TREE} merge-tree --write-tree --name-only {self.head} {self.base}"
        if self.verdict.kind == "CLEAN":
            return (merge,)
        writes = not isinstance(self.facts.tools, Tools) or self.facts.tools.inventory_writes      # none since step I43
        return (merge, "# in a scratch clone, on the head:", f"git checkout -q --detach {self.head} && git merge --no-ff {self.base}",
                "python3 scripts/gen-e3-company.py" + (" && lake exe inventory --write" if writes else ""), "lake exe inventory && python3 scripts/gen-e3-company.py --check")


def preflight(path: str, base_ref: str, head_ref: str, *, text_only: bool = False, cache: str | None = None) -> Report:
    with tempfile.TemporaryDirectory(prefix="i29-") as scratch:
        repo = Repo.open(path, scratch)
        base, head = repo.commit(base_ref), repo.commit(head_ref)
        since = repo.out("merge-base", base, head)
        if since == head:
            raise Unavailable(f"{head[:10]} is in the base already: a stale head, nothing to refresh")
        tree, conflicted = repo.merge(base, head)
        ours, theirs = repo.changed(since, head), repo.changed(since, base)
        additive = frozenset(p for p in conflicted & HAND_LISTS if p in ours and p in theirs and ours[p][1] == theirs[p][1] == 0)
        left: frozenset[str] = frozenset()
        written = INVENTORY_WRITES | E3
        if conflicted:
            tree, left = repo.merge(base, head, conflicted & (additive | written))
        tools: Tools | str | None = None
        if not text_only and not left:
            try:
                tools = ask_tools(repo, tree, base, cache or os.path.join(scratch, "cache"))
            except Unavailable as e:
                tools = str(e)
            except Broken as e:
                tools = Tools((str(e),), (), (str(e),), INVENTORY_WRITES)
        facts = Facts(conflicted, additive, left, tools)
        paths = conflicted | ({e.path for e in tools.edits} if isinstance(tools, Tools) else set())
        merged = {p: b for p, b in repo.files(tree).items() if p in paths - left}
        trial = {**merged, **{e.path: e.blob for e in tools.edits}} if isinstance(tools, Tools) else {}
        report = Report(base, head, since, facts, judge(facts), tuple(
            Affected(p, ours.get(p, (0, 0)), theirs.get(p, (0, 0)), repo.owners(since, base, p), trial.get(p)) for p in sorted(paths)))
        if repo.commit(base_ref) != base or repo.commit(head_ref) != head:
            raise Unavailable("BASE or HEAD moved meanwhile: the answer is about another pair")
        return report


def render(r: Report) -> str:
    out = [f"{r.verdict.kind}: {r.head[:10]} onto {r.base[:10]}", f"repair: {r.verdict.repair}"]
    out += [f"  - {w}" for w in r.verdict.why]
    for a in r.affected:
        edit = next((e for e in r.facts.tools.edits if e.path == a.path), None) if isinstance(r.facts.tools, Tools) else None
        what = "" if edit is None else "; the tools change the order alone" if edit.order_only else f"; the tools add {edit.added} and remove {edit.removed}"
        out.append(f"  {a.path}: the change +{a.ours[0]} -{a.ours[1]}, main +{a.theirs[0]} -{a.theirs[1]} by {', '.join(a.owners) or 'nobody'}{what}")
    return "\n".join([*out, "to repeat:", *(f"  {c}" for c in r.commands()), "This is no CI run: nothing but the lists was looked at, and no Lean of the change was compiled."])


def plain(x: object) -> object:
    if dataclasses.is_dataclass(x) and not isinstance(x, type):
        return {f.name: plain(getattr(x, f.name)) for f in dataclasses.fields(x)}
    if isinstance(x, frozenset):
        return sorted(x)
    return [plain(y) for y in x] if isinstance(x, tuple) else x


@contextmanager
def clock(what: str) -> Iterator[None]:
    t = time.perf_counter()
    yield
    print(f"{what}: {time.perf_counter() - t:.2f} s", file=sys.stderr)


def main() -> int:
    a = argparse.ArgumentParser(description=(__doc__ or "").split("\n", 1)[0])
    a.add_argument("base")
    a.add_argument("head")
    a.add_argument("--text", action="store_true")
    a.add_argument("--json", action="store_true")
    a.add_argument("--cache")
    a.add_argument("--repo", default=".")
    o = a.parse_args()
    try:
        with clock("preflight"):
            r = preflight(o.repo, o.base, o.head, text_only=o.text, cache=o.cache)
    except Unavailable as e:
        print(json.dumps({"verdict": {"kind": "UNKNOWN", "why": [str(e)]}}) if o.json else f"UNKNOWN: {e}")
        return EXIT["UNKNOWN"]
    except Exception as e:      # Python's own exit for it is 1, which says here that something needs a repair
        traceback.print_exc()
        said = f"a fault of this program: {type(e).__name__}: {e}"
        print(json.dumps({"verdict": {"kind": "UNKNOWN", "why": [said]}}) if o.json else f"UNKNOWN: {said}")
        return EXIT["UNKNOWN"]
    print(json.dumps(plain(r), indent=1) if o.json else render(r))
    return EXIT[r.verdict.kind]


if __name__ == "__main__":
    sys.exit(main())
