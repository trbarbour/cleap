#!/usr/bin/env python3
"""What each CI job builds (step I11.3, doc/TASK-I11.md K4; doc/CHECKS.md, column "Where").

The default targets of `lakefile.toml` are built in two places: the `build` job builds all of them except the modules
of `LATE`, and the `audit` job, which starts from the build job's store, builds the rest by an ordinary `lake build`.
A module belongs in `LATE` when nothing imports it and it takes long after everything else has finished: a landing
waits for the build job, but the audit job ends minutes before the self-tests do. A local `lake build` still
builds everything.

Lake can't subtract a module from a library's targets, so a library with a late module is given to the build job as
its other modules, one `+Module` target each, read from the library's directory.

Usage:
    scripts/ci-targets.py build          the build job's targets, on one line
    scripts/ci-targets.py late           the late modules, on one line
    scripts/ci-targets.py built LOG      check the audit job's `lake build` log: it built each late module and no other
    scripts/ci-targets.py stand-in       compile a stand-in for each late module (below)
    scripts/ci-targets.py --self-test

`stand-in` is for the self-test jobs, which run beside the audit job. The audit executables load every module of the
inventory, late ones included, so their fixtures' runs need the compiled file to exist; what they test is on the
fixtures. The stand-in is the module with its imports alone. It is refused where the module is compiled already,
and nothing that a self-test job builds is stored. The real module is loaded by the audit job, which builds it.
`--self-test` holds the files to this (step I12.5, L12): the stand-in's imports are the module's, no job with a stand-in
publishes or caches anything, and no check self-test reads a late module or runs the comparison that it holds.

Exit 1, with a message, when a late module does not exist, is imported by another module, or belongs to no default
library whose modules are known, and when `built` finds a late module missing or another module compiled.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path
from typing import Final

LATE: Final[tuple[str, ...]] = ("Cleap.Bridge.AuditEqual",)

IMPORT: Final = re.compile(r"^(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", re.M)
BUILT: Final = re.compile(r"^\S+ \[\d+/\d+\] Built (\S+?)(?::\S+)?(?: \(.*\))?$", re.M)


class TargetError(RuntimeError):
    pass


def module_path(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def modules_under(root: Path, prefix: str) -> list[str]:
    """The modules `prefix.+` names: every Lean file strictly below the directory of `prefix`."""
    base = root / Path(*prefix.split("."))
    return sorted(".".join(p.relative_to(root).with_suffix("").parts) for p in base.rglob("*.lean"))


def build_targets(root: Path, late: tuple[str, ...]) -> list[str]:
    """The default targets, each library that holds a late module replaced by its other modules."""
    config = tomllib.loads((root / "lakefile.toml").read_text())
    globs: dict[str, list[str]] = {lib["name"]: lib.get("globs", []) for lib in config["lean_lib"]}
    left = set(late)
    out: list[str] = []
    for target in config["defaultTargets"]:
        mods = {m for g in globs.get(target, []) if g.endswith(".+") for m in modules_under(root, g[:-2])}
        here = mods & set(late)
        if not here:
            out.append(target)
            continue
        if not all(g.endswith(".+") for g in globs[target]):
            raise TargetError(f"library {target} has a late module and a glob that is not `<name>.+`")
        out.extend(f"+{m}" for m in sorted(mods - here))
        left -= here
    if left:
        raise TargetError(f"not a module of a default library given by a glob: {', '.join(sorted(left))}")
    # A late module that another one imports would be compiled by the build job all the same.
    for f in sorted(root.rglob("*.lean")):
        if ".lake" in f.relative_to(root).parts:
            continue
        for m in IMPORT.findall(f.read_text(encoding="utf-8")):
            if m in late:
                raise TargetError(f"{f.relative_to(root)} imports the late module {m}")
    return out


def built_fault(log: str, late: tuple[str, ...]) -> str | None:
    """What is wrong with the audit job's build, from its log; None when it built the late modules and no other."""
    built = set(BUILT.findall(log))
    missing, extra = sorted(set(late) - built), sorted(built - set(late))
    if missing:
        return f"not built by this job: {', '.join(missing)}"
    if extra:
        return f"compiled here, though the build job's store should have held them: {', '.join(extra)}"
    return None


def without_comments(source: str) -> str:
    """The text outside Lean's comments: block comments nest, and hold line comments as plain text."""
    out: list[str] = []
    depth = at = 0
    while at < len(source):
        two = source[at:at + 2]
        if two == "/-" or (two == "-/" and depth > 0):
            depth += 1 if two == "/-" else -1
            out.append(" ")
            at += 2
        elif depth == 0 and two == "--":
            end = source.find("\n", at)
            at = len(source) if end < 0 else end
        else:
            out.append(source[at] if depth == 0 else " ")
            at += 1
    return "".join(out)


def header_imports(source: str) -> list[str]:
    """The import commands of a module as Lean reads them: at its head, outside comments, up to the first other command.
    `IMPORT` finds them by line; the self-test holds the two together."""
    out: list[str] = []
    words = without_comments(source).split()
    while words and words[0] in ("module", "prelude"):
        words.pop(0)
    while words:
        command: list[str] = []
        while words and words[0] in ("public", "private", "meta", "import", "all"):
            command.append(words.pop(0))
        if "import" not in command or not words:
            break
        out.append(" ".join([*command, words.pop(0)]))
    return out


PUBLISHES: Final = re.compile(r"upload-artifact|actions/cache@|actions/cache/save|use-github-cache:\s*[\"']?true|gh release|git push")
COMPARISON: Final = re.compile(r"#audit_(?:struct|check2)_equal")


def jobs_of(workflow: str) -> dict[str, str]:
    """The jobs of a workflow file, as text."""
    body = workflow.split("\njobs:\n", 1)[1]
    starts = [*re.finditer(r"^  ([\w-]+):\n", body, re.M)]
    return {m.group(1): body[m.end():(starts[i + 1].start() if i + 1 < len(starts) else len(body))] for i, m in enumerate(starts)}


def stand_in_faults(workflow: str, actions: str, self_tests: dict[str, str], late: tuple[str, ...]) -> list[str]:
    """What breaks the bounds of a stand-in. `actions`: the text of this repository's own composite actions;
    `self_tests`: the files that the self-test jobs run."""
    out: list[str] = []
    jobs = jobs_of(workflow)
    users = [n for n, text in jobs.items() if "ci-targets.py stand-in" in text]
    if users != ["self-test"]:
        out.append(f"a stand-in is compiled by the jobs {users}, not by self-test alone")
    out += [f"the job {n}, which has a stand-in, publishes: {m.group(0)}" for n in users for m in PUBLISHES.finditer(jobs[n])]
    out += [f"an action that such a job uses publishes: {m.group(0)}" for m in PUBLISHES.finditer(actions)]
    if "ci-targets.py built" not in jobs.get("audit", "") or "stand-in" in jobs.get("audit", ""):
        out.append("the audit job doesn't build the late modules themselves")
    for name, text in self_tests.items():
        if COMPARISON.search(text) or any(m in text or m.split(".")[-1] in text for m in late):
            out.append(f"{name} tests a late module or its comparison where only a stand-in is")
    return out


def stand_in_source(source: str) -> str:
    """The import lines of a module, and nothing else."""
    imports = [i + "\n" for i in header_imports(source)]
    if not imports:
        raise TargetError("a late module without imports")
    return "".join(imports)


def write_stand_ins(root: Path, late: tuple[str, ...]) -> None:
    for m in late:
        out = root / ".lake" / "build" / "lib" / "lean" / module_path(m).with_suffix(".olean")
        if out.exists():
            raise TargetError(f"{m} is compiled already: a stand-in must not replace it")
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / module_path(m)   # lean names the module by its path below the root
            src.parent.mkdir(parents=True)
            src.write_text(stand_in_source((root / module_path(m)).read_text(encoding="utf-8")), encoding="utf-8")
            r = subprocess.run(["lake", "env", "lean", "-R", d, "-o", str(out), str(src)], cwd=root, check=False)
        if r.returncode != 0:
            raise TargetError(f"the stand-in for {m} did not compile")
        print(f"stand-in compiled: {m}")


def self_test() -> int:
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "lakefile.toml").write_text('name = "p"\ndefaultTargets = ["A", "B", "x"]\n[[lean_lib]]\nname = "A"\n'
                                            '[[lean_lib]]\nname = "B"\nglobs = ["A.B.+"]\n[[lean_exe]]\nname = "x"\n')
        (root / "A" / "B" / "C").mkdir(parents=True)
        for name, text in (("A.B.One", ""), ("A.B.C.Two", "import A.B.One\n"), ("A.B.Late", "import A.B.C.Two\n")):
            (root / module_path(name)).write_text(text)
        assert build_targets(root, ("A.B.Late",)) == ["A", "+A.B.C.Two", "+A.B.One", "x"]
        assert build_targets(root, ()) == ["A", "B", "x"]

        def refused(late: tuple[str, ...]) -> str:
            try:
                build_targets(root, late)
            except TargetError as e:
                return str(e)
            raise AssertionError(f"accepted {late}")
        assert "not a module" in refused(("A.B.Gone",))
        assert "imports the late module" in refused(("A.B.One",))
    log = "✔ [3/4] Fetched A.B.One (1s)\n✔ [4/4] Built A.B.Late (66s)\nBuild completed successfully (4 jobs).\n"
    assert built_fault(log, ("A.B.Late",)) is None
    assert built_fault(log.replace("Built", "Replayed"), ("A.B.Late",)) == "not built by this job: A.B.Late"
    assert "compiled here" in str(built_fault(log + "✔ [4/4] Built A.B.One:c.o (2s)\n", ("A.B.Late",)))
    assert stand_in_source("import A.B\n\n/-! import C -/\n#audit\n") == "import A.B\n"
    head = "/- import Z /- -/ -/\nmodule -- import Y\npublic import A.B\nmeta import all C\n\n/-! import D -/\nimport E\n#audit\nimport F\n"
    assert header_imports(head) == ["public import A.B", "meta import all C", "import E"] and header_imports("def x := 1") == []
    assert header_imports("/- flags use --wfail here. -/\nimport A -- /- not a block\nimport B\n") == ["import A", "import B"]
    # This tree's own late modules exist and are leaves.
    here = Path(__file__).resolve().parent.parent
    targets = build_targets(here, LATE)
    assert not any(t.lstrip("+") in LATE for t in targets)
    # T4 of step I12: the stand-in's imports are the module's, read from the two files in both ways.
    for m in LATE:
        real = (here / module_path(m)).read_text(encoding="utf-8")
        stand = stand_in_source(real)
        assert header_imports(stand) == header_imports(real) != [] and IMPORT.findall(stand) == IMPORT.findall(real), m
        assert COMPARISON.search(real) and not COMPARISON.search(stand), f"{m} holds no comparison to stand in for"
    ci = (here / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    actions = "".join(f.read_text(encoding="utf-8") for f in sorted((here / ".github/actions").rglob("action.yml")))
    tests = {str(f.relative_to(here)): f.read_text(encoding="utf-8") for f in
             [here / "scripts/test-checks.sh", here / "scripts/checks-lib.sh", *sorted((here / "scripts/checks.d").glob("*.sh"))]}
    assert stand_in_faults(ci, actions, tests, LATE) == []
    # The comparison's own self-tests, on equal and on altered walks, are modules that the build job compiles.
    uses = [f.relative_to(here) for f in sorted((here / "Cleap/Tests").rglob("*.lean")) if COMPARISON.search(f.read_text(encoding="utf-8"))]
    assert uses, "no test module runs the comparison"
    # Each bound broken once.
    step = "        run: python3 scripts/ci-targets.py stand-in\n"
    assert ci.count(step) == 1
    upload = "      - uses: actions/upload-artifact@v7\n"
    for what, broken in (("publishes", (ci.replace(step, step + upload), actions, tests)),
                         ("publishes", (ci.replace(step, step + "      - uses: actions/cache/save@v5\n"), actions, tests)),
                         ("action", (ci, actions + upload, tests)),
                         ("not by self-test alone", (ci.replace("  scripts:\n", "  scripts:\n" + step), actions, tests)),
                         ("audit job", (ci.replace("ci-targets.py built", "ci-targets.py late"), actions, tests)),
                         ("where only a stand-in is", (ci, actions, {**tests, "x.sh": "lake env lean Cleap/Bridge/AuditEqual.lean"})),
                         ("where only a stand-in is", (ci, actions, {**tests, "x.sh": "echo '#audit_struct_equal_every 50'"}))):
        faults = stand_in_faults(*broken, LATE)
        assert faults and all(what in f for f in faults), (what, faults)
    print(f"ci-targets: self-test passed ({len(LATE)} late module(s))")
    return 0


def main(argv: list[str]) -> int:
    root = Path(__file__).resolve().parent.parent
    try:
        if argv == ["--self-test"]:
            return self_test()
        if argv == ["build"]:
            print(" ".join(build_targets(root, LATE)))
            return 0
        if argv == ["late"]:
            print(" ".join(LATE))
            return 0
        if argv == ["stand-in"]:
            write_stand_ins(root, LATE)
            return 0
        if len(argv) == 2 and argv[0] == "built":
            why = built_fault(Path(argv[1]).read_text(encoding="utf-8"), LATE)
            if why is not None:
                raise TargetError(why)
            print(f"built here: {' '.join(LATE)}")
            return 0
    except TargetError as e:
        print(f"ci-targets: {e}", file=sys.stderr)
        return 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
