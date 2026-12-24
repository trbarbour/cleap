#!/usr/bin/env python3
"""expected.py SOURCE BUILT EXCLUDED [ABSENT]: are the compiled files those of the build's targets, no fewer and no others?

The judge reads the modules that it finds on disk. One that isn't there on either side would be missed by nobody, so the
list comes from elsewhere: from the targets in SOURCE/lakefile.toml, the import lines and the files with source, and not
from anything that was compiled (doc/TASK-I17E.md J1). BUILT is the directory of compiled files.

* Each target's roots must have a source file, and so must each import of one of our modules.
* Each source file of ours belongs to a target. One that belongs to none is reported, since nobody would build it.
* No module has a name that is reserved for Lean or for this study.
* BUILT has a compiled file for each expected module and for no other.

EXCLUDED is the list of what the judge leaves out, each with a reason and with all below it; whether that is compiled
doesn't matter. ABSENT has, one by one and with a reason, what couldn't be compiled; one that is there after all is
reported.

`expected.py --self-test` checks that each fault is reported.
"""

from __future__ import annotations

import re
import sys
import tempfile
import tomllib
from pathlib import Path

RESERVED = {"Init", "Std", "Lean", "Lake", "NatRecursion"}
NOT_OURS = {".lake", "scripts", "agda", "doc", ".git", ".github"}
IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)")


def imports(text: str) -> list[str]:
    """The modules that a file imports. Its header ends at the first thing that is neither an import nor a comment."""
    out = []
    rest = text
    while True:
        rest = rest.lstrip()
        if rest.startswith("/-"):
            depth, i = 1, 2
            while depth and i < len(rest):
                if rest.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif rest.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            rest = rest[i:]
        elif rest.startswith("--"):
            rest = rest.partition("\n")[2]
        elif m := re.match(r"(?:module|prelude)\b", rest):
            rest = rest[m.end():]
        elif m := IMPORT.match(rest):
            out.append(m[1].replace("«", "").replace("»", ""))
            rest = rest[m.end():]
        else:
            return out


def expected(source: Path) -> tuple[set[str], list[str]]:
    """The modules of all targets with what they import, and what is wrong with them."""
    faults = []
    config = tomllib.loads((source / "lakefile.toml").read_text(encoding="utf-8"))
    roots: set[str] = set()
    ours = {".".join(f.relative_to(source).with_suffix("").parts): f for f in source.rglob("*.lean")
            if f.relative_to(source).parts[0] not in NOT_OURS}
    for lib in config.get("lean_lib", []):
        # Lake builds the globs, which are the roots where none are given.
        for glob in lib.get("globs", lib.get("roots", [lib["name"]])):
            if glob.endswith((".*", ".+")):  # what is below, with or without the module itself
                top = glob[:-2]
                below = {m for m in ours if m.startswith(top + ".")} | ({top} if glob.endswith(".*") else set())
                if not below:
                    faults.append(f"nothing is below {glob}")
                roots |= below
            else:
                roots.add(glob)
    for exe in config.get("lean_exe", []):
        roots.add(exe.get("root", exe["name"]))
    tops = {m.split(".")[0] for m in ours}
    found: set[str] = set()
    todo = sorted(roots)
    while todo:
        m = todo.pop()
        if m in found:
            continue
        if m not in ours:
            faults.append(f"{m} has no source file")
            continue
        found.add(m)
        for i in imports(ours[m].read_text(encoding="utf-8")):
            if i.split(".")[0] in tops or i.split(".")[0] not in RESERVED:
                todo.append(i)
    faults += [f"{m} is in no target" for m in sorted(ours.keys() - found)]
    faults += [f"{m} has a reserved name" for m in sorted(ours) if m.split(".")[0] in RESERVED]
    return found, faults


def reasons(path: Path, faults: list[str]) -> set[str]:
    out = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if line and not line.startswith("#"):
            name, _, reason = line.partition("\t")
            if not reason.strip():
                faults.append(f"{name} is listed without a reason")
            out.add(name)
    return out


def compare(source: Path, built: Path, excluded: Path, absent: Path | None) -> tuple[int, list[str]]:
    modules, faults = expected(source)
    compiled = {".".join(f.relative_to(built).with_suffix("").parts) for f in built.rglob("*.olean")}
    left = reasons(excluded, faults)
    allowed = reasons(absent, faults) if absent else set()

    def is_left(m: str) -> bool:
        return any(m == x or m.startswith(x + ".") for x in left)
    faults = [f for f in faults if not (f.endswith(" is in no target") and is_left(f.split(" ")[0]))]
    faults += [f"{m} isn't compiled" for m in sorted(modules - compiled - allowed) if not is_left(m)]
    faults += [f"{m} is compiled, and is in no target" for m in sorted(compiled - modules)]
    faults += [f"{m} may be absent, and isn't" for m in sorted(allowed & compiled)]
    faults += [f"{m} may be absent, and is in no target" for m in sorted(allowed - modules)]
    return sum(not is_left(m) for m in modules), faults


def self_test() -> int:
    files = {"lakefile.toml": '[[lean_lib]]\nname = "A"\n[[lean_exe]]\nname = "m"\nroot = "M"\n',
             "A.lean": "/- a /- nested -/ import No -/\nmodule\npublic import A.B\n-- import No\nimport Lean\ndef x := 1\nimport No\n",
             "A/B.lean": "", "M.lean": "import A\n"}
    all_built = ["A", "A/B", "M"]
    # What is altered in the source, what is compiled, the list of absences, and the fault. `X` is excluded.
    cases: list[tuple[str, dict[str, str | None], list[str], str | None, str | None]] = [
        ("an excluded module without a target, compiled or not", {"X/Y.lean": ""}, all_built, None, None),
        ("as it should be", {}, all_built, None, None),
        ("a target for all below a name", {"lakefile.toml": '[[lean_lib]]\nname = "A"\nglobs = ["A.+", "M"]\n'}, all_built, None,
         None),
        ("a module that isn't compiled", {}, ["A", "M"], None, "A.B isn't compiled"),
        ("a compiled file without a target", {}, all_built + ["Old"], None, "Old is compiled, and is in no target"),
        ("a source file without a target", {"A/C.lean": ""}, all_built, None, "A.C is in no target"),
        ("an import without a source file", {"A/B.lean": "import A.D\n"}, all_built, None, "A.D has no source file"),
        ("a target without a source file", {"M.lean": None}, ["A", "A/B"], None, "M has no source file"),
        ("a reserved name", {"Init/X.lean": "", "M.lean": "import A\nimport Init.X\n"}, all_built + ["Init/X"], None,
         "Init.X has a reserved name"),
        ("an absence with a reason", {}, ["A", "M"], "A.B\tbecause\n", None),
        ("an absence without one", {}, ["A", "M"], "A.B\n", "A.B is listed without a reason"),
        ("an absence that is over", {}, all_built, "A.B\tbecause\n", "A.B may be absent, and isn't")]
    bad = 0
    for name, change, built, absent, fault in cases:
        with tempfile.TemporaryDirectory() as d:
            for f, text in (files | change).items():
                if text is not None:
                    Path(d, "s", f).parent.mkdir(parents=True, exist_ok=True)
                    Path(d, "s", f).write_text(text)
            for b in built:
                Path(d, "b", b + ".olean").parent.mkdir(parents=True, exist_ok=True)
                Path(d, "b", b + ".olean").touch()
            Path(d, "excluded").write_text("X\tbecause\n")
            if absent is not None:
                Path(d, "absent").write_text(absent)
            _, faults = compare(Path(d, "s"), Path(d, "b"), Path(d, "excluded"),
                                Path(d, "absent") if absent is not None else None)
            if (not faults) if fault is not None else faults:
                bad += 1
            elif fault is not None and fault not in faults:
                bad += 1
            else:
                continue
            print(f"expected: WRONG on {name}: {faults}")
    print(f"expected: {len(cases)} cases, {bad} wrong")
    return 1 if bad else 0


def main(source: Path, built: Path, excluded: Path, absent: Path | None) -> int:
    n, faults = compare(source, built, excluded, absent)
    for f in faults:
        print(f)
    print(f"expected: {n} modules in the targets of {source.name}, {len(faults)} at fault")
    return 1 if faults else 0


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["--self-test"]: raise SystemExit(self_test())
        case [s, b, x]: raise SystemExit(main(Path(s), Path(b), Path(x), None))
        case [s, b, x, a]: raise SystemExit(main(Path(s), Path(b), Path(x), Path(a)))
        case _: raise SystemExit(f"usage: {__doc__}")
