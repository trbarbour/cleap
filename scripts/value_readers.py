#!/usr/bin/env python3
"""One way to read a definition (step I21.1, doc/TASK-I21.md R1; doc/CHECKS.md RD1).

`ConstantInfo.value?` answers `none` for a theorem, for an opaque constant, for an axiom and for a definition whose body
isn't loaded, and it doesn't say which. On Lean 4.36.0 a walk that took `none` for "uses nothing" passed over every proof.
So a constant is read by `bodyUses`, `usesOf` and `valueOrProof?` of `Cleap/Meta/Body.lean`. This check finds
`value?` in the code of any other tracked Lean file (comments don't count). Each such line stands in a file
`scripts/value-readers/<STEP>.txt`, with its reason:

    why: what `none` means there, and why it can't pass for a body that uses nothing
    PATH: the whole line, without the spaces around it
    PATH: another line with the same reason

A line that occurs twice in a file is listed twice. A line that isn't listed fails, and so does an entry that matches no
line, so the list only holds what is there. **A text check: it catches accidents and proves nothing.** A reader can still
match on `ConstantInfo` itself, or build the name.

Usage: value_readers.py [TREE]     default: this repository
       value_readers.py --self-test
Exit: 0 every line is listed; 1 one isn't, or an entry is stale; 2 a list can't be read.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Final

READER: Final = "Cleap/Meta/Body.lean"
LISTS: Final = "scripts/value-readers"
USE: Final = re.compile(r"\.\s*value\?(?![\w'?!»])")   # a local variable may have the name
# What the lexer must tell apart: comments, strings, characters. Anything else is code.
TOKEN: Final = re.compile(r"""--[^\n]*|/-|-/|r(?P<h>\#*)"[\s\S]*?"(?P=h)|"(?:\\[\s\S]|[^"\\])*"|'(?:\\[^\n']+|[^\\\n'])'""")


class BadList(Exception):
    """A list that can't be read. Never an empty one."""


@dataclass(frozen=True, order=True)
class Line:
    path: str
    text: str


def code(source: str) -> str:
    """The source with its comments blanked out; every line keeps its number."""
    out: list[str] = []
    depth, at = 0, 0

    def keep(piece: str) -> None:
        out.append(re.sub(r"[^\n]", " ", piece) if depth else piece)

    while (m := TOKEN.search(source, at)) is not None:
        token = m.group()
        start = m.start()
        if depth and token not in ("/-", "-/"):
            # Inside a comment only its own brackets count: look on from the next character.
            keep(source[at:start + 1])
            at = start + 1
            continue
        if not depth and start and token[0] in "'r" and (source[start - 1].isalnum() or source[start - 1] in "_'!?"):
            # The end of a name: `h'`, `bar"…"`.
            keep(source[at:start + 1])
            at = start + 1
            continue
        keep(source[at:start])
        if token == "/-":
            depth += 1
            out.append("  ")
        elif token == "-/":
            out.append("  " if depth else token)
            depth = max(0, depth - 1)
        elif token.startswith("--"):
            out.append(" " * len(token))
        else:
            out.append(token)
        at = m.end()
    keep(source[at:])
    if depth:
        raise ValueError("a comment that doesn't end")
    text = "".join(out)
    assert text.count("\n") == source.count("\n") and len(text) == len(source)
    return text


def uses(path: str, source: str) -> Iterator[tuple[int, Line]]:
    """The lines of one file that use `value?`, with their numbers."""
    whole = source.split("\n")
    for i, line in enumerate(code(source).split("\n")):
        if USE.search(line):
            yield i + 1, Line(path, whole[i].strip())


def read_list(name: str, text: str) -> list[Line]:
    out: list[Line] = []
    why = False
    for n, raw in enumerate(text.split("\n"), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        head, colon, rest = line.partition(":")
        if not colon or not rest.strip():
            raise BadList(f"{name}:{n}: neither `why: REASON` nor `PATH: LINE`")
        if head == "why":
            why = True
        elif not why:
            raise BadList(f"{name}:{n}: an entry without a reason above it")
        else:
            out.append(Line(head, rest.strip()))
    if not out:
        raise BadList(f"{name}: no entry")
    return out


def lists_of(tree: Path) -> list[Line]:
    files = sorted((tree / LISTS).glob("*.txt"))
    if not files:
        raise BadList(f"{LISTS}: no list")
    return [line for f in files for line in read_list(f"{LISTS}/{f.name}", f.read_text(encoding="utf-8"))]


def lean_files(tree: Path) -> list[str]:
    """Git's files, those not yet added among them; a tree without git is read whole."""
    if (tree / ".git").exists():
        done = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
                              cwd=tree, check=True, capture_output=True, text=True)
        found = [f for f in done.stdout.split("\0") if f and (tree / f).is_file()]
    else:
        found = [str(f.relative_to(tree)) for f in tree.rglob("*.lean") if ".lake" not in f.relative_to(tree).parts]
    return sorted(set(found))


def faults(tree: Path) -> list[str]:
    files = lean_files(tree)
    if READER not in files:
        raise BadList(f"{READER} isn't there: what is the reader?")
    listed = Counter(lists_of(tree))
    left = Counter(listed)
    out: list[str] = []
    for path in files:
        if path == READER:
            continue
        for n, line in uses(path, (tree / path).read_text(encoding="utf-8")):
            if left[line] > 0:
                left[line] -= 1
            else:
                out.append(f"{path}:{n}: reads a constant by `value?`, which doesn't say why there is no body: {line.text}\n"
                           f"    Use `bodyUses`, `usesOf` or `valueOrProof?` of {READER}. If it must stay, list it with "
                           f"its reason in {LISTS}/<STEP>.txt:\n    {path}: {line.text}")
    out += [f"{LISTS}: no such line any more, take the entry out: {line.path}: {line.text}"
            for line, k in sorted(left.items()) for _ in range(k)]
    return out


def self_test() -> int:
    assert code("a -- value?\nb") == "a          \nb"
    assert code("/- x /- y -/ value? -/ c") == " " * 23 + "c"
    assert code('"-- /-" d') == '"-- /-" d'
    assert code("h' /- ' -/ e") == "h'" + " " * 9 + "e"
    assert code("'\"' /- \" -/ f") == "'\"'" + " " * 9 + "f"
    assert code('r#"a" -- "# g') == 'r#"a" -- "# g'
    assert code("/- it's \"one -/ h") == " " * 16 + "h"
    try:
        raise AssertionError(f"accepted {code('/- open')!r}")
    except ValueError:
        pass

    def found(source: str) -> list[int]:
        return [n for n, _ in uses("X.lean", source)]
    assert found("ci.value?\n(·.value?)\nLean.ConstantInfo.value? ci\nc\n  |>.value? (allowOpaque := true)") == [1, 2, 3, 5]
    assert found("valueOrProof? ci\nmy.value x\nlet value? := x\n-- ci.value?\n/-- `ci.value?`\nvalue? -/\nx.value?'\n") == []

    with tempfile.TemporaryDirectory() as d:
        tree = Path(d)

        def put(name: str, text: str) -> None:
            (tree / name).parent.mkdir(parents=True, exist_ok=True)
            (tree / name).write_text(text, encoding="utf-8")

        def refused() -> str:
            try:
                raise AssertionError(f"read, with the faults {faults(tree)}")
            except BadList as e:
                return str(e)
        put(READER, "def valueOrProof? := ci.value?\n")
        put("A.lean", "def f := ci.value?\n")
        assert "no list" in refused()
        put(f"{LISTS}/X1.txt", "# nothing\n")
        assert "no entry" in refused()
        put(f"{LISTS}/X1.txt", "A.lean: def f := ci.value?\n")
        assert "without a reason" in refused()
        put(f"{LISTS}/X1.txt", "why:\nA.lean: def f := ci.value?\n")
        assert "neither" in refused()
        put(f"{LISTS}/X1.txt", "why: a test\nA.lean: def f := ci.value?\n")
        assert faults(tree) == []
        # T1: a new line in a scratch file, and the same line once more in a listed file.
        put("Scratch.lean", "def g := ci.value?\n")
        [new] = faults(tree)
        assert new.startswith("Scratch.lean:1:") and f"{LISTS}/<STEP>.txt" in new and "\n    Scratch.lean: def g := ci.value?" in new
        (tree / "Scratch.lean").unlink()
        put("A.lean", "def f := ci.value?\n\n  def f := ci.value?\n")
        [twice] = faults(tree)
        assert twice.startswith("A.lean:3:")
        # Two lists are one.
        put(f"{LISTS}/X2.txt", "why: another\nA.lean: def f := ci.value?\n")
        assert faults(tree) == []
        put("A.lean", "def f := valueOrProof? ci\n")
        assert len(faults(tree)) == 2 and all("no such line any more" in f for f in faults(tree))
        (tree / READER).unlink()
        assert "isn't there" in refused()
    print("value_readers: self-test passed")
    return 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    if len(argv) > 1 or (argv and argv[0].startswith("-")):
        print(__doc__, file=sys.stderr)
        return 2
    tree = Path(argv[0]) if argv else Path(__file__).resolve().parent.parent
    try:
        found = faults(tree)
        listed = len(lists_of(tree))
    except BadList as e:
        print(f"value_readers: {e}", file=sys.stderr)
        return 2
    for f in found:
        print(f"value_readers: {f}", file=sys.stderr)
    if not found:
        print(f"value_readers: {listed} listed lines read `value?`, and no other")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
