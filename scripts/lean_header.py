#!/usr/bin/env python3
"""Step I15 (doc/TASK-I15.md N3): the header of a Lean module, read as Lean reads it.

The one reader of imports for the Python scripts; the shell scripts ask `lean --deps-json`, and `lake exe inventory`
calls `Lean.parseImports'`. It reads text (so also a file of an earlier commit, or where Lean is not installed), and
`--self-test --lean` holds it to Lean's own parser: on every module of the tree, on the headers of T2 and on generated ones.

It is stricter than Lean's header parser in one way. Lean's ends the header at the first token it doesn't know, and the
rest of the file is then refused by the elaborator. Here **an import that isn't understood is a `HeaderError`**, never
the silent end of the header: an unknown modifier, a modifier without `module`, or a second name after an import.

    header := "module"? "prelude"? ("public"? "meta"? "import" "all"? name)*

Usage: scripts/lean_header.py [--self-test [--lean]] [FILE...]    prints each file's header, one import to a line
"""
import argparse
import json
import random
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parent.parent
PART: Final = r"(?:«[^»\n]*»|[^\W\d][\w'!?]*)"
NAME: Final = re.compile(rf"{PART}(?:\.{PART})*")
# Words and then `import`: some modifier that `parse` didn't take.
STRANGE_IMPORT: Final = re.compile(r"(?:[^\W\d][\w'.]*\s+)*import\b")


class HeaderError(ValueError):
    """The header has an import that this reader doesn't understand, or text that Lean refuses there."""


@dataclass(frozen=True)
class Import:
    module: str
    exported: bool    # `public import`, and every import of a legacy file
    meta: bool = False
    all: bool = False

    def render(self, is_module: bool) -> str:
        return (("public " if self.exported and is_module else "") + ("meta " if self.meta else "") + "import " +
                ("all " if self.all else "") + self.module)


@dataclass(frozen=True)
class Header:
    is_module: bool
    prelude: bool
    imports: tuple[Import, ...]    # as written: without the `Init` that Lean adds when `prelude` is absent

    def modules(self) -> list[str]:
        return [i.module for i in self.imports]

    def render(self) -> str:
        """A source with this header and nothing else: `parse(h.render()) == h`."""
        lines = (["module"] if self.is_module else []) + (["prelude"] if self.prelude else [])
        return "".join(l + "\n" for l in lines + [i.render(self.is_module) for i in self.imports])


def skip_space(text: str, at: int) -> int:
    """The position after whitespace and comments. Block comments nest; `/--` and `/-!` are tokens, not comments."""
    while at < len(text):
        if text[at] == "\t":
            raise HeaderError("a tab in the header")
        if text[at].isspace():
            at += 1
        elif text.startswith("--", at):
            end = text.find("\n", at)
            at = len(text) if end < 0 else end
        elif text.startswith("/-", at) and text[at + 2:at + 3] not in ("-", "!"):
            depth, at = 1, at + 2
            while depth > 0:
                m = re.compile(r"/-|-/").search(text, at)
                if m is None:
                    raise HeaderError("an unterminated comment in the header")
                depth += 1 if m.group() == "/-" else -1
                at = m.end()
        else:
            break
    return at


def parse(text: str) -> Header:
    """The header of a module's source. Raises `HeaderError`."""
    at = skip_space(text, 0)

    def word(w: str) -> bool:
        """Takes the word `w` and the space after it, if it stands here."""
        nonlocal at
        m = re.compile(rf"{w}(?![\w'!?.])").match(text, at)
        if m is None:
            return False
        at = skip_space(text, m.end())
        return True

    def line() -> str:
        return f"line {text.count(chr(10), 0, at) + 1}: {text[at:].split(chr(10), 1)[0][:80]!r}"

    is_module, prelude = word("module"), word("prelude")
    imports: list[Import] = []
    while True:
        start = at
        public, meta = word("public"), word("meta")
        if not word("import"):
            at = start
            if STRANGE_IMPORT.match(text, at):
                raise HeaderError(f"an import that isn't understood, {line()}")
            return Header(is_module, prelude, tuple(imports))
        all_ = word("all")
        name = NAME.match(text, at)
        if name is None:
            raise HeaderError(f"an import without a module's name, {line()}")
        if (public or meta or all_) and not is_module:
            raise HeaderError(f"`public`, `meta` or `all` in a file without `module`, {line()}")
        imports.append(Import(name.group(), public or not is_module, meta, all_))
        at = skip_space(text, name.end())
        if at < len(text) and "\n" not in text[name.end():at]:
            raise HeaderError(f"text after an import, {line()}")


IMPLICIT: Final = [Import("Init", True), Import("Init", True, meta=True)]


def lean_reads(files: list[Path]) -> list[Header | None]:
    """What `lean --deps-json` reads in each file; None where it reports an error."""
    if any("\n" in str(f) for f in files):
        raise ValueError("a file name with a line break")
    r = subprocess.run(["lean", "--stdin", "--deps-json"], input="".join(f"{f}\n" for f in files), cwd=ROOT, text=True,
                       capture_output=True, check=True)
    out: list[Header | None] = []
    for entry in json.loads(r.stdout)["imports"]:
        got = entry.get("result")
        if entry["errors"] or got is None:
            out.append(None)
            continue
        imports = [Import(i["module"], i["isExported"], i["isMeta"], i["importAll"]) for i in got["imports"]]
        # Lean puts `Init` first unless the file says `prelude`, once plainly and once for `meta`; a file may also
        # import it by name.
        implicit = imports[:len(IMPLICIT)] == IMPLICIT
        out.append(Header(got["isModule"], not implicit, tuple(imports[len(IMPLICIT):] if implicit else imports)))
    if len(out) != len(files):
        raise ValueError(f"lean read {len(out)} of {len(files)} files")
    return out


# T2: a header, and what it holds.
GOOD: Final[tuple[tuple[str, Header], ...]] = (
    ("", Header(False, False, ())),
    ("def x := 1\n", Header(False, False, ())),
    ("import A.B\n\n/-! import C -/\n", Header(False, False, (Import("A.B", True),))),
    ("import A\nimport B\n", Header(False, False, (Import("A", True), Import("B", True)))),
    ("module\n", Header(True, False, ())),
    ("prelude\nimport A\n", Header(False, True, (Import("A", True),))),
    ("module\nprelude\npublic import A\n", Header(True, True, (Import("A", True),))),
    ("module\nimport A\npublic import B\nmeta import C\nimport all D\n", Header(True, False, (
        Import("A", False), Import("B", True), Import("C", False, meta=True), Import("D", False, all=True)))),
    ("module\npublic meta import A\npublic import all B\nmeta import all C\npublic meta import all D\n", Header(True, False, (
        Import("A", True, meta=True), Import("B", True, all=True), Import("C", False, True, True), Import("D", True, True, True)))),
    ("/- import Z /- -/ -- -/\nmodule -- import Y\n\npublic /- x -/ import\n  A.B -- /- not a block\nimport C'\n\npublic section\n",
     Header(True, False, (Import("A.B", True), Import("C'", False)))),
    ("module\npublic import A\n\npublic import B\n/-- doc -/\npublic def x := 1\n", Header(True, False, (Import("A", True), Import("B", True)))),
    ("module\nmeta import A\nmeta def x := 1\n", Header(True, False, (Import("A", False, meta=True),))),
)
# T2: refused here. The second part: whether Lean's header parser refuses it too, or ends the header there.
BAD: Final[tuple[tuple[str, bool], ...]] = (
    ("module\npublic import A\nprivate import B\n", False),
    ("module\nimport A\nmeta public import B\n", False),
    ("module\nlazy\nimport B\n", False),
    ("import A B\n", False),
    ("public import A\n", True),
    ("import A\nmeta import B\n", True),
    ("import all A\n", True),
    ("module\nimport 3\n", True),
    ("import A\n\timport B\n", True),
    ("import A\n/- import B\n", True),
)


def generated(count: int) -> list[str]:
    """Headers put together from the grammar's parts, with comments and blank lines; the same ones on each run."""
    rng = random.Random(15)
    gaps = ("\n", "\n\n", "\n-- import Z\n", "\n/- import Z\n/- -/ -/\n")
    out: list[str] = []
    for _ in range(count):
        module = rng.random() < 0.7
        text = rng.choice(("", "-- c\n", "/- import Q -/ ")) + ("module" + rng.choice(gaps) if module else "")
        text += "prelude" + rng.choice(gaps) if rng.random() < 0.3 else ""
        for _ in range(rng.randrange(5)):
            words = [w for w in ("public", "meta") if module and rng.random() < 0.4] + ["import"]
            words += ["all"] if module and rng.random() < 0.3 else []
            name = ".".join(rng.choice(("A", "Bc", "d_1", "E'", "Fα", "importer", "all", "«x y»")) for _ in range(rng.randint(1, 3)))
            # Lean's parser takes `all` at the start of a longer name for the modifier; nobody writes that.
            text += rng.choice((" ", "\n  ", " /- c -/ ")).join([*words, "M." + name]) + rng.choice(gaps)
        out.append(text + rng.choice(("", "/-! import R -/\n", "open Nat\n", "@[simp] theorem x : 1 = 1 := rfl\n")))
    return out


def refused(text: str) -> bool:
    try:
        parse(text)
    except HeaderError:
        return True
    return False


def self_test(with_lean: bool) -> None:
    for text, want in GOOD:
        assert parse(text) == want, (text, parse(text))
        assert parse(want.render()) == want, want.render()
    for text, _ in BAD:
        assert refused(text), text
    print(f"lean_header: {len(GOOD)} headers read, {len(BAD)} refused")
    if not with_lean:
        return
    texts = [t for t, _ in GOOD] + generated(400)
    tree = sorted(p for p in ROOT.rglob("*.lean") if ".lake" not in p.relative_to(ROOT).parts)
    with tempfile.TemporaryDirectory() as d:
        files: list[Path] = []
        for i, text in enumerate(texts + [t for t, _ in BAD]):
            files.append(Path(d) / f"H{i}.lean")
            files[-1].write_text(text, encoding="utf-8")
        got = lean_reads(files + tree)
    assert tree, "no module in the tree"
    for name, text, lean in [*zip(("a header of the test",) * len(texts), texts, got),
                             *((str(p), p.read_text(encoding="utf-8"), g) for p, g in zip(tree, got[len(files):]))]:
        assert parse(text) == lean, f"{name}: Lean reads {lean}, this reader {parse(text)}, in:\n{text[:400]}"
    for (text, both), lean in zip(BAD, got[len(texts):]):
        assert (lean is None) == both, f"Lean {'refuses' if lean is None else 'reads'} {text!r}"
    print(f"lean_header: the same as Lean's parser on {len(texts)} test headers and {len(tree)} files of the tree")


def main() -> int:
    ap = argparse.ArgumentParser(description="The header of a Lean module, read as Lean reads it.")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("files", nargs="*", type=Path)
    args = ap.parse_args()
    if args.self_test:
        self_test(args.lean)
    for f in args.files:
        try:
            print(parse(f.read_text(encoding="utf-8")).render(), end="")
        except HeaderError as e:
            print(f"lean_header: {f}: {e}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
