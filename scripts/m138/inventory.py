#!/usr/bin/env python3
"""Step M138: every place in `Cleap/` where a generated table is asked, found again without step M33's script.

    python3 scripts/m138/inventory.py COMMIT > places.jsonl     # one line for each place, in the files as they were at COMMIT

A place is `Q.reply R` or `Q.replyAny R` outside comments and strings. This reader follows Lean's nested comments, and it takes the namespaces and `open` lines that are in force at the place.
Step M33's `client.py` uses regular expressions, drops equal lines of a file, and opens everything that the file opens anywhere.
"""

from __future__ import annotations

import io
import json
import re
import subprocess
import sys
import tarfile
from dataclasses import asdict, dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
OPENING, CLOSING = "([{⟨", ")]}⟩"
WORD = r"[^\W\d][\w'!?₀-₉]*|«[^»]*»"
NAME = re.compile(rf"(?:{WORD})(?:\.(?:{WORD}|\d+))*")
ASKED = re.compile(rf"(?<![\w.'»])((?:{WORD})(?:\.(?:{WORD}))*)\.reply(Any)?(?![\w'.])")
COMMAND = re.compile(r"^(?:(noncomputable )?section\b *(\S*)|namespace (\S+)|end\b *(\S*)|(open .*(?:\n[ \t]+\S.*)*))", re.M)


@dataclass(frozen=True)
class Place:
    file: str
    line: int
    query: str
    any: bool
    """The request, or `None` with the reason why there is none here."""
    request: str | None
    why: str | None
    """The commands `namespace` and `open` in force, outermost first."""
    scope: tuple[str, ...]


def blank(text: str) -> tuple[str, set[int]]:
    """The text with spaces for comments and strings, and the lines with comments, from 0. Positions stay."""
    out: list[str] = []
    comments: set[int] = set()
    n = 0
    i, depth = 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-" or (depth and two == "-/"):
            depth += 1 if two == "/-" else -1
            out.append("  ")
            comments.add(n)
            i += 2
        elif depth:
            comments.add(n)
            n += text[i] == "\n"
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif two == "--":
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            comments.add(n)
            i = j
        elif text[i] == '"':
            j = i + 1
            while text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('"' + re.sub(r"[^\n]", " ", text[i + 1:j]) + '"')
            n += text.count("\n", i, j)
            i = j + 1
        elif text[i] == "'" and re.match(r"'(\\.|[^\\\n])'", text[i:i + 4]) and (i == 0 or not re.match(r"[\w']", text[i - 1])):
            size = 4 if text[i + 1] == "\\" else 3
            out.append(" " * size)
            i += size
        else:
            n += text[i] == "\n"
            out.append(text[i])
            i += 1
    return "".join(out), comments


def argument(text: str, i: int) -> tuple[str | None, str | None]:
    """The first argument after position `i`, or why there is none."""
    while i < len(text) and text[i].isspace():
        i += 1
    if i < len(text) and text[i] in OPENING:
        depth = 0
        for j in range(i, len(text)):
            depth += (text[j] in OPENING) - (text[j] in CLOSING)
            if depth == 0:
                return " ".join(text[i:j + 1].split()), None
    m = NAME.match(text, i)
    if m is None or m[0] in ("by", "at", "with", "then", "else", "in"):
        return None, f"no argument: {text[i:i + 12].split(chr(10))[0]!r}"
    return m[0], None


def scopes(text: str) -> list[tuple[int, tuple[str, ...]]]:
    """From each position on, what is in force."""
    out: list[tuple[int, tuple[str, ...]]] = [(0, ())]
    stack: list[list[str]] = [[]]
    for m in COMMAND.finditer(text):
        if m[3]:
            stack.append([f"namespace {m[3]}"])
        elif m[0].startswith("end"):
            if len(stack) > 1:
                stack.pop()
        elif m[5]:
            line = " ".join(m[5].split())
            if line.endswith(" in"):
                continue
            stack[-1].append(line)
        else:
            stack.append([])
        out.append((m.end(), tuple(x for level in stack for x in level)))
    return out


def local(lines: list[str], comments: set[int], at: int) -> tuple[str, ...]:
    """`open … in` before the command that has line `at`. A command ends at an empty line, or where another one starts."""
    out: list[str] = []
    started = False
    for i in range(at, -1, -1):
        x = lines[i].rstrip()
        if not x:
            if i not in comments:
                break
        elif m := re.match(r"(open .*) in$", x):
            out.append(m[1])
        elif re.match(r"[a-z#@]", x) and not x.endswith(" in"):
            if started:
                break
            started = True
    return tuple(reversed(out))


def places(file: str, text: str) -> list[Place]:
    text, comments = blank(text)
    marks, lines = scopes(text), text.split("\n")
    out: list[Place] = []
    for m in ASKED.finditer(text):
        request, why = argument(text, m.end())
        line = text.count("\n", 0, m.start())
        scope = [s for at, s in marks if at <= m.start()][-1]
        out.append(Place(file, line + 1, m[1], m[2] is not None, request, why, (*scope, *local(lines, comments, line))))
    return out


def tree(commit: str) -> list[tuple[str, str]]:
    data = subprocess.run(["git", "archive", commit, "Cleap"], cwd=ROOT, capture_output=True, check=True).stdout
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        files = [(m.name, tar.extractfile(m)) for m in tar.getmembers() if m.name.endswith(".lean")]
        return sorted((name, f.read().decode()) for name, f in files if f is not None)


def main() -> None:
    [commit] = sys.argv[1:]
    for name, text in tree(commit):
        for p in places(name, text):
            print(json.dumps(asdict(p), ensure_ascii=False))


if __name__ == "__main__":
    main()
