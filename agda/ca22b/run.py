#!/usr/bin/env python3
"""Step CA22B: the text of a stored place, compiled (doc/trace/CA22B.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22b/run.py'

1. The compiled client writes and judges texts as a second implementation here does, which knows the format from its description: decimal
   numbers without needless zeros, each with a point after it. The texts are those of marks, and all that one missing, added or
   changed character makes of them.
2. For the small queries of CA22B.Controls exactly the numbers up to the whole search are accepted. The answers so far and the later
   ones are together the answers of the query, which are found here by trying all pairs.
3. Histories: what a client sees after going back to its own text is what it saw before.
4. GHC counts the transitions of the search, in a build without its optimiser. A refused text costs none, however large the
   query is. An accepted number T costs T, and one out of range costs the whole search.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterable
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
LIMIT: Final = 100
ORDER, VERSION = 1, 1


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22b: {message}")


# The format, from its description -----------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Query:
    kind: int                       # 1 up-to, 2 payment, 3 redrawn
    inputs: tuple[int, ...]

    def asked(self) -> str:         # as the client's command line has it
        return " ".join(map(str, (self.kind, *self.inputs, *(0,) * (3 - len(self.inputs)))))

    def answers(self) -> list[str]:
        """Each answer as often as the search gives it."""
        if self.kind == 1:
            return [str(v) for v in range(self.inputs[0] + 1)]
        t, b, c = self.inputs
        pairs = [(x, y) for x in range(b + 1) for y in range(c + 1)]
        if self.kind == 2:
            return [f"({x},{y})" for x, y in pairs if x + 2 * y == t]
        return [f"({x},{y})" for x, y in pairs for z in range(b + 1) if z + 2 * y == t]


@dataclass(frozen=True)
class Mark:
    query: Query
    first: int
    number: int
    order: int = ORDER
    version: int = VERSION

    def text(self) -> str:
        return "".join(f"{n}." for n in (self.order, self.version, self.query.kind, *self.query.inputs, self.first, self.number))


INPUTS: Final = {1: 1, 2: 3, 3: 3}


def judged(wanted: Query, text: str, limit: int = LIMIT) -> str:
    if len(text) > limit:
        return "too long"
    if not re.fullmatch(r"((0|[1-9][0-9]*)\.)*", text):
        return "malformed"
    numbers = [int(n) for n in text.split(".")[:-1]]
    if len(numbers) < 3 or numbers[2] not in INPUTS or len(numbers) != 5 + INPUTS[numbers[2]]:
        return "malformed"
    order, version, kind, *inputs, first, number = numbers
    if order != ORDER:
        return "other order"
    if version != VERSION:
        return "other version"
    return f"admitted {first} {number}" if Query(kind, tuple(inputs)) == wanted else "other query"


# The client ---------------------------------------------------------------------------------------------------------------------

def replies(program: Path, requests: list[str], *options: str) -> list[str]:
    done = subprocess.run([str(program), "+RTS", "-M2g", *options, "-RTS"], input="".join(r + "\n" for r in requests), cwd=program.parent, capture_output=True, text=True, timeout=300)
    lines = done.stdout.split("\n")
    if done.returncode != 0 or len(lines) != len(requests) + 1:
        fail(f"the client failed after {len(lines) - 1} of {len(requests)} requests: {done.stderr[-500:]}")
    return lines[:-1]


def compared(program: Path, wanted: Iterable[tuple[str, str]]) -> int:
    work = list(wanted)
    for (request, want), got in zip(work, replies(program, [request for request, _ in work]), strict=True):
        if got != want:
            fail(f"'{request[:200]}' prints {got[:300]!r}; expected {want[:300]!r}")
    return len(work)


# 1 ------------------------------------------------------------------------------------------------------------------------------

BIG: Final = 10 ** 24 + 7
QUERIES: Final = [Query(1, (3,)), Query(1, (0,)), Query(1, (10,)), Query(1, (BIG,)), Query(2, (4, 2, 1)), Query(2, (4, 1, 2)), Query(2, (12, 1, 2)), Query(3, (4, 2, 1)), Query(2, (0, 0, 0))]


def edited(text: str) -> Iterable[str]:
    characters = "0123456789."
    for i in range(len(text) + 1):
        yield text[:i]                                                      # cut off
        yield from (text[:i] + c + text[i:] for c in characters)            # one more
        if i < len(text):
            yield text[:i] + text[i + 1:]                                   # one missing
            yield from (text[:i] + c + text[i + 1:] for c in characters)    # another one
    yield text + text


def texts(program: Path) -> None:
    marks = [Mark(q, first, number) for q in QUERIES for first, number in ((0, 0), (9, 16), (10, 109), (1, BIG))]
    written = compared(program, ((f"s {m.query.asked()} {m.first} {m.number}", m.text()) for m in marks))
    changed = [m for m in marks if m.number in (0, 109)] + [replace(marks[0], order=2), replace(marks[0], version=0), replace(marks[0], version=11)]
    seen = {(m.query, text) for m in changed for text in edited(m.text())} | {(q, m.text()) for q in QUERIES for m in marks}
    work = [(f"a {limit} {q.asked()} {text}", judged(q, text, limit)) for q, text in sorted(seen, key=repr) for limit in (LIMIT, len(text), len(text) - 1) if limit >= 0]
    work.append(("a 100 1 3 0 0 1.1.1.3.9.x.", "no text"))
    count = compared(program, work)
    verdicts = {re.sub(r" \d.*", "", want): 0 for _, want in work}
    for _, want in work:
        verdicts[re.sub(r" \d.*", "", want)] += 1
    print(f"texts: {written} written and {count} judged as the second implementation does: " + ", ".join(f"{n} {v}" for v, n in sorted(verdicts.items())))


# 2 and 3 ------------------------------------------------------------------------------------------------------------------------

# The whole search from the first limit 9, as CA22B.Controls has it.
WHOLE: Final = {Query(2, (4, 2, 1)): 19, Query(2, (4, 1, 2)): 23, Query(2, (6, 1, 1)): 11, Query(2, (5, 1, 1)): 11, Query(3, (6, 1, 1)): 11, Query(1, (3,)): 7, Query(1, (1,)): 3}


def ranges(program: Path) -> None:
    requests = [(q, T) for q, whole in WHOLE.items() for T in (*range(whole + 3), BIG)]
    # The largest number would be a search of that many steps if nothing stopped it: it ends with the search.
    got = replies(program, [f"l {LIMIT} {q.asked()} {Mark(q, 9, T).text()}" for q, T in requests])
    accepted = 0
    for (q, T), line in zip(requests, got, strict=True):
        if T > WHOLE[q]:
            if line != "out of range":
                fail(f"{q}, {T}: prints {line!r}, and the whole search has {WHOLE[q]} transitions")
            continue
        before, after = line.split(" ; ")
        *early, status = before.split()
        *late, end = after.split()
        if sorted(early + late) != sorted(q.answers()) or end != "exhausted" or status != ("exhausted" if T == WHOLE[q] else "cut"):
            fail(f"{q}, {T}: prints {line!r}, and the answers are {q.answers()}")
        accepted += 1
    print(f"range: {accepted} numbers accepted and {len(got) - accepted} refused, exactly at the end of each search")


def histories(program: Path) -> None:
    lists = ("", " 0 9", " 1 1000", " 1 3 1 3", " 2 5 1 1 0 4", " 1 2" * 6, " 9 1000", " 1 1000" * 5)
    work = [(q, f"h {q.asked()} {first}{rs}") for q in (*WHOLE, Query(3, (4, 2, 1)), Query(1, (6,))) for first in (0, 1, 9) for rs in lists]
    saw = [line.split(" ", 1) for line in replies(program, [request for _, request in work])]
    back = compared(program, ((f"l {LIMIT} {q.asked()} {text}", seen) for (q, _), (text, seen) in zip(work, saw, strict=True)))
    print(f"histories: {back} went back to their own text, with the answers and the status of before")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def transitions(program: Path, request: str) -> tuple[str, int]:
    """What a program compiled for profiling prints, and how often it entered `advance`, the transition of CA14G's search."""
    output, = replies(program, [request], "-p")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    entries = [re.match(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA14G\.Machine\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return output, sum(int(m[2]) for m in entries if m)


def work(program: Path) -> None:
    large = Query(1, (BIG,))
    small = Query(1, (3,))
    good = Mark(small, 9, 5).text()
    # No round opens before the first limit 9, so each transition here is one call of `advance`.
    cases: list[tuple[str, Query, str, int, str, int]] = [
        ("cut off, a large query", large, Mark(large, 9, 5).text()[:-1], LIMIT, "malformed", 0),
        ("the text of a small query for a large one", large, good, LIMIT, "other query", 0),
        ("the text of a large query for a small one, with a large number", small, Mark(large, 9, BIG).text(), LIMIT, "other query", 0),
        ("another version", small, Mark(small, 9, 5, version=2).text(), LIMIT, "other version", 0),
        ("a million characters", small, "1." * 500000, LIMIT, "too long", 0),
        ("0", small, Mark(small, 9, 0).text(), LIMIT, "cut", 0),
        ("5 of 7", small, good, LIMIT, "3 2 cut", 5),
        ("7 of 7", small, Mark(small, 9, 7).text(), LIMIT, "3 2 1 0 exhausted", 7),
        ("8 of 7", small, Mark(small, 9, 8).text(), LIMIT, "out of range", 7),
        ("a large number", small, Mark(small, 9, BIG).text(), LIMIT, "out of range", 7),
    ]
    print("text | verdict | transitions that GHC counted")
    for what, q, text, limit, want, count in cases:
        output, made = transitions(program, f"o {limit} {q.asked()} {text}")
        print(f"{what} | {output} | {made}")
        if (output, made) != (want, count):
            fail(f"{what}: expected {want!r} after {count} transitions")


# -------------------------------------------------------------------------------------------------------------------------------

def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca22b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:]:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca22b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        texts(program)
        ranges(program)
        histories(program)
        work(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
