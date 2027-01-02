#!/usr/bin/env python3
"""Steps LU8 to LU14: both guides, both desk sessions and the exercises on repairs, on a choice, on fixing a request, on two alternatives at once, on a first query of the reader, on the nearest change and on repairs from an explanation, block by block as a reader has them.

    session.py script > FILE   # one Bash script with all blocks, to run at the root of a checkout, also on a machine without Python
    session.py judge FILE      # what that script printed, against the replies in the documents
    session.py run             # both, here
    session.py plans           # the questions of the seven exercises without Lean, by trying all plans

The blocks are taken from the documents. `doc/TUTORIAL.md` also says in words where a block of Lean goes and what a reader changes: `tutorial` does that with `sed`.
The clone and the shell for NixOS are left out: the script starts in a checkout, and its first step is the first build."""

from __future__ import annotations

import re
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
START, STOP = "=== step: ", "=== exit: "


class Step(NamedTuple):
    name: str
    shell: str
    replies: tuple[str, ...] = ()
    """What has to be printed, in this order."""
    refused: bool = False
    """Lean has to refuse the file."""


class Block(NamedTuple):
    kind: str
    text: str
    refused: bool = False
    """The document has `<!-- refused -->` before it: a reply in it is an error, as it says there."""


def blocks(path: str, after: str = "") -> list[Block]:
    text = (ROOT / path).read_text()
    text = text[text.index(after) :]
    found = [Block(k, t, bool(mark)) for mark, k, t in re.findall(r"^(<!-- refused -->\n)?```(\w+)\n(.*?)^```$", text, re.M | re.S)]
    assert text.count("\n```") == 2 * len(found), "a block without a kind"
    assert text.count("<!-- refused -->") == sum(b.refused for b in found), "a mark without a block"
    return found


def printed(path: str, after: str) -> Iterator[Step]:
    """The shell blocks of a desk session, each with the replies that stand after it."""
    step: Step | None = None
    for b in blocks(path, after):
        if b.kind == "sh":
            if step:
                yield step
            step = Step(f"{path}: {after.strip('# <>!-') or 'all'}", b.text, refused=b.refused)
        else:
            assert step and b.kind == "text", b
            step = step._replace(replies=(*step.replies, b.text.rstrip("\n")))
    if step:
        yield step


def first_session() -> Iterator[Step]:
    path = "doc/GETTING-STARTED.md"
    every = blocks(path)
    assert [b.kind for b in every] == ["sh", "sh", "sh", "sh", "text"], "the guide has other blocks now"
    tools = "\n".join(line for line in every[0].text.splitlines() if not line.startswith(("git clone", "cd "))) + "\n"
    yield Step(f"{path}: tools", tools, ("leanprover/lean4:v4.36.0", "Lean (version 4.36.0", "Lake version"))
    yield Step(f"{path}: first example", every[2].text, ("has a result: 1", "this value is excluded", "this value is excluded", "has a result: 2", "no result at this input"))
    yield Step(f"{path}: the query itself", every[3].text, ("has a result: 1", every[4].text.rstrip("\n"), "has a result: 1,", "has a result: 1000000"))
    asked = "#logic_neg_find (changing := hi) between.replyAny at31 full"
    assert asked in (ROOT / path).read_text()
    yield Step(f"{path}: how much is missing", f"echo '{asked}' >> /tmp/Find.lean\nlake env lean /tmp/Find.lean\n", ("hi: exactly 2 more is enough (3)",))


def tutorial() -> Iterator[Step]:
    path = "doc/TUTORIAL.md"
    every = blocks(path)
    kinds = ["sh", "lean", "sh", "lean", "lean", "sh", "lean", "lean", "lean", "text", "lean", "text"]
    assert [b.kind for b in every] == kinds, "the tutorial has other blocks now"
    file, hours = '"$work/FirstQuery.lean"', '"$work/Hours.lean"'
    lean = f"lake env lean {file}\n"

    def insert(text: str) -> str:
        return f"sed -i '/^end FirstQuery$/d' {file}\ncat >> {file} <<'LEAN'\n{text}\nend FirstQuery\nLEAN\n"

    def more(text: str) -> str:
        return f"cat >> {hours} <<'LEAN'\n{text}LEAN\nlake env lean {hours}\n"

    yield Step(f"{path}: 1", every[0].text, ("has a result: 1", "this value is excluded", "no result at this input"))
    yield Step(f"{path}: 1, another question", insert(every[1].text) + every[2].text, ("has a result: 2", "this value is excluded"))
    changed = f"sed 's/between.input 2 2) *$/between.input 4 3)/' {file} > \"$work/Changed.lean\"\nlake env lean \"$work/Changed.lean\"\n"
    yield Step(f"{path}: 1, other endpoints", changed, ("no result at this input", "no result at this input", "this value is excluded"))
    yield Step(f"{path}: 2", insert(every[3].text) + lean, ("depends on axioms: [propext, Quot.sound]",))
    wrong = f"sed 's/(.ofNat 2) :=$/(.ofNat 4) :=/; s/graph_iff 1 3 2)/graph_iff 1 3 4)/' {file} > \"$work/Wrong.lean\"\nlake env lean \"$work/Wrong.lean\"\n"
    yield Step(f"{path}: 2, negative control", wrong, ("error",), refused=True)
    yield Step(f"{path}: 3", insert(every[4].text) + lean, ("no result at this input", "budget cut at stage 0", "has a result: 1", "budget cut at stage 0"))
    yield Step(f"{path}: 4", every[5].text, ("certified: no result at this input", "has a result: 5", "unanswered"))
    ask = f"lake build Cleap.Bridge.NegFind\nsed -i '1i import Cleap.Bridge.NegFind' {hours}\n"
    yield Step(f"{path}: 4, the query", ask + more(every[6].text), ("no result at this input, since", "5 ≤ a + b", "a ≤ 1", "b ≤ 1"))
    yield Step(f"{path}: 4, one total", more(every[7].text), ("this value is excluded", "the requested value: 7 ≤ a + b"))
    yield Step(f"{path}: 4, how much is missing", more(every[8].text), (every[9].text.rstrip("\n"),))
    yield Step(f"{path}: 4, how much is excluded", more(every[10].text), ("certified: no result at this input", every[11].text.rstrip("\n")))


def steps() -> list[Step]:
    desk = [s for n in ("lu6", "lu7") for s in (*printed(f"scripts/{n}/TRY.md", "<!-- section -->"), *printed(f"scripts/{n}/ANSWERS.md", "# Answers"))]
    build = Step("first build of the desk sessions", "lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen\n")
    again = build._replace(name="the same build again")
    choice = [*printed("scripts/lu9/CHOICE.md", "<!-- section -->"), *printed("scripts/lu9/ANSWERS.md", "# Answers")]
    fix = [*printed("scripts/lu10/FIX.md", "<!-- section -->"), *printed("scripts/lu10/ANSWERS.md", "# Answers")]
    both = [*printed("scripts/lu11/TOGETHER.md", "<!-- section -->"), *printed("scripts/lu11/ANSWERS.md", "# Answers")]
    own = [*printed("scripts/lu12/OWN.md", "<!-- section -->"), *printed("scripts/lu12/ANSWERS.md", "# Answers")]
    nearest = [*printed("scripts/lu13/NEAREST.md", "<!-- section -->"), *printed("scripts/lu13/ANSWERS.md", "# Answers")]
    repair = [*printed("scripts/lu14/REPAIR.md", "<!-- section -->"), *printed("scripts/lu14/ANSWERS.md", "# Answers")]
    return [*first_session(), *tutorial(), build, again, *desk, *printed("scripts/lu8/REPAIRS.md", "# "), *choice, *fix, *both, *own, *nearest, *repair]


def script() -> str:
    """One shell for all steps, as a reader has it. A step that fails doesn't end the script."""
    every = steps()
    assert not any("'" in s.name for s in every), "a quoted name ends the quotes of the script"
    head = "work=$(mktemp -d scripts/PracticeXXXXXXXX)\ntrap 'rm -r \"$work\"' EXIT\n"
    first = re.compile(r"^work=\$\(mktemp.*\necho \"\$work\"\n", re.M)
    return head + "".join(f"echo '{START}{s.name}'\nSECONDS=0\n(\nset -e\n{first.sub('', s.shell)}) 2>&1\necho \"{STOP}$? after $SECONDS s\"\n" for s in every)


def missing(said: str, wanted: tuple[str, ...]) -> list[str]:
    """The replies that weren't said, or not in this order."""
    lost: list[str] = []
    at = 0
    for reply in wanted:
        found = said.find(reply, at)
        if found < 0:
            lost.append(reply)
        else:
            at = found + len(reply)
    return lost


def judge(out: str) -> bool:
    every = steps()
    said = out.split(START)[1:]
    good = 0
    for s, text in zip(every, said):
        name, rest = text.split("\n", 1)
        assert name == s.name, (name, s.name)
        body, _, end = rest.rpartition(STOP)
        code, _, seconds = end.split("\n")[0].partition(" after ")
        lost = missing(body, s.replies)
        ok = bool(code) and (code != "0") == s.refused and not lost
        good += ok
        print(f"{'ok  ' if ok else 'BAD '} {seconds or 'no end':>8}  {len(s.replies):2} replies  {name}")
        for reply in lost:
            print(f"  NOT SAID: {reply}")
        if not ok and not lost:
            print(body[-1500:])
    total = sum(len(s.replies) for s in every)
    print(f"{good} of {len(every)} steps as printed, with {total} replies")
    return good == len(every)


def filled(people: int, empty: int) -> bool:
    """Whether some buses have a seat for everybody and at most `empty` seats too many."""
    return any(people <= 49 * s + 57 * b <= people + empty for s in range(people // 49 + 2) for b in range(people // 57 + 2))


class Cover(NamedTuple):
    """Shifts of Ada and Ben, or days of the agency."""

    ada: int
    ben: int
    agency: int


def covers(hours: int, grant: int) -> set[Cover]:
    """All ways to cover the hours and spend the grant exactly, with own people or with the agency."""
    own = {Cover(a, b, 0) for a in range(grant // 95 + 1) for b in range(grant // 130 + 1)}
    days = {Cover(0, 0, d) for d in range(grant // 250 + 1)}
    return {c for c in own | days if 95 * c.ada + 130 * c.ben + 250 * c.agency == grant and 4 * c.ada + 6 * c.ben + 8 * c.agency >= hours}


def longest(grant: int) -> int:
    """The largest number of hours that the grant can cover, or -1 where nothing costs exactly that."""
    return max((4 * c.ada + 6 * c.ben + 8 * c.agency for c in covers(0, grant)), default=-1)


OFFERS = (3, 5, 8, 12, 15, 20, 24, 30)


def boxes(size: int) -> set[int]:
    """The counts: full boxes of 6, at most three, or of 10, at most two, which count double."""
    return {x for x in range(1, 4) if 6 * x == size} | {2 * x for x in range(1, 3) if 10 * x == size}


def offer(size: int) -> set[int]:
    """Full boxes of 6, at most three, or of 10, at most four, of which every second one is free."""
    return {x for x in range(1, 4) if 6 * x == size} | {(x + 1) // 2 for x in range(1, 5) if 10 * x == size}


def games(seats: int) -> set[int]:
    """The players: two equal teams, or one team and the host."""
    return {players for team in range(1, seats + 1) for players in (2 * team, team + 1)}


def playing(seats: int) -> set[int]:
    """Two equal teams, or three of which one person is the referee."""
    return {players for team in range(1, seats + 1) for players in (2 * team, 3 * team - 1)}


def bags(apples: int, pears: int) -> set[int]:
    """The numbers of bags, up to 40: a red one holds 2 apples and 1 pear, a green one 1 apple and 2 pears."""
    return {r + g for r in range(21) for g in range(21) if apples <= 2 * r + g and pears <= r + 2 * g}


def facts() -> Iterator[tuple[str, bool]]:
    yield "200 people need 4 empty seats", [e for e in range(5) if filled(200, e)] == [4]
    yield "200 people, no seat empty: 204 and 196 are the nearest", [n for n in range(196, 206) if filled(n, 0)] == [196, 204]
    yield "2687 people don't work, 2686 and 2688 do", [n for n in range(2686, 2689) if filled(n, 0)] == [2686, 2688]
    yield "1000 euros: four agency days are the only way", covers(20, 1000) == {Cover(0, 0, 4)}
    yield "390 euros: too little for 20 hours, whoever comes", max(h for h in range(40) for g in range(391) if covers(h, g)) < 20
    yield "500 euros: only the agency can spend them, for 16 hours", covers(0, 500) == {Cover(0, 0, 2)} and not covers(17, 500)
    yield "3435 euros: 17 and 14 shifts are the only way", covers(20, 3435) == {Cover(17, 14, 0)}
    yield "of 475, 480 and 510 euros only 480 doesn't work", [bool(covers(20, g)) for g in (475, 480, 510)] == [True, False, True]
    yield "4110 euros: 20 and 17 shifts, also for 180 hours", Cover(20, 17, 0) in covers(180, 4110)
    yield "4110 euros aren't whole agency days", not any(c.agency for c in covers(0, 4110))
    yield "five shifts cost at most 650 euros, five agency days more than 1000", 5 * max(95, 130) == 650 and 5 * 250 > 1000
    yield "an offer for 25 hours, none for 31 without the ninth, none for 41 with it", max(OFFERS) == 30 and 31 <= max(*OFFERS, 40) < 41
    yield "Ada alone, 20 hours in at most 6 shifts: 5 or 6", [n for n in range(30) if 20 <= 4 * n and n <= 6] == [5, 6]
    yield "Ada alone, 20 hours: 5 shifts at least", min(m for m in range(30) if any(20 <= 4 * n for n in range(m + 1))) == 5
    yield "20 hours: 485 and 510 euros are the nearest to 500, and 515 doesn't work", [g for g in range(485, 516) if covers(20, g)] == [485, 510]
    yield "4345 euros cover 194 hours at most, 3435 euros 152", (longest(4345), longest(3435)) == (194, 152)
    yield "40 hours: 995 and 1005 euros are the nearest to 1000", [g for g in range(995, 1006) if covers(40, g)] == [995, 1005]
    yield "1000 euros cover 32 hours at most", longest(1000) == 32
    five = [g for g in range(3000) if any(sum(c) == 5 for c in covers(20, g))]
    yield "5 shifts or days: 650 and 1250 euros are the nearest to 1000", (max(g for g in five if g < 1000), min(g for g in five if g >= 1000)) == (650, 1250)
    sizes = range(100)
    yield "boxes: 6 and 10 are the nearest sizes to 8", [s for s in range(6, 11) if boxes(s)] == [6, 10]
    yield "boxes: 18 is the only size for the count 3, none has 5, and 10 and 12 have 2", [[s for s in sizes if n in boxes(s)] for n in (3, 5, 2)] == [[18], [], [10, 12]]
    yield "the offer: 2 for 12 things, 1 for 20, none for 8", [offer(s) for s in (12, 20, 8)] == [{2}, {1}, set()]
    yield "the offer: 20 and 30 are the nearest sizes to 25", [s for s in range(20, 31) if offer(s)] == [20, 30]
    yield "the order: of 3 to 7 pieces only 3 and 7", [n for n in range(3, 8) if n <= 3 or 7 <= n] == [3, 7]
    yield "the order: 5 pieces need 5 on the shelf, or a lot of 5", min(s for s in sizes if 5 <= s) == 5 and max(lot for lot in sizes if lot <= 5) == 5
    yield "3765 euros: a plan for 168 hours, none for 169 or more", longest(3765) == 168
    yield "the boxes: 20 things count 4", boxes(20) == {4}
    yield "the games: 2, 3 and 4 players with 2 seats", games(2) == {2, 3, 4}
    yield "the games: with 4 seats 8 players and not 7", 8 in games(4) and 7 not in games(4)
    yield "the games: 7 players need 6 seats, 10 need 5", [min(s for s in sizes if n in games(s)) for n in (7, 10)] == [6, 5]
    yield "everybody brings a friend: 6 players need 3 seats", [s for s in range(1, 6) if any(6 in (team + 1, 2 * team) for team in range(1, s + 1))] == [3, 4, 5]
    yield "a referee: 5, 8 and 5 seats are the nearest to 4 for 14, 16 and 10 players", [min(s for s in sizes if n in playing(s)) for n in (14, 16, 10)] == [5, 8, 5]
    yield "a referee: three teams never give 16 or 10 players", all(3 * team - 1 not in (16, 10) for team in sizes)
    yield "one bag: for 2 apples or 2 pears, not for both", [1 in bags(*n) for n in ((2, 0), (0, 2), (2, 2))] == [True, True, False]
    yield "3 bags: with 5 pears 4 apples at most, with 6 apples 3 pears at most", (max(a for a in range(20) if 3 in bags(a, 5)), max(p for p in range(20) if 3 in bags(6, p))) == (4, 3)
    yield "6 apples and 5 pears: 4 bags at least, though each alone needs 3", (min(bags(6, 5)), min(bags(6, 0)), min(bags(0, 5))) == (4, 3, 3)
    yield "3 bags never hold 7 apples", not any(3 in bags(7, p) for p in range(20))
    yield "the weight: 3 kilos are a result for 3 and not for 5", [any(n <= 2 * m + b == 3 for m in range(4) for b in range(4)) for n in (3, 5)] == [True, False]
    yield "7 players in two teams that differ, with 4 seats", any(a + b == 7 for a in range(1, 5) for b in range(1, 5))


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["script"]:
            print(script(), end="")
        case ["judge", file]:
            sys.exit(not judge(Path(file).read_text()))
        case ["run"]:
            out = subprocess.run(["bash", "-c", script()], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=False).stdout
            sys.exit(not judge(out))
        case ["plans"]:
            every = list(facts())
            print("\n".join(f"{'right' if ok else 'WRONG'}: {what}" for what, ok in every))
            sys.exit(not all(ok for _, ok in every))
        case _:
            sys.exit(__doc__)
