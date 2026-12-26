#!/usr/bin/env python3
"""Step REP43: fixed orders and clients that choose, computed again without Lean.

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP43.md. The theorems are in Cleap/Tests/REP43Three.lean.
This program shares no code with them. It

1. runs the pieces of each group for every list of alternatives up to a length at which every run ends, and compares the
   orders in which they differ with the group;
2. does the same for clients that choose their next question, all that ask two questions at most and a fixed random
   sample of the longer ones: such a client may see a difference only if its path under the usual answers is in the group;
3. finds the least families that meet every group, by going through all of them.

Fields are the numbers 0 to 2, and the result is RES. An order is (fields before the result, fields after it).
"""
from __future__ import annotations

import random
from collections.abc import Callable, Iterator
from itertools import combinations, permutations, product
from typing import Final, NamedTuple, Optional, Union

Order = tuple[tuple[int, ...], tuple[int, ...]]


class See(NamedTuple):
    """A look at a coin of the environment."""
    coin: int
    no: "Field"
    yes: "Field"


class Ask(NamedTuple):
    """A piece that asks for a field and ignores its value."""
    field: int
    then: "Piece"


class Toss(NamedTuple):
    """A piece that tosses a coin of its own."""
    no: "Piece"
    yes: "Piece"


class Question(NamedTuple):
    """A client that asks for a bit, and goes on by the answer. None stops."""
    bit: int
    no: "Client"
    yes: "Client"


Field = Union[bool, See]
Piece = Union[bool, Ask, Toss]
Client = Optional[Question]
Run = Optional[tuple[tuple[bool, ...], int]]

FIELDS: Final = (0, 1, 2)
RES: Final = 3
MAX_COINS: Final = 9


def wait(*coins: int) -> Field:
    """A field that is true, after these coins."""
    field: Field = True
    for coin in reversed(coins):
        field = See(coin, field, field)
    return field


def then(*steps: Union[int, str], end: bool = False) -> Piece:
    """A piece that asks for fields and tosses ("o") in this order."""
    piece: Piece = end
    for step in reversed(steps):
        piece = Toss(piece, piece) if isinstance(step, str) else Ask(step, piece)
    return piece


def run(fields: list[Field], piece: Piece, client: Client, alternatives: tuple[bool, ...]) -> Run:
    """The answers with the number of alternatives left, or None if the list ends first."""
    known: dict[int, bool] = {}
    result: Optional[bool] = None
    at = 0

    def look(field: int) -> Optional[bool]:
        nonlocal at
        tree = fields[field]
        while isinstance(tree, See):
            if tree.coin not in known:
                if at == len(alternatives):
                    return None
                known[tree.coin] = alternatives[at]
                at += 1
            tree = tree.yes if known[tree.coin] else tree.no
        return tree

    seen: list[bool] = []
    while client is not None:
        answer: Optional[bool]
        if client.bit != RES:
            answer = look(client.bit)
        else:
            assert result is None, "a client asks for each bit once"
            while not isinstance(piece, bool):
                if isinstance(piece, Ask):
                    if look(piece.field) is None:
                        return None
                    piece = piece.then
                else:
                    if at == len(alternatives):
                        return None
                    piece = piece.yes if alternatives[at] else piece.no
                    at += 1
            answer = result = piece
        if answer is None:
            return None
        seen.append(answer)
        client = client.yes if answer else client.no
    return tuple(seen), len(alternatives) - at


def fixed(bits: tuple[int, ...]) -> Client:
    client: Client = None
    for bit in reversed(bits):
        client = Question(bit, client, client)
    return client


def bits_of(order: Order) -> tuple[int, ...]:
    return (*order[0], RES, *order[1])


ORDERS: Final[list[Order]] = [(g, t) for k in range(4) for g in combinations(FIELDS, k)
                              for m in range(4 - k) for t in permutations([f for f in FIELDS if f not in g], m)]


def lists(length: int) -> Iterator[tuple[bool, ...]]:
    for n in range(length + 1):
        yield from product((False, True), repeat=n)


def differ(fields: list[Field], one: Piece, two: Piece, client: Client, coins: int) -> bool:
    return any(run(fields, one, client, ks) != run(fields, two, client, ks) for ks in lists(coins))


def two(a: int, b: int, c: int) -> frozenset[Order]:
    return frozenset({((), (a, b)), ((), (c, a, b)), ((), (a, c, b)), ((), (a, b, c))})


def one(g: tuple[int, ...], a: int, m: int) -> frozenset[Order]:
    return frozenset({(g, (a,)), (g, (a, m)), (g, (m, a))})


class Case(NamedTuple):
    """A group, the environment, the two pieces, and the largest number of coins in a run."""
    group: frozenset[Order]
    fields: list[Field]
    one: Piece
    two: Piece
    coins: int


def place(roles: tuple[int, int, int], *fields: Field) -> list[Field]:
    """The fields, given in the order of their roles."""
    out: list[Field] = [True, True, True]
    for name, field in zip(roles, fields):
        out[name] = field
    return out


def hidden(i: int, late: bool, no: Piece, yes: Piece) -> Piece:
    """`first` and `last` of step REP29: once the field `i` is known, one goes on by the first toss, one by the second."""
    if late:
        inner = Toss(Ask(i, no), Ask(i, yes))
        return Toss(inner, inner)
    return Ask(i, Toss(Toss(no, no), Toss(yes, yes)))


def hide(hides: tuple[int, ...], late: bool, no: Piece, yes: Piece) -> Piece:
    """The difference of two pieces, shown only to a client that asked for all of these fields before the result."""
    if len(hides) == 1:
        return hidden(hides[0], late, no, yes)
    return hidden(hides[0], late, hide(hides[1:], False, no, yes), hide(hides[1:], True, no, yes))


def cases() -> list[Case]:
    s, u, w, z = range(4)
    out = [Case(frozenset({((), ())}), [wait(0)] * 3, then(0), then(), 2)]
    for a, b, c in permutations(FIELDS):
        roles = (a, b, c)
        out.append(Case(two(a, b, c), place(roles, wait(s, u), See(
            s, See(u, wait(w), See(w, wait(z), True)), See(w, wait(u), See(u, wait(z), True))), wait(s)),
            then(c, "o"), then("o", c), 6))
        out.append(Case(one((), a, b), place(roles, See(s, wait(u), wait(u, w)), wait(s), wait(u, w)),
                        then(b, "o"), then("o", b), 5))
        out.append(Case(one((a,), b, c), place(roles, wait(s), See(u, True, wait(w)), wait(u)),
                        then(a, c, "o"), then("o", c, a), 5))
        if b < c:
            by_toss = Toss(then(a), then(b))
            out.append(Case(frozenset({((a,), ())}), place(roles, wait(s), wait(u, s), wait(u, s)),
                            Toss(by_toss, by_toss), Ask(a, Toss(then("o"), then(b, "o"))), 5))
        if a < b:
            no, yes = then(c), then()
            out.append(Case(frozenset({((a, b), ())}), [wait(0), wait(1), wait(2)],
                            hide((a, b), False, no, yes), hide((a, b), True, no, yes), 7))
            no, yes = then(c, "o"), then("o", c)
            out.append(Case(frozenset({((a, b), (c,))}), place(roles, wait(0), wait(1), See(2, False, True)),
                            hide((a, b), False, no, yes), hide((a, b), True, no, yes), 8))
    no, yes = then(), then(end=True)
    out.append(Case(frozenset({(FIELDS, ())}), [wait(0), wait(1), wait(2)],
                    hide(FIELDS, False, no, yes), hide(FIELDS, True, no, yes), MAX_COINS))
    return out


def clients(bits: tuple[int, ...], depth: int) -> Iterator[Client]:
    """All clients that ask `depth` questions at most."""
    yield None
    if depth > 0:
        for bit in bits:
            rest = [*clients(tuple(b for b in bits if b != bit), depth - 1)]
            yield from (Question(bit, no, yes) for no in rest for yes in rest)


def any_client(bits: tuple[int, ...], choose: random.Random) -> Client:
    if not bits or choose.random() < 0.05:
        return None
    bit = choose.choice(bits)
    rest = tuple(b for b in bits if b != bit)
    return Question(bit, any_client(rest, choose), any_client(rest, choose))


def usual_order(client: Client) -> Optional[Order]:
    """The order on the path where fields answer true and the result false; None if the result isn't asked for."""
    path: list[int] = []
    while client is not None:
        path.append(client.bit)
        client = client.no if client.bit == RES else client.yes
    if RES not in path:
        return None
    at = path.index(RES)
    return tuple(sorted(path[:at])), tuple(path[at + 1:])


def chooses(client: Client) -> bool:
    return client is not None and (client.no != client.yes or chooses(client.no))


def least(groups: list[frozenset[Order]], members: list[Order]) -> tuple[int, int]:
    """The size of the least families among these orders that meet the groups, and how many there are."""
    for size in range(len(members) + 1):
        found = sum(all(group & set(family) for group in groups) for family in combinations(members, size))
        if found:
            return size, found
    raise AssertionError("no family meets every group")


def check(ok: bool, what: Callable[[], str]) -> None:
    if not ok:
        raise AssertionError(what())


def main() -> None:
    table = cases()
    check(len(ORDERS) == 38 and len({case.group for case in table}) == 29, lambda: f"{len(ORDERS)}, {len(table)}")
    choose = random.Random(43)
    bits = (*FIELDS, RES)
    short = [*clients(bits, 2)]
    tried = seen = 0
    for case in table:
        found = {o for o in ORDERS if differ(case.fields, case.one, case.two, fixed(bits_of(o)), case.coins)}
        check(found == case.group, lambda: f"{sorted(case.group)}: {sorted(found)}")
        long = [any_client(bits, choose) for _ in range(400 if case.coins < 7 else 30)]
        for client in short + long if case.coins < 7 else long:
            if chooses(client):
                tried += 1
                if differ(case.fields, case.one, case.two, client, case.coins):
                    seen += 1
                    check(usual_order(client) in case.group, lambda: f"{client} sees {sorted(case.group)}")
    print(f"29 groups as proved; {tried} trials of clients that choose, {seen} see a difference, all on the usual path")
    # The groups with different fields before the result have no orders in common.
    total, number = 0, 1
    for g in sorted({o[0] for o in ORDERS}):
        for ends in (True, False):
            members = [o for o in ORDERS if o[0] == g and (o[1] == ()) == ends]
            size, found_ = least([case.group for case in table if case.group <= set(members)], members)
            total, number = total + size, number * found_
    print(f"the least families have {total} orders; there are {number}")
    check(total == 18, lambda: str(total))


if __name__ == "__main__":
    main()
