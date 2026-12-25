#!/usr/bin/env python3
"""Step I41: the four landed changes that share the two lists, #633 beside them, and the made-up changes that must stay apart."""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Final

import reconcile as r            # first: it says where the others are
import integrate
import preflight as pf
from reconcile import EXAMPLES, IMPORTS, Member, Refusal, Store, Why

BASE: Final = "07edb7d146ddfeb8934ed9388b44ae850bf3646d"             # `main` just before the first of them landed
AFTER_TWO: Final = "b560355ec5c47254d88c655db53b2a0f603e171f"        # `main` when #632 and #634 had landed, one after the other
# The heads that were reviewed, before the queue refreshed them.
HEADS: Final[Mapping[int, str]] = {632: "78290d2cc1", 634: "2dba9e5db2", 636: "c13135cf78", 639: "5a86b22bd6"}
ALONE: Final = (633, "19500c43e7")

EVEN: Final = "Cleap/Bridge/M36Even.lean"
EVEN_ENTRY: Final = "Audit/examples/Cleap.Bridge.M36Even.entry"
CLIENT: Final = "Cleap/Bridge/M21Client.lean"                        # what #636 and #639 both import


def listed(s: Store, commit: str) -> str:
    """The commit as its author would hand it in: with the lists that the base's generator writes for it."""
    return s.commit(s.generate(commit, s.name(BASE), pf.INVENTORY_WRITES).tree, [s.name(f"{commit}^")], "with its lists")


def module(name: str, text: str) -> dict[str, str | None]:
    return {f"{name.replace('.', '/')}.lean": text, f"Audit/examples/{name}.entry": "a made-up module of step I41\n"}


@dataclass(frozen=True)
class Control:
    name: str
    why: Why
    heads: Callable[[Store], tuple[str, ...]]        # the made-up change, or two of them


def appended(s: Store, rev: str, path: str, text: str) -> dict[str, str | None]:
    return {path: s.text(rev, path) + text}


def extra_import(s: Store) -> tuple[str, ...]:
    head = s.name(HEADS[639])
    return (s.edit(head, appended(s, head, IMPORTS, "import Cleap.Std.Prod\n")),)


def extra_line(s: Store) -> tuple[str, ...]:
    """A reason that the entry file doesn't give."""
    head = s.name(HEADS[639])
    old = next(l for l in s.text(head, EXAMPLES).splitlines() if "Cleap.Bridge.M36Even," in l)
    return (s.edit(head, {EXAMPLES: s.text(head, EXAMPLES).replace(old, old.replace('"),', ', by hand"),'))}),)


def forgotten_line(s: Store) -> tuple[str, ...]:
    return (s.edit(s.name(BASE), module("Cleap.Bridge.I41Made", "import Cleap.Bridge.M29Range\n")),)


def missing_entry(s: Store) -> tuple[str, ...]:
    return (s.edit(s.name(HEADS[639]), {EVEN_ENTRY: None}),)


def twice_the_same(s: Store) -> tuple[str, ...]:
    """The same module and entry from two changes. Git merges them without a word."""
    one = listed(s, s.edit(s.name(BASE), module("Cleap.Bridge.I41Made", "import Cleap.Bridge.M29Range\n")))
    two = listed(s, s.edit(s.name(BASE), {**module("Cleap.Bridge.I41Made", "import Cleap.Bridge.M29Range\n"), "doc/trace/I41MADE.md": "# made up\n"}))
    return one, two


def second_category(s: Store) -> tuple[str, ...]:
    """An entry for a module that the hand list calls a fixture."""
    return (listed(s, s.edit(s.name(BASE), {"Audit/examples/Cleap.Tests.P17Fault.entry": "\n"})),)


def generator(path: str) -> Callable[[Store], tuple[str, ...]]:
    return lambda s: (s.edit(s.name(BASE), appended(s, BASE, path, "-- made up\n")),)


def fixture_list(s: Store) -> tuple[str, ...]:
    return (listed(s, s.edit(s.name(BASE), module("Cleap.Bridge.E5Fixtures.I41Made", "import Cleap.Bridge.M29Range\n"))),)


def one_source(s: Store) -> tuple[str, ...]:
    """Two edits at the two ends of one file. Git merges them without a conflict."""
    text = s.text(BASE, CLIENT)
    first, rest = text.split("\n", 1)
    return s.edit(s.name(BASE), {CLIENT: text + "-- at the end\n"}), s.edit(s.name(BASE), {CLIENT: f"{first}\n-- near the top\n{rest}"})


def built_on(s: Store) -> tuple[str, ...]:
    return s.name(HEADS[639]), s.edit(s.name(BASE), appended(s, BASE, CLIENT, "-- at the end\n"))


CONTROLS: Final = (
    Control("an extra import written by hand", Why.LISTS, extra_import),
    Control("a reason altered in the list only", Why.LISTS, extra_line),
    Control("an entry whose lines were never generated", Why.LISTS, forgotten_line),
    Control("a module without its entry", Why.TREE, missing_entry),
    Control("an entry for a module of another category", Why.TREE, second_category),
    Control("one module and entry from two changes, byte for byte the same", Why.OVERLAP, twice_the_same),
    Control("the generator: `Audit/Inventory.lean`", Why.GENERATOR, generator("Audit/Inventory.lean")),
    Control("the generator: `Cleap/Category.lean`", Why.GENERATOR, generator("Cleap/Category.lean")),
    Control("an audit policy: `Cleap/Bridge/AuditAll.lean`", Why.ALONE, generator("Cleap/Bridge/AuditAll.lean")),
    Control("a registration fixture, so the third generated list", Why.LISTED, fixture_list),
    Control("two edits of one source that git merges", Why.OVERLAP, one_source),
    Control("an edit of a module that the other change imports", Why.DEPENDS, built_on),
)


def tried(s: Store, heads: tuple[str, ...]) -> tuple[Refusal, ...]:
    """What the study says of these changes together: the refusals, or () when they may be joined."""
    base = s.name(BASE)
    out: list[Refusal] = []
    members: list[Member] = []
    for n, head in enumerate(heads, 1):
        m = r.prepare(s, base, n, head)
        if isinstance(m, Member):
            members.append(m)
        else:
            out += m
    if out or len(members) < 2:
        return tuple(out)
    joined = r.union(s, base, members)
    return joined if isinstance(joined, tuple) else ()


def git_alone(s: Store, heads: tuple[str, ...]) -> tuple[bool, bool]:
    """Were git's merge and a run of the generator the only guards: do they stay silent? Whether a conflict outside the two
    lists shows, and whether the generator complains of the merged tree once it has written."""
    base = tip = s.name(BASE)
    silent = True
    for head in heads:
        merge = integrate.text_merge([tip, head], s.path)
        silent &= merge.conflicted <= r.WHITELIST
        lists = s.tree(tip)
        tip = s.commit(s.changed(merge.tree, {p: lists[p] for p in r.WHITELIST}), [tip, head], "git alone")
    return silent, not s.generate(tip, base).complaints
