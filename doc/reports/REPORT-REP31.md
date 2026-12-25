# Report: step REP31 (can REP28's link premise be derived from the source?)

25 December 2026 · Claude for Timothy Barbour · Brief [REP31](../TASK-LEAN-AFTER-625.md) · Base `c353322b` · Lean 4.36.0 · New modules `Cleap/Bridge/REP31Linked.lean`, `REP31Source.lean` · Tests `Cleap/Tests/REP31Links.lean` · Trace [REP31](../trace/REP31.md)

## 1. Answer

**Yes, for a small language of bits, at every fuel.** REP28 counts assignments by the paths of a search, under the premise `LinkedTree`: every map of the search tree has only decisions and equalities of the world's choices. REP28 computed this for one program and one fuel at a time. Now one theorem gives it for every program of the language and every fuel (`Src.lift_linked`).

The language has literals, variables, unknown bits, a draw among any number of literal bits, `<|>`, `let`, a match on a bit, `=:=` and `&>`. The translation uses the library's own `unify` and `ensure.L`.

**The count now ends at the source** (`Src.count_ways`). The source's meaning is the list of its results, one for each way to make its draws. It mentions no ID, no fuel and no search. The shares of the answers `v` add up to the number of ways that give `v`, under three premises that are apart from the link: no label is used twice, the result isn't an unread unknown, and the node budget sufficed. One unit of fuel is enough.

**Six queries that `@[logic]` generated for REP28 are translations of programs of this language**, at every fuel and supply (`translations`). So their trees are linked everywhere (`all_linked`), not only at the fuel that REP28 checked.

**The first constructor that doesn't fit is one with an argument.** A program that starts by narrowing an unknown number has a linked tree in no world (`unknown_number`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. How it is proved

The premise about a tree is replaced by one about the term. `Within W t` says that each choice of `t` is a choice of the world `W` with its number of alternatives and no arguments, that each unknown is a bit of `W`, and that each guard posts only tests and equalities of choices of `W`.

* `linkedTree_of_within`: such a term has a linked tree. The proof follows one step of the runtime's map. The representative of a choice is a choice of the world with as many alternatives (`canon_in`), so whatever the runtime adds is linked again.
* `test_within`, `ensure_within`, `unify_within`: the three operations stay within the world at every fuel. `lift_within` is then one induction over the source.
* `linkedTree_ref`: a generated type has the tree of its reference term.

## 3. The premises, each on its own

| Premise | Where it comes from | What fails without it |
| --- | --- | --- |
| **Link** | `lift_linked`: proved. The world needs one entry for each ID, no ID that is an argument, and all draws of the program | A draw left out: the tree isn't linked at any fuel, and the count says 1 where the assignments say 0 (`omitted`) |
| **Goodness** | `lift_good`: proved, with no premise at all | A term that asks for an argument that nobody introduced isn't good, and its tree isn't linked (`roots_needed`) |
| **Freshness** | `Fresh p`: decidable on the source. It gives one entry for each ID, and it makes the draws independent (`outcomes_eq`) | The translation is a different program. "Two bits differ" holds in 2 of 4 ways, and the search finds 0 (`reuse`) |
| **Reader** | `settled p`: computed on the source (`lift_settled`) | `let x := free; x` has one open answer. A reader that must name a bit says `false` twice, where each bit has one way (`open_answer`) |
| **Budget** | `budgetCut = false`: a fact about the run, not derived | After three nodes the path for `true` still waits, and the count says 0 for 1 (`cut_short`) |

**Freshness isn't needed for the link.** With one label for two draws, and that ID once in the world, the tree is linked at every fuel, and REP28's count is right. But it counts the translation, where the two draws have become one. So a checked link says nothing about whether the labels were right.

**Fuel isn't a premise of the link either.** Without fuel the tree is linked, and the count is right for a program that has no value yet. The path that was cut holds the missing ways: 2, of which one gives `true` later. `count_at` is the theorem for any fuel, and `count_ways` needs one unit.

**An unread draw may be left out** without breaking the link. The count is then one of a smaller world: 1 instead of 2 (`omitted_unread`). `count_ways` uses the program's own world, so it can't happen there.

## 4. The example

`let x := free; let y := free; let z := (false <|> true <|> true); let u := free;`
`(x =:= y) &> ((x =:= true) &> match y with | true => z | false => false)`

It has an alias, a fixed bit, a draw with three alternatives and a bit that nobody reads (`fixed_count`).

| Value | ways | answers | each stands for |
| --- | --- | --- | --- |
| `true` | 4 | 2 | 2 |
| `false` | 2 | 1 | 2 |
| refused by the guards | 18 | none | |

The world has 24 assignments. The first column comes from `count_ways`, and `fixed_apart` finds the same numbers from the list of outcomes, without a search. Each path has three entries, one of them the alias (`fixed_maps`).

## 5. The first constructor that doesn't fit

**A value with an argument.** For an unknown number, the runtime's alternatives are zero with arity 0 and successor with arity 1. `Linked` allows only arity 0. So the tree is linked in no world, whatever sizes the world gives and whatever the program does with the number afterwards. A successor also introduces an ID below the first one, and so on without end, so a finite world can't list them.

A type with finitely many values and arguments, such as a pair of bits, isn't excluded by this second reason. It would need a world whose IDs appear only after a decision, and a product formula for that. Neither is tried here.

A linear atom posts nothing in this search, which cuts there. `Within` allows it. The count then leaves out what lies behind the atom, as with any cut. The source language has no atoms.

## 6. What isn't proved

* **No claim about the generator.** `translations` covers six queries, each by its own proof. Two of them show that the generator simplifies: after `x` was read as `true` it writes `true` for `x`, and the source program here is written that way.
* **`pick` is written by hand.** It is one draw among several literals. The generated queries tied here use draws with two alternatives.
* **Labels are given.** `Fresh` checks them. No theorem says that a generator's labels are fresh.
* **One round.** Rounds repeat paths, so shares of different rounds must not be added.
* **No bound on the nodes** that a program needs, so the budget stays a premise.
* **Trusted:** Lean's kernel, and `Src.outcomes` as the meaning of the source. It evaluates a `let` lazily: a bound expression that fails does no harm if it isn't used.

## 7. Recommendation

Use `Within` where a later step needs REP28's count for a family of terms. It is a property of the term that each operation keeps, so a generator could emit its proof as it does for goodness. I don't propose to do so now: nothing in the library uses the count yet.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,254 jobs), `lake build --no-build --wfail`, `lake test` (43,058 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP31Links
```

**Shared files changed, all by additions:** `Audit/Library.lean` (two modules), one import each in `CleapTests.lean` and `Cleap/Bridge/E9Tests.lean`, and the generated lists. No production, CI, command or policy change.
