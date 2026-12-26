# Report: step REP37 (assignments of a type whose second constructor has two bits)

26 December 2026 · Claude for Timothy Barbour · Brief [REP37](../TASK-LEAN-AFTER-654.md) · Base `790d90cb` · Lean 4.36.0 · New modules `Cleap/Bridge/REP37World.lean`, `REP37Region.lean`, `REP37Runtime.lean`, `REP37Source.lean` · Tests `Cleap/Tests/REP37Worlds.lean` · Trace [REP37](../trace/REP37.md)

## 1. Answer

**The count works for this type, with a new link.** For a small language with unknowns of the type `none | two (a b : Bool)`, the shares of the answers `v` add up to the number of source assignments that give `v` (`count_ways`). It holds for every program of the language and every positive fuel. An unknown has five values. A path that read `none` stands for one of them, and one that read `two` and neither bit for four.

**The link of [REP28](REPORT-REP28.md) can't express it.** Its paths have no constructor with an argument. So as soon as a search has tried `two`, its premise fails in every one of its worlds (`before_fails`). Listing the two bits as choices of their own doesn't help: `none` then counts four times (`loose_counts`).

**What changed is the assignment, not the search.** An assignment now gives each choice a whole value, that is, a constructor with its bits. The bits of a constructor that wasn't taken don't occur in it. The share of a path is still a product over the choices, but the factor of a choice depends on the constructor that the path took.

**The first constructor that still doesn't fit** has an argument inside an argument (section 6).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The formula

A world lists the choices, each with the numbers of bits of its constructors. A bit is `[0, 0]`, and the new type is `[0, 2]`. The share of a path is the product of these factors, one for each choice.

| What the path says of the choice | Factor | For `[0, 2]` |
| --- | --- | --- |
| nothing | the sum of `2 ^ a` over the constructors | 5 |
| it has the constructor with `a` bits | 2 for each of these bits without an entry | `none`: 1. `two`: 4, 2 or 1 |
| it is equal to another choice | 1 | 1 |

An entry for a bit is either a value or an equality with another bit, in the same choice or elsewhere. Each halves the factor.

`region_share` proves that this product is the number of assignments that satisfy the path. `share_split` says that the factor of an unread choice is shared out among the runtime's branches: 5 = 1 + 4.

## 3. How it is proved

* **Assignments.** `all` lists them. `total_draw`: drawing one choice anew repeats each assignment once for every value. `total_flip`: changing one bit to the other value permutes the assignments, and does nothing where the bit isn't there.
* **The product.** `region_share` removes one entry of the path at a time. The order matters. Equalities between choices with arguments go first, since they also say that the bits are equal. Then the bits go, and last the constructors. An entry for a bit halves the count, because exactly one of an assignment and its flipped partner satisfies it.
* **The runtime.** `linkedTree_of_within`: a term that asks only for the choices of the world and the bits below them has a linked tree, at every fuel. If two choices with known constructors are made equal, the runtime makes their bits equal one by one, and that is linked too.
* **The source.** `lift_sem`: under any coherent valuation, the translation means what the source says for the values at the unknowns. So what a valuation claims about the bits of a `none` doesn't matter. `restrict_val` says the same of a single ID.

`searchAt_family` is REP28's count for any list of coherent valuations. This step and the earlier ones differ only in the list.

## 4. The examples

All are over one unknown `x`, or two, and all numbers come from `count_ways` (`assignments`). `apart` finds the same from the source's meaning, without a search.

| Program | gives `true` | gives `false` | refused |
| --- | --- | --- | --- |
| is `x` a `none`? | 1 | 4 | 0 |
| a guard that only `none` satisfies | 1 | 0 | 4 |
| `none`, or the first bit is true (the second isn't read) | 3 | 2 | 0 |
| `none`, or two equal bits (neither is read) | 3 | 0 | 2 |
| `x =:= y`, then is `x` a `none`? | 1 | 4 | 20 |
| both `two`, then `x =:= y`; `false` if either is `none` | 4 | 9 | 12 |
| both `two`, a bit of `x` equal to one of `y`, another fixed | 4 | 9 | 12 |

## 5. Four numbers

For "`none`, or two equal bits" (`four_numbers`):

| | one unknown of the type | a tag and two bits, all drawn first |
| --- | --- | --- |
| different results | 1 | 1 |
| answers with `true` in the search | 2 | 2 |
| what the shares count | 3 assignments of 5 | 6 histories of 8 |

A history has the two bits also where the tag says `none`. Dropping them maps eight records to five values, and four of the records to `none` (`restrict_fibres`). Because this isn't uniform, no common factor turns one count into the other (`no_factor`).

## 6. Where it stops

**An argument with arguments.** The world lists bits below its choices and nothing below those. A path that found a constructor with an argument one level down is linked in no world (`nested_fails`). For a finite type, this needs values of any finite depth and a formula by recursion over them. I expect no new idea there, but I haven't tried. A recursive type has no finite list of values, as REP31 said.

**Each premise broken on its own:**

| Premise | Without it |
| --- | --- |
| The world's list of constructors | With one bit for `two`, the tree isn't linked at any fuel (`wrong_arity`) |
| The path is well-scoped | A path with a bit of a `none` has the share 1 and may have no completion (`unscoped`). No search builds one |
| The result isn't an unread unknown | The answer `two a _ => a` is open. A reader that must name a bit files all four under `false` (`open_answer`) |
| The node budget sufficed | After two nodes the path for `two` still waits (`cut_short`) |

## 7. What isn't proved

* **No claim about the generator.** Three queries that `@[logic]` generated are translations of programs of this language, at every fuel (`translations`), each by its own proof.
* **`=:=` between two unknowns of the type is a guard of this language only.** The command refuses it for such a type, with an error that a test pins.
* **A pattern inside a pattern** costs the generated match a second unit of fuel. The language has a separate test instead. So such a query isn't its translation at one unit of fuel. In the example the answers agree at two (`nested_fuel`).
* **Unknowns are declared first**, before the body. One that is used only below `two` still multiplies the count of `none`, as any unread unknown does. Draws inside a branch are left out.
* **Values of the type aren't results.** A program returns a bit, and it can't write `two a b`.
* **Trusted:** Lean's kernel, and `Src.eval` with the list `Inputs.all` as the meaning of the source.

## 8. Recommendation

Keep this as a study, and use its `Linked` instead of REP28's if a later step counts over types with fields. It contains the earlier one: every path that was linked before is linked here, with the same share (`linked_widen`, `share_widen`). A product with several fields needs nothing new if the fields are bits. I propose no change to the library, since nothing in it reads a count yet.

## 9. Checks and reproduction

On the base above and again after merging `main` at `33310d40` (PR 695), all with success: `lake build --wfail` (2,323 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP37Worlds
```

**Shared files changed:** none by hand. The five modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
