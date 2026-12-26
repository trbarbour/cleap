# Report: step REP41 (completions of nested finite values)

26 December 2026 · Claude for Timothy Barbour · Brief [REP41](../TASK-LEAN-AFTER-692.md) · Base `7377f536` · Lean 4.36.0 · New modules `Cleap/Bridge/REP41Types.lean`, `REP41Shared.lean`, `REP41Draws.lean` · Tests `Cleap/Tests/REP41Nested.lean` · Trace [REP41](../trace/REP41.md)

## 1. Answer

**Nesting needs nothing new.** For a finite type of any finite depth, the values that agree with a partial observation are counted by one recursion: add the alternatives of each unread place, and multiply over the fields of each constructor that was read (`count_obs`). The theorem compares this with a list of all values that has each value once.

**What prevents multiplication is a name with two or more values that two fields share.** With every unread place named, two fields can be combined freely exactly if each name in both has a type with at most one value (`independent_iff`). The count itself stays a product, but over the **names**, each taken once, and not over the fields (`count_pat`).

**Alternatives always add up, whatever the condition.** Only the products are at risk.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No search and no runtime appear in this step.

## 2. The model

* A type is a list of constructors, a constructor is a list of fields, and a field has a type again (`Ty`). Empty lists are allowed.
* A value is one constructor with values for its own fields (`Val`). The fields of the others don't exist, so nothing has to exclude them from a count.
* An observation (`Obs`) says of each type that it is unread, or names its constructor and then observes its fields. So a field can be observed only below the constructor that has it.

[REP28](REPORT-REP28.md)'s worlds are the records whose fields have constructors without arguments. The two listings are equal, in order (`all_flat`), so a count of assignments under any guard there is a count of values here (`satisfying_flat`).

**Consistency.** Two observations of one value combine by `Obs.meet`. A value agrees with the result exactly if it agrees with both (`meet_fits`). The combination is refused exactly if no value agrees with both, provided that every type inside has a value (`meet_none_iff`).

## 3. The rules

| Condition on the values | Alternatives | Fields |
| --- | --- | --- |
| any at all | sum (`countP_alt`) | a sum over the values of the first field (`countP_field`) |
| each field has its own condition | sum | product (`countP_apart`) |
| an observation without sharing | sum | product (`count_obs`) |
| an observation with named unread places | sum | product over the names, each once (`count_pat`) |

For two fields `p` and `q` of one constructor, this is exact (`count_pair`):

> count of `p` and `q` together × sizes of the names in both = count of `p` × count of `q`

So the product over fields counts each shared name once too often, wherever the name occurs and however deep.

**An alias to a field that may not exist** has no single pattern before the constructor is read. It is counted by one pattern for each constructor, and patterns that exclude each other add up (`count_family`).

## 4. The examples

The main type is `none | both (a : Opt) (b : Bool)`, where `Opt` is `none | some (c : Bool)`. It has depth two and seven values. The same counts are taken a second time over an ordinary Lean type with its own list (`listings`, `counts_apart`).

| Observation | Completions |
| --- | --- |
| nothing | 7 = 1 + 3 · 2 |
| `none` | 1 |
| `both _ _` | 6 |
| `both (some _) _` | 4 |
| `both none _` (an inactive child) | 2 |
| `both (some true) _` | 2 |
| `both (some x) x` (an alias that crosses fields and depths) | 2, where the product over the fields says 4 |
| `(x, both x y)` (a whole nested field shared) | 6, where the product says 18 |
| `(x, o)`, where `x = b` if `o` is `some b` | 2 + 2 of 6 |

One example goes deeper: an optional pair whose first part is the main type, at depth four (`deeper`).

## 5. Histories are another number

A program can draw the tag and the fields of all the constructors first. For the main type that gives 16 histories for the 7 values.

| Observation | completions | histories |
| --- | --- | --- |
| nothing | 7 | 16 |
| `none` | 1 | 8 |
| `both _ _` | 6 | 8 |
| `both (some _) _` | 4 | 4 |
| `both none _` | 2 | 4 |

A value's number of histories is the product of the ways to draw the fields that it doesn't have (`Val.weight`, `count_weight`). `none` has 8, `both none _` has 2 for each `b`, and the others have 1. An observation's histories are these weights added up over its completions (`count_histories`). No common factor turns one count into the other (`no_factor`).

## 6. Broken controls

| Broken | What happens | Test |
| --- | --- | --- |
| Multiply fields that share a name | 4 where 2 is right | `no_product` |
| A type without values, in `meet_none_iff` | two observations are accepted together, and nothing agrees with them | `empty_accepts` |
| A name without a value, in `count_pat` | the formula says 2 and no value agrees | `no_environment` |
| The same, in `independent_iff` | nothing agrees with either field, so they combine freely although they share a bit | `no_environment_free` |
| Patterns that overlap, in `count_family` | 8 where 4 is right | `overlap` |
| A condition that no pattern says: "the inner tag is `some`, or the bit is true" | 5 of 6, and it is no product of conditions on the two fields | `either_sum`, `either_no_product` |

## 7. Where it stops

* **Recursive types.** Cut at depth `n`, binary trees have 1, 2, 5, 26, 677 values, and the numbers pass every bound (`tree_grows`). So an unread recursive value has no count, and a count at a chosen depth depends on this choice.
* **Conditions that aren't patterns.** `countP_field` still gives the count, as a sum with a term for each value of the first field. That may cost as much as listing.
* **Patterns are given, not found.** No theorem turns a list of equalities between places into patterns. The example with the optional field does it by hand.
* **No runtime link.** The brief asks for none, and I claim none. REP37 has such a link for one level of bits in a PR that hadn't landed, and nothing here uses it.
* **Trusted:** Lean's kernel, and `Val` as the meaning of a description `Ty`.

## 8. Recommendation

If a later step links this count to the runtime, the paths should be compared with **patterns** and not with observations. A path's equality entries say which unread places have one name, and `share` counts each name once. I expect that this holds at every depth, but I haven't tried it. I propose no change to the library.

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,321 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. After the other checks, `check-forbidden.sh` asked for one word less in a header comment, and only it and the build were run again. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP41Nested
```

**Shared files changed:** none by hand. The four modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
