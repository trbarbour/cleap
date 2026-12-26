# Report: step REP47 (does each four-field deletion requirement have a witness?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP47](../TASK-LEAN-AFTER-726.md) · Base `2a558d59` · Lean 4.36.0 · Tests `Cleap/Tests/REP47Groups.lean` · Trace [REP47](../trace/REP47.md)

## 1. Answer

**Yes, each of them has one. So no family with fewer than 57 tests decides every client of four shared fields.**

The setting is that of REP29, REP32 and REP38. A closed program gives four bits, the *fields*, in any nesting. Two pieces with these fields free give a bit `y`, and a client shares both. An *order* `(g, y, t)` is a client that asks for the fields `g`, then `y`, then the fields `t`, its *tail*. Here a tail may have all the fields that are left. That makes 168 orders, where REP29 has 108.

The *group* of `g`, a field `m` and a word `u` over the other fields has the orders `(g, y, t)` whose tail `t` is `u` once `m` is taken out. For `u = ab` these are the tails `ab`, `mab`, `amb` and `abm`.

| Result | In Lean |
| --- | --- |
| For each of the 140 groups there are an environment and two pieces that a client tells apart in the orders of the group, and in no other of the 168 | `witness` |
| So every family of the 168 orders that decides has an order of each group | `forced` |
| Such a family has at least **57** orders | `least` |
| 20 orders are in every such family: `(g, y)` for each `g`, and `(g, y, a)` where `a` is the one field left | `always`, `always_count` |
| The groups force no more than 57: the review's 57 orders have one of each | `all_hit` |

**With an upper bound, 57 is the least number.** For four fields the condition of the [review](../REVIEW-LEAN-AFTER-726.md#a-candidate-that-can-be-checked-independently) says the same as "an order of each group". REP43 (PR 742) and REP46 (PR 766) each prove that it is enough. Neither was in `main` when this was written, and this step imports neither. So the sentence "a family of the 168 orders decides exactly if it has an order of each group" is not a theorem yet. Once either lands it takes a short proof (proposal P1).

**What this changes.** The review noted that its count is about its own condition only, and that a smaller family might decide. For four fields and these 168 orders that is now excluded.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The groups

```text
fields before y, how many ways   groups for each
0   1    1 alone + 4 fields m × 15 words over the other three
1   4    1 alone + 3 fields m ×  4 words over the other two
2   6    1 alone + 2 fields m ×  1 word over the other one
3   4    1 alone + 1 for the one field that is left
4   1    1 alone                                               140 in all
```

"Alone" is the order with nothing after `y`. The words of a group aren't empty: for the empty word the group would be `y` alone or `y` and then `m`, and the order `y` alone is forced already.

**The lower bound.** For a fixed `m` the groups of different words have no order in common, since a tail gives one word. So for each `g` take the first field that is left as `m`. That gives 16 + 4·5 + 6·2 + 4·2 + 1 = 57 disjoint groups (`blocks_facts`), and a deciding family has an order of each.

## 3. The witnesses

**Twelve are enough**, one for each number of fields before `y` and in the word. Ten are REP38's, and they stay right in the larger set of orders. Two are new.

* **One field before `y`, one in the word** (`v11`). REP38's witness for one field, behind another field.
* **No field before `y`, two in the word** (`v02`). This is the one that had to be searched for.

In the new witness every field looks at a coin `s` first. As in REP38 the pieces are "ask for `m` and toss" and "toss and ask for `m`". A client that asked for a field before sees no difference. Otherwise it sees one exactly if the later fields behave differently for the two values of `s`. After `y` the field `m` is known, so it may stand anywhere in the tail. This is why no witness of this kind sees less than a whole group.

What is left is a puzzle about the other fields. Two versions of them, one for each value of `s`, have to give the same tree of choices for every word but `u`. For `u = ab`:

| Field | for `s = 0` | for `s = 1` |
| --- | --- | --- |
| `a` | waits for coin 1 | the same |
| `b` | looks at coin 1. On 0 it waits for coin 2. On 1 it looks at coin 2, and on 0 of that waits for coin 3 | the same with coins 1 and 2 exchanged |
| `d` | waits for all coins | the same |

Alone, `b` gives the same tree in both versions, since a client doesn't see which coin was tossed. After `a` coin 1 is known, and the two versions differ. After `b` what `a` still has to do depends only on whether coin 1 is known, which comes out the same. And after `d` nothing is left to look at, so a word with `d` has the same tree in both versions, wherever `d` stands.

The search went through all pairs of fields that look at two or three coins and show nothing. With two coins there is none. With three there are 176 classes.

**Symmetry.** Only REP38's proved one is used: `Wit.move` gives the four labels any names in any nesting. The twelve witnesses are therefore checked against all 261 orders over the labels, with the fields before `y` in every order (`cases_only`).

## 4. Controls

* **Recovered:** REP38's witness for one field sees the same three orders among all 168 (`one_recovered`).
* **Complete tails matter:** REP38's witness for `(y, a, b, c)` differs in one of the 108 orders and in five of the 168 (`complete_seen`). So REP38's 84 and this 57 don't contradict each other. In the smaller set 80 orders are forced one by one, in the larger one only 20 are, as far as these witnesses go.
* **Adverse:** all orders but those of one group don't decide, for each of the 140 (`without_group`).
* **First failure:** if `b` looks at the coins in one order only, `v02` differs in no order at all.
* **A second reading:** `scripts/rep47/groups.py` uses the interpreter of `scripts/rep38/orders.py`, which shares no code with Lean. It searches for the new witness, runs the twelve in all 168 orders, and finds the same groups. It uses every name where at most one field comes first, and otherwise one naming for each kind.

## 5. Cost

`Cleap/Tests/REP47Groups.lean` takes about 100 seconds to build. A third of that is the twelve witnesses against 261 orders, and most of the rest goes over the groups in the five nestings. No executable procedure changes, and none should: the bound is about proofs by hand and about what one can still hope for.

## 6. What is left

* **P1. Join the two halves.** Once REP43 or REP46 is in `main`: a family of the 168 orders decides exactly if it has an order of each group, and 57 is the least number.
* **P2. Five fields.** The same construction needs, for each length of the word up to four, two versions of the fields that differ for that word only. The model has four coins, and it would need more. Whether such fields exist for five is open. The five-field question within REP29's orders stays with REP45.
* **Not covered:** clients that choose the next field by what they have seen (REP43 has a bound for these), results of other types than a bit, and clients that run the piece at each use.
* **Trust.** As in REP29, REP32 and REP38: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP47Groups
python3 scripts/rep47/groups.py      # about 25 seconds
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated. No production, CI, command or policy change.
