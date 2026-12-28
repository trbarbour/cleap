# Report: step REP120 (three common fields: the weight experiment)

27 December 2026 · Claude for Timothy Barbour · Brief REP120 in `doc/TASK-LEAN-AFTER-1147.md` (PR 1201) · Base `d93c6bfb5d2c939839168a3c88a18a8cc1e33ed6` (`main` with REP118) · Lean 4.36.0 · New modules `Cleap/Bridge/REP120{Pack,Make}.lean` · Tests `Cleap/Tests/REP120{Data,Kinds,Three}.lean` · Scripts `scripts/rep120/{kinds,weights}.py` · Trace [REP120](../trace/REP120.md)

## 1. Answer

**The experiment is recovered, corrected and mostly proved.** Two surplus lists `p` and `q` have three common fields, and each has four fields or more. Then the table for seven fields has three tight six-field faces.

* **The count was wrong.** The 430 choices are **85** kinds up to names and direction, not 113.
* **The weights exclude 60 of these 85.** 25 are left, as step REP112's first look said for the last number.
* **In Lean** (`left_kinds`): of the kinds with one linear order 63 are impossible and **47 are left**, or 24 up to direction. No premise is left. The other kinds have a cycle in their pairs, and step REP118 excludes all of them.

So three common fields are still open, but only for 47 explicit patterns. The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. From 430 to 85

By step REP62 there are six tight tables for six fields, up to names. Step REP74 lists the ways to put three faces together. The first face lacks the field `6` and has the names of its normal form. The other two have any names. Two faces go together if they agree on the tails without both missing fields.

A kind is a choice up to a renaming of all seven fields. Each of its three faces can be the first one, so it comes from three choices, unless a renaming turns the three faces round. Then the stabiliser has order 3, and there is one choice.

| Up to names | Kinds | Choices for each | Choices |
| --- | --- | --- | --- |
| one linear order of the fields | 110 | 3 | 330 |
| the pairs of the missing fields are a cycle | 28 | 3 | 84 |
| the same, and a renaming turns it round | 16 | 1 | 16 |
| **together** | **154** | | **430** |

Read backwards, 154 kinds become **85**: 59 linear ones (8 of the 110 are the same backwards) and 26 with a cycle.

**Why step REP112 had 113.** Its script sorted the fields by the number of pairs that each begins. In a cycle three fields have equal numbers, and the script took them in the order in which it met them. So one kind could count two or three times: 26 kinds counted as 54. The 59 linear ones were right. `kinds.py` tries all orders of such fields, and also repeats the old count.

## 3. What the weights exclude

The least surplus is a linear program: how much surplus, in fractions, makes the known tails complete? Over 2 means that two lists aren't enough. The numbers in this table are from a solver. The next section says what is proved.

| | Kinds | Excluded | Left |
| --- | --- | --- | --- |
| only the tails without one field, linear | 59 | 0 | 59 |
| only the tails without one field, cycle | 26 | 19 | 7 |
| all tails, linear | 59 | 35 | 24 |
| all tails, cycle | 26 | 25 | 1 |

* **The reported 43** were the kinds excluded by the tails without one field. These are the 19 above, counted more than once. All have a cycle. So the first look said nothing yet about the kinds that matter.
* **The reported 88 of 113** (in the notes, not in the report) are the 60 above.
* For linear kinds the least value excluded is 2.0209, and the greatest value left is 1.9348. So no kind is at the limit.
* The one kind with a cycle that is left has the value 1.7267. It needs step REP118, and with it four fields in each list.

## 4. What is proved

**In one order.** By step REP118 one renaming brings the three faces into normal form together. Then a face is a missing field `m` with the number `b` of one of the six tables. `Normal.fits`: two faces of a table never clash, and 628 of the 756 pairs do. `hints` has a pair of tails for each. The other 128 pairs give the 110 linear kinds (`kinds`, `sizes`).

**Weights.** Fifteen sets of whole numbers exclude 35 kinds by `Surplus.prune` (`no_cert`). Read backwards, these exclude 28 more (`no_back`).

| Sets | Missing fields | Kinds | Weights in a set | `s` |
| --- | --- | --- | --- | --- |
| 0 to 12 | 2, 3, 4 | 33 | 142 to 1,637 | 125 to 29,999 |
| 13 | 2, 3, 4 | 1 | 5,258 | 3,999 |
| 14 | 4, 5, 6 | 1 | 5,287 | 15,999 |

A set can do for several kinds, since only the known tails differ. The first thirteen use demands with five fields at most.

**`left_kinds`**: for any seven fields and at most two surplus lists, each with four fields or more and all with the same three fields, there is a listing `g` of the fields for which the table contains one of the 47 kinds in `left`. All pairs run along `g`. `seven` says it for 1,959 tails.

**One check for all sets.** Step REP112's check takes 25 s for one set with 984 tails. Here there are 13,699 tails and 15 sets. So the fifteen weights are digits of one number (`dig_sum`), and one way through the trie of all tails moves seven places in the trie of all demands along (`sync_iff`). The kernel needs 30 s for everything about the weights. It needs much longer if one theorem is about more than the tails with one first field, and I don't know why.

## 5. The 47 that are left

| Missing fields | Kinds | Left |
| --- | --- | --- |
| 2, 3, 4 (the middle) | 66 | 5 |
| 0, 1, 2 and 4, 5, 6 (one end) | 38 | 36 |
| 1 2 3, 1 2 4, 1 3 4, 2 3 5, 2 4 5, 3 4 5 | 6 | 6 |

The weights are strong if the common fields are in the middle. They say little if these are at one end: for three kinds the value is 0, so in fractions the known tails go together without any surplus.

This says nothing about whether such tables exist. It is a list of cases for a search, or for the sharper conditions of steps REP117 and REP119. Step REP119 finds nine places for three common fields. The table above has the same nine, and none of them is excluded altogether.

## 6. Evidence

| Check | Written from | Result |
| --- | --- | --- |
| Lean, sections 2 (linear kinds) and 4 | REP62, REP74, REP94, REP112, REP118 | proved |
| `kinds.py` | the six tables of `scripts/rep74/check.py`, any names | the counts of section 2; the same 110 kinds, 63 excluded and 47 left as in Lean |
| `weights.py` | the definitions, in whole numbers | the same 15 sets, with the same margins |
| `weights.py --find` | nothing stored but the lists of kinds | other weights for each of the 15 sets |
| `weights.py --values` | the linear program, all tails | exactly the 24 kinds left are at most 2 |

**Controls** in Lean. `wrong_set`: the weights of another set don't exclude a kind. `three_lists`: with three surplus lists none of the sets excludes anything. `left_light`: none of them excludes a kind that is left. A solver that fails, or that finds nothing above 2, excludes nothing: only the whole numbers count.

**Not in Lean:** the count of the 154 and 85 kinds with any names, and the values in fractions. The theorem doesn't need them.

## 7. What is left

* The 47 kinds. The two extra lists have at least one more field each, and their places give more faces with five fields (step REP119). The linear program with these faces is the obvious next try.
* Two common fields: 172 choices, not tried.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP120Three            # two minutes, after its imports
python3 scripts/rep120/kinds.py               # 15 seconds
python3 scripts/rep120/weights.py             # 10 seconds
python3 scripts/rep120/weights.py --find      # some minutes; needs scipy
python3 scripts/rep120/weights.py --values    # 10 to 20 minutes; needs scipy
```

**Shared files changed:** none. No declaration is generated: the two tables are written as terms while Lean reads the file, as in step REP74, and are checked afterwards. No production, CI, command or policy change.
