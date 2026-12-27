# Report: step REP112 (two surplus lists with four common fields)

27 December 2026 · Claude for Timothy Barbour · Brief REP112 in `doc/TASK-LEAN-AFTER-1033.md` (PR 1147) · Base `b19ded70933e805712f383c5b68402905aaaf960` (`main` with #1143) · Lean 4.36.0 · New module `Cleap/Bridge/REP112Weigh.lean` · Tests `Cleap/Tests/REP112{Data,Four}.lean` · Script `scripts/rep112/weights.py` · Trace [REP112](../trace/REP112.md)

## 1. Answer

**Four common fields are impossible, for seven fields or more.** Take a table with the surplus `p, q` of step REP100. Then `p` and `q` have **at most three common fields** (`three_common`).

This is more than the brief asks for:

* `p` and `q` may be absent or in the table, and they may be the same list.
* Four or more common fields are excluded, not only exactly four.
* No search is needed, so there is no search limit to report. No premise is left open.

**For the 1,959 tails** of step REP100 (`seven`): their two lists have at most three common fields. Up to now the bound was four, from REP94. Whether such tails exist is still open.

**Six fields are too few** (`six_fields`): there `0 1 2 3` and `1 0 3 2` can both be absent.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The rule: weigh the table

A *demand* is a field `m` and a list `u` without it. A tail *serves* it if it is `u` once `m` is erased. By REP100's equations each demand has one tail, and one more for each of `p` and `q` that would serve it.

Give each demand a weight, any whole number. Let a tail weigh as much as the demands that it serves, together. Then for **all** weights (`Surplus.balance`):

> all tails of the table = `p` + `q` + all demands

Now let some tails be known. Suppose no other tail weighs more than 0, and neither `p` nor `q` less than `-s`. Then all demands weigh at most as much as the known tails and `2 s` (`Surplus.prune`). **So weights that break this show that the known tails can't be completed.** The rule doesn't need to know `p` and `q`, and it holds for any number of lists.

## 3. The proof

1. If four fields are in `p` and in `q`, the four faces without them are tight (REP84). By REP94 the 973 tails of `early` or of `late` are there, under some names.
2. No other tail lacks one of the four fields (`forced_only`).
3. Only the tails without the field `5` are looked at. 182 of the 973 are left. The other tails have all four fields, and so have `p` and `q`, if they are there at all. There are 984 lists of this kind.
4. The stored weights give each of these 984 lists between -2,020 and 0. All demands weigh 4,242 more than the 182 tails. `p` and `q` can balance 4,040 of that. This is 202 too little.
5. For `late` everything is turned round, with the same numbers.

For more than seven fields the tails over the four and three others are enough.

The weights solve a linear program. The least that two lists would have to weigh is about 2.104 instead of 2 (a floating-point result, which the proof doesn't use). So the margin is small, but it is exact in Lean: the kernel adds whole numbers.

## 4. What the 973 tails leave open

| Demands that no forced tail serves (`unmet_sizes`) | Number |
| --- | ---: |
| `m` is one of the four fields | 3,936 |
| `m` is one of the other three | 2,952 |
| Without the field `5`, for all six `m` | 864 |

The proof shows that already the 864 can't be served.

## 5. Evidence

| Check | Written from | Result |
| --- | --- | --- |
| Lean, `three_common` | REP84, REP94, REP100 | proved |
| `scripts/rep112/weights.py` | the definitions, with the tables that `scripts/rep74/check.py` finds | the same numbers |
| the same with `--find` | a linear program | other weights that also do |
| a SAT solver with `p` and `q` unknown, before the proof (not in the repository) | the brief | none, in a second |

The planning round had 15 trials for seven fields with given lists, 4 of them undecided. The solver was slow there because it didn't know the forced tails.

## 6. Controls

| Control | Result |
| --- | --- |
| A corrupted forced tail, `2 3 4` for `4 3 2` (`spoiled`) | margin -629, refused |
| The reversed template with the weights of the other one (`margins`) | margin -16,617, refused, in both directions |
| Three lists too many | margin -1,818, so the rule says nothing |
| The same list twice | covered by `three_common` |
| Six fields, both lists absent (`six_fields`) | possible |

## 7. What is left

* **Three common fields or fewer.** There at most three faces are known to be tight. REP74's lists have 430 choices for three and 172 for two. Up to names and direction I count 113 kinds of three. In a first look the linear program found weights for 43 of them, with the tails without one field alone. Nothing of this is in Lean, and the script isn't in the repository. With all seven fields it seems to do more.
* **The rule itself is general.** `Surplus.prune` takes any known tails, any fields and any number of lists. A linear program finds the weights or says that there are none. This may also shorten older searches.
* The 1,957 weights are stored, about 6 KB. Lean can't solve the linear program at compile time, so I see no simple way to avoid that.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP112Four             # about two minutes
python3 scripts/rep112/weights.py             # ten seconds
python3 scripts/rep112/weights.py --find      # needs scipy
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
