# Report: step M95 (how large the numbers of a simplex table can get)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M95 (PR 928) · base: main a5558f9c, Lean 4.36.0 · proof: `Cleap/Bridge/M95Minors.lean`, `M95Bound.lean`, `M95Reach.lean` · tests: `M95Tests.lean` · trace: `doc/trace/M95.md`

**The bound holds, and it doesn't grow with the length of a run.** Let `B` bound the numbers of the facts, and let `j` be how many unknowns are solved for in a table. Then no number of the table is above `(j + 1)! · B ^ (j + 1)`. `j` is at most the number of pivots, and also at most the number of unknowns. So the brief's bound with the number of pivots follows, and a pivot that comes back costs nothing. This is proved for every choice of pivots, not only for those of the simplex method.

**A second bound has no factorial.** If `L` bounds the sum of the absolute numbers of each fact, then no number is above `L ^ (j + 1)`. It is reached exactly.

## 1. What is proved

| Theorem | Says |
| --- | --- |
| `start_dense` | From facts, after `k` pivots with `n` unknowns: `j ≤ min k n`, and each number is at most `(j + 1)! · B ^ (j + 1)`. |
| `start_sparse` | The same with `L ^ (j + 1)`. |
| `start_bits` | If the sums of the facts are below `2 ^ b`, each number is below `2 ^ (b · (min k n + 1))`. This is known before the first pivot. |
| `Reach.bound` | The general form, for a first table with any denominator `D`: `D ^ j` times the number is at most the bound. |
| `settle_reach`, `bound_reach` | Every table that the simplex method of steps M30 and M41 returns is such a table. The number of its pivots is the fuel that was used. |

`Reach` is what "reachable" means here: pivots at any equation and any entry other than 0, equations left out, and step M41's sums added, in any order.

## 2. The representation lemma

Give every name a vector. An unknown has its unit vector, a slack has its fact's numbers, and the constant has a unit vector of its own. These vectors never change. An equation of a table then says that the denominator times the owner's vector, plus the sum of its numbers times the columns' vectors, is 0.

`swap_in` is Cramer's rule for this: a number of the table is, but for its sign, the determinant of the columns' vectors with one of them replaced by the owner's. The denominator is the determinant without the replacement. `Near` says this about a table, and `Near.pivot` keeps it. Step M87's exact division is needed here, and nowhere else.

A column that is still an unknown is a unit vector, so it adds nothing to the determinant. With `j` solved unknowns and one replacement, at most `j + 1` rows of facts are left. That is where `j + 1` comes from.

Rows of the table never occur in the determinant, only columns and one owner. So copied rows and two rows with one owner need no case of their own.

## 3. The cases of the brief

| Asked for | Test |
| --- | --- |
| `k = 0` | `none_yet`: the bound is `B` |
| a nonunit denominator | `thirds_bound`: a first table with the denominator 3; `back`: 2 and 19 on the way |
| a sign swap | `back`: its first pivot is on -2 |
| a pivot variable that comes back | `back`: six pivots at one place, and the largest number is that of the first table again |
| a copied row | `back`: two facts with the same numbers |
| reached exactly | `tight_reached`: 7, 49 and 343 after no, one and two pivots |
| a client | `client`: for any list of pivots from three given facts, no number is above 343 |

## 4. What the hypotheses are for

- **`Good`** (step M87: the divisions are exact). `nowhere` is a table with rows of the sum 3 in which a remainder is lost. Two pivots lead to a 4 with nothing solved for, where the bound is 3.
- **`Honest`**: a fact with the name of an unknown says only that it is at least 0. In `lying` two facts carry such names wrongly. Then the denominator is 25, and nothing counts as solved for. Step M23 reads the names in the honest way.
- **The weight of a sum** (`heavy`): a sum's coefficients count like a fact's. Step M41's have the weight 2, so `B` and `L` must be at least 2 where sums are used.

## 5. How much room the bound leaves

This part is a sample, not a proof. `scripts/m95/Sample.lean` takes 40 random pivots on each of 540 random systems. None of the 21,060 tables was above either bound.

| Unknowns | Bits of the facts' numbers | Longest number found | Bound `L ^ (j + 1)` | Bound `(j + 1)! · B ^ (j + 1)` |
| --- | --- | --- | --- | --- |
| 2 | 2 | 7 | 10 | 8 |
| 2 | 128 | 384 | 389 | 387 |
| 4 | 32 | 162 | 171 | 167 |
| 6 | 2 | 16 | 31 | 24 |
| 6 | 128 | 891 | 915 | 909 |

Lengths are in bits, the largest over all tables of a line. For long numbers in full rows the bound is nearly exact. For small numbers it can be twice too long. These rows have no zeros. Real guards have many, and there `L` is the better bound.

## 6. What this does and doesn't say

- **One round only.** A restart begins a new first table from new facts, and `L` may be larger there. That is step M97's question. Between restarts, `start_dense` and `start_sparse` hold from each round's own facts.
- **No theorem about a finder as a whole.** `settle_reach` and `bound_reach` cover the two loops that make pivots.
- **The products inside a pivot are larger** than the numbers of the tables, before the division. That is step M96's question.
- **Nothing was timed**, and no function of an earlier step was changed.

## 7. Proposal

A finder with a limit on lengths could compute `b · (n + 1)` once for each round. If that is within the limit, no table of the round can go above it, and the check of each new table can be left out. Step M92 measured what such checks cost: 16.5% more instructions on small numbers. Whether it pays depends on how often the condition holds on real requests, so it should be measured first.

## 8. Commands and checks

`lake build Cleap.Bridge.M95Tests` runs all proofs and tests of this step. `lake env lean --run scripts/m95/Sample.lean` repeats the sample in a few seconds, with a fixed seed. Axioms: at most `propext` and `Quot.sound`.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base a5558f9c: `lake build --wfail` (2,687 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.
