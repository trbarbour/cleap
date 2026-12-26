# Report: step M97 (where the first table of a later round comes from)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M97 (PR 928) · base: main a5558f9c, Lean 4.36.0 · proofs: `Cleap/Bridge/M97Facts.lean`, `M97Tables.lean`, `M97Rounds.lean` · tests: `M97Tests.lean` · trace: `doc/trace/M97.md`

**A restart never begins with a larger number than the round before it had.** This is proved for the finders of steps M30 and M41. The first operation that goes above all earlier numbers is always inside a round: a pivot, or a sum that step M41 adds to a table.

**So step M76's check of the first table can refuse only in the first round.** Step M76 had seen this in its measurements and left it open.

**The first tables alone aren't monotone.** In `M97Tests.grows` the guards have no number above 3, and the second first table has a 4. The first round's own tables went up to 29.

## 1. What is proved

| Theorem | Says |
| --- | --- |
| `add_facts` | A new fact is a sum of known rows, or such a sum divided and rounded. Its name still stands for exactly that row. |
| `Told.rebuild` | So a first table can be made again from the lines and the names of its facts alone. |
| `divide_le` | The division makes no number larger. Only the sum can. |
| `made_below` | The bound from sizes alone: no number of a sum is above the total of multiplier times largest number of the row. |
| `Real.made` | The bound from the table: a fact that is read off a table has coefficients up to the table's denominator, and a constant up to that of its equation. |
| `cuts_facts` | A cut has no number above the largest one of the fact that was cut. |
| `next_peak`, `next_facts` | For steps M30 and M41: some table of the round has a number at least as large as any in the next round's first table. The tables are the first one and those that the round reads its bounds off (`made`). Nothing is assumed of the sizes. |
| `find_start` | For step M76's finder, with guards of the right length: if a first table is refused, then the guards' own table is over the limit. |

**Why the sums stay small.** From sizes alone they need not: the bound for the sum in `sizes_only` is 39, and its largest number is 3. But the finder doesn't add any rows. It reads the multipliers from an equation of a table, and that equation is true of the rows (`Real.pivot`). So the sum is that equation, and its numbers are already in the table.

## 2. The cases of the brief

| Asked for | Test | What happens |
| --- | --- | --- |
| a new objective | `sum_above`, `sum_fact` | All tables have at most 5. The sum `a + b` brings a 10 into the table, and the new fact `a + b ≤ 10` has it too. |
| an exact cut | `exact_cut` | `4 a + 2 b ≤ 7` gives `2 a + b ≤ 3`, with one line. |
| a cut with a remainder | `cut_line` | From `-7 a ≤ 7` comes a line with an 8, and then `-2 a ≤ 1`. The 8 is never in a table. |
| an unchanged restart | `again`, `nothing_new` | Step M41's second half begins again with the guards' table. Within one half, a round that adds no fact is the last one. |
| a round with no pivots | `no_pivot`, `no_pivot_refused` | It ends the run, with an answer or with a refusal. |

`nowhere` is the adverse case: a fact whose name stands for another row. Nothing is known of a table from such facts. Step M76's test `restart_refused` begins with a fact named after a line that doesn't exist, so it doesn't contradict `find_start`.

## 3. What step M76's meter sees

This part is a count on 20,000 random systems with a fixed seed, not a proof (`scripts/m97/Observe.lean`, limits of step M30).

| Coefficients, constants up to | Requests with a second round | Restarts | Restart larger than the round before | Later first table larger than the first one | A round's tables larger than the last round's |
| --- | --- | --- | --- | --- | --- |
| 9, 40 | 2,615 of 10,000 | 3,169 | 0 | 44 | 206 |
| 3, 9 | 1,394 of 10,000 | 1,471 | 0 | 45 | 64 |

In two restarts the largest number was the same as in the round before. No restart followed a round without a pivot. The script stops if a restart is larger.

## 4. What this does and doesn't say

- **For steps M30 and M41 the theorem is about one round** that ends with new facts, and about tables that this round makes. For step M76's finder it is about whole runs.
- **Lines aren't covered.** A line before its division can have a larger number than any table (`cut_line`), so a limit for lines still needs its own check.
- **Nothing is claimed for the whole finder of step M63**, nor for later rounds in terms of the guards: a bound per round doesn't limit how the numbers grow over many rounds.
- **The guards must have one coefficient for each unknown.** The finder's own guards do.
- **Nothing was timed**, and no result of steps M95 and M96 is used.

## 5. Proposal

If step M76's finder is adopted, its check of the first table can run once, for the guards, and be left out at restarts. This is a small saving, since the check reads each table once. I would do it for the simpler code, and only together with an adoption.

## 6. Commands and checks

`lake build Cleap.Bridge.M97Tests` runs all proofs and tests of this step. `lake env lean --run scripts/m97/Observe.lean` repeats the counts in under a minute. Axioms: at most `propext` and `Quot.sound`.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base a5558f9c: `lake build --wfail` (2,687 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**After the review of PR 973.** The first version of `next_facts` assumed a bound for all tables that any steps could reach, with sums of any coefficients. No number is such a bound, so the theorem said nothing. It now speaks of the tables that the round computes, and `next_peak` has no assumption on sizes at all. `round_small` runs both on an example. `find_start` was never affected, because its proof doesn't use that assumption. After the change I ran the build of `M97Tests` with its axiom checks, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh` and `check-trace.sh`. The rest is left to CI.
