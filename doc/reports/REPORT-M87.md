# Report: step M87 (the simplex method's divisions leave no remainder)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M87 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · proof: `Cleap/Bridge/M87Exact.lean`, `M87Run.lean` · tests: `M87Tests.lean` · trace: `doc/trace/M87.md`

**Every division in the simplex tables of steps M30 and M41 is exact, on every request, in every round. This is proved, without a limit on sizes or steps.** Steps M76 and M83 named it as the missing piece.

- **The invariant:** of any `k` rows of a table, constants included, each minor of order `k` is divisible by the denominator to the power `k - 1`. A table of whole numbers with the denominator 1 has it, and each pivot keeps it.
- **A finder that stops at the first remainder** is the same function as step M41's (`find_exact`, `seek_exact`). It gives the same reply, evidence and work.
- **The shape of a table isn't enough.** With a denominator from nowhere, one pivot loses a remainder. It isn't enough either that the minors of order 2 are divisible: then the second pivot can fail.
- **One hypothesis is needed for hand-made guards:** one coefficient for each unknown. Without it the finder does lose a remainder on three small guards. Requests always satisfy it.

No rule, table, command or default is changed.

## 1. What was to be proved

`Tab.pivot` replaces an entry `x` by `(x · a - b · y) / d` and rounds down. If `d` doesn't divide, the new table says something else than the facts. No reply was ever at risk, because each point and each derivation is checked again. At risk were lost answers and every statement about the size of the numbers.

| Question of the brief | Answer | Where |
| --- | --- | --- |
| Which invariant connects the denominator to the minors? | `Whole d rows`, the statement above | `M87Exact` |
| One successor of a reachable table | `Whole.exact`: two rows are enough for the next division | `M87Exact` |
| Induction with signs and swaps | `Whole.pivot`, and `Whole.scale` for the sign | `M87Exact` |
| The tables of step M30 | `start_good`, `Good.pivot`; the swap of owners and columns plays no part in the numbers | `M87Exact` |
| Which reachability is needed? | the four ways to make a table: a start, a pivot on an entry other than 0, equations left out, and step M41's sum added (`Good.objective`) | `M87Exact` |
| Whole runs with restarts | `first_exact` for step M30, `find_exact` for step M41 | `M87Run` |

**The hypotheses**, in full: the first table has whole numbers, the denominator 1 and rows of equal length. A pivot uses a row of the table and an entry other than 0. Nothing is asked of the number or order of rows, of equal rows, or of the signs.

## 2. How the proof goes

| Design choice | Instead of | Why |
| --- | --- | --- |
| Minors as coordinates of a product of vectors that changes its sign when two factors change places (`wedge`, 4 lines) | determinants of index sets, and Sylvester's identity | there is no library of determinants here. Three facts are enough: linear in each factor, 0 if a factor is there twice, and so multiples of one factor can be added to the others. That is one step of elimination, for all minors at once |
| The divisibility of all minors of the present table | "each entry is a minor of the first table" | the finder starts again, leaves equations out and adds sums. The present table alone then decides, and no history has to be kept |
| A row seen in any whole-number coordinates (`view`) | fixed columns | the proof gives the pivot's column a coordinate of its own. The invariant for all coordinates needs no lemma about moving columns |
| A second finder whose pivot can refuse, proved equal | a statement about a log of divisions | it is a function that runs, so the tests can show that it does refuse |

The step in one line: with the pivot's row `p`, its entry `a` and other rows `u`, the vectors `a · u - b · p` are `d` times the new rows. Their product with `p` is `a ^ k` times the product of `p` and the `u`, which `d ^ k` divides. After division by `d ^ k`, `a ^ k` is left. The rows without `p` lose one factor `a`, because `p` starts with it.

## 3. Tables where a remainder is lost

All by the kernel, in `M87Tests`.

| Table | Denominator | What happens |
| --- | ---: | --- |
| rows `1 \| 1` and `1 \| 0` (constant last) | 2 | the first pivot loses a remainder. The table has the right shape, and `Good` is refuted (`arbitrary_bad`) |
| twice the unit matrix of order 3 | 4 | all minors of order 2 are divisible by 4. The first pivot is exact, the second is not. The minor of order 3 is 8, and 16 would be needed |
| guards `b + 1 ≤ 2a`, `0 ≤ a` with one coefficient, `b ≤ 0` | 1 at the start | the pivot cuts rows to the shorter length, and a remainder is lost later. With the missing 0 written out there is none |

**A detail beyond the brief, argued on paper only:** for a prime denominator the minors of order 2 are enough. So a search for the second counterexample has to try denominators such as 4. My search over tables with the denominator 2 found none.

## 4. Controls

| Asked for | Test |
| --- | --- |
| a second pivot with a denominator above 1 | `two_pivots`: 1, then 2, then 19 |
| a copied pivot row | the same table. The copy has another owner and becomes 0 but for its place in the column |
| two rows with one owner and different numbers | `same_owner`: step M30 replaces both, and the divisions stay exact |
| a negative entry | -2 and -3 in `two_pivots` |
| a restart | `restarts`: 20 pivots, two restarts with new facts, and a fresh start of the second half |
| a client | `client`: any guards and any limits |

## 5. What this does and doesn't say

- **It covers steps M30 and M41 as whole finders.** Steps M51, M58 and M63 make their tables in the same four ways, and `settle_exact`, `bound_exact` and `Good.objective` apply to each table there. I didn't write their loops a second time, so there is no theorem about those finders as a whole.
- **It says nothing about sums of facts, the replay or points.** They don't divide by a table's denominator.
- **It isn't a bound on sizes yet.** Step M57's bound still allows the length to double with each pivot. With exact divisions each number should be, but for its sign, a minor of the first table with a unit matrix beside it. Then a table after `k` pivots needs about `k` times the length of the first one, and not `2 ^ k` times. That is the next lemma, and `wedge` has the tools for it.
- **The proofs are kernel checks**, not measurements. Nothing was timed.

## 6. Proposal

Prove the bound on lengths from section 5. Step M76 found no run in which a restart was refused, and step M83 has no limit for its tables. A bound that grows with the number of pivots would say before a round which limit is enough.

## 7. Commands and checks

`lake build Cleap.Bridge.M87Tests` runs all proofs and tests of this step. Axioms: at most `propext` and `Quot.sound` (`#print axioms` in the tests, `scripts/classical-free/M87.txt`).

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 01be3ec8: `lake build --wfail` (2,569 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.
