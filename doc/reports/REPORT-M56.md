# Report: step M56 (input rows divided before the search)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M56 (PR 726) · base: 7377f53, Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M56Scale.lean` · tests: `M56Tests.lean` · measurement: `scripts/m56` · trace: `doc/trace/M56.md`

**Each guard can be divided by the common divisor of its coefficients before step M30's finder sees it, and what the finder derives then becomes a derivation from the original guards. That last part is proved. The size of common factors no longer matters: with factors up to 1,000 the finder does the same work as without them. No exclusion was lost in 15,773 requests. 15 lost their point, and 19 gained one.**

- **Nothing new is trusted.** Step M23's check accepts the final derivation, with the places of the guards in the original request.
- **It rarely matters for the queries of this tree.** Of 169 with guards, 10 have one that can be divided.
- **A lost point is a stop, never a wrong answer.** Trying the original rows after a stop would bring all 15 back.

No rule, table, solver or default is changed here.

## 1. How it works

`2a ≤ 2b + 1` becomes `a ≤ b`, with the constant rounded up in the form `… + k ≤ 0`. The finder gets the divided rows. A `Translation` says for each of them what it is: a guard that stayed, or a line that divides one.

**Choices in the design:**

| Question | Chosen | Instead of | Reason |
| --- | --- | --- | --- |
| Where is the link to the original rows? | in a structure that contains its proofs | numbers that are checked afterwards | a reference that is one place off can't be written down |
| Is there a line for every guard? | only for the divided ones | one for each, with the divisor 1 where nothing changes | shorter derivations, and unchanged requests give unchanged replies |
| Which finder? | any that returns step M30's `Reply` | a change inside step M30 | `Translation.back` doesn't depend on the search |
| Unused divisions | removed afterwards, and the result is checked again | left in | on `known`, `fresh`, `wide` and `factor`, 9,965 lines instead of 17,040 |

## 2. What is proved

| Statement | Theorem |
| --- | --- |
| The divided row has the same natural solutions | `primitive_iff` |
| No common divisor above 1 is left | `primitive_done` |
| **A derivation from the divided rows, translated, is accepted for the original rows** | `Translation.lift_check` |
| The finder with the translation excludes, and has a point, exactly where the finder does on the divided rows | `findScaled_same` |
| An exclusion or a point says so of the original term | `seekScaled_excl`, `seekScaledValue_excl`, `seekScaled_result` |
| An equation in two rows stays one, where its divisor divides the constant | `equation_kept` |
| **Where it doesn't, two divisions and a sum exclude everything**, without a search | `equation_clash` |

Rows without coefficients stay as they are, whether they can hold or not. So do rows over another number of unknowns, which step M23's check refuses anyway.

**The brief's example**, `2c·a = 2c·b + c`, has a derivation of three lines for every `c` above 0 (`half_excluded`). For `c = 1000` the finder needs one simplex step (`half_thousand`). On the original rows it would try 3,998 divisions in the first round.

## 3. The equation of a requested value

- **The equation that step M9 adds is never changed by a division** (`scaled_value`), since step M9 only takes differences such as `a - b = 3`. So the guards' part is the same for every requested value, and its lines come first (`linesFrom_append`).
- **Finding: step M9 leaves the other equations out.** For `a + a + 1` and the value 6 the finder sees only the guards. It has a point for them, which says nothing about 6 (`odd_without`).
- `seekFull` adds the full equation and divides it separately. Then 6 is excluded, and 7 has the point 3 (`odd_full`). The command already excludes such values by other rules, so this matters only for the finder.

## 4. Measurements

`scripts/m56/PROTOCOL.md` was fixed before the run. `known`, `fresh` and `wide` are step M30's sets. `factor` and `large` are the first 2,000 of `fresh`, with each guard times a number up to 10 or up to 1,000.

**How many requests benefit**

| | Requests | With a divided row | With a rounded constant | Rows divided |
| --- | ---: | ---: | ---: | ---: |
| Queries of this tree with guards | 169 | 10 | not counted | 17 of 354 |
| Known | 1,773 | 546 | 330 | 665 of 9,926 |
| Fresh, coefficients up to 2 | 10,000 | 5,277 | 3,485 | 7,480 of 54,933 |
| Wide, coefficients up to 5 | 2,000 | 597 | 374 | 717 of 10,947 |
| Factor, up to 10 | 2,000 | 2,000 | 1,989 | 9,158 of 11,065 |
| Large, up to 1,000 | 2,000 | 1,999 | 1,997 | 8,616 of 11,065 |

**Size of the input**, median and most. The last column is an estimate from the rows: how many divisions the finder tries in its first round, in all requests together.

| | Bits of a coefficient, before → after | Bits of a constant, before → after | Divisions tried, before → after |
| --- | --- | --- | --- |
| Known | 2, 2 → 2, 2 | 4, 7 → 3, 7 | 7,396 → 6,706 |
| Fresh | 2, 2 → 2, 2 | 2, 2 → 2, 2 | 47,201 → 39,721 |
| Wide | 3, 3 → 3, 3 | 5, 5 → 5, 5 | 36,296 → 34,661 |
| Factor | 5, 5 → 2, 2 | 5, 6 → 2, 6 | 79,534 → 7,985 |
| Large | 11, 11 → 2, 2 | 11, 12 → 2, 12 | 5,679,403 → 7,985 |

The constants that stay large belong to rows without coefficients.

**Replies of the finder**

| | Excluded, original → divided | Point | Stopped | Simplex steps in all | Facts, most |
| --- | --- | --- | --- | --- | --- |
| Known | 1,503 → 1,503 | 214 → 214 | 56 → 56 | 7,053 → 6,761 | 18 → 18 |
| Fresh | 5,806 → 5,806 | 3,814 → 3,810 | 380 → 384 | 31,793 → 28,758 | 19 → 19 |
| Wide | 1,128 → 1,128 | 563 → 565 | 309 → 307 | 12,034 → 11,753 | 38 → 38 |
| Factor | 1,192 → 1,192 | 733 → 739 | 75 → 69 | 11,280 → 5,637 | 50 → 18 |
| Large | not run → 1,192 | not run → 739 | not run → 69 | not run → 5,637 | not run → 18 |

- **The excluded requests are the same ones** in each set, and requests without a divided row have the same run.
- **Points change in both directions.** In `fresh` 11 are lost and 7 gained, in `wide` 2 are gained, in `factor` 4 are lost and 10 gained. The finder only finds a point where it happens to pass one. `lost_point` is the first of the lost ones, and the first obstruction.
- **I didn't run the original finder on `large`.** Each request there has a median of 2,416 divisions to try and at most 11,995, and nothing limits them.

**Derivations**, for the divided requests that are excluded both ways:

| | Lines: median, most | Bits of a derived coefficient, most | Bits of a derived constant, most |
| --- | --- | --- | --- |
| Known | 1, 7 → 2, 9 | 5 → 5 | 10 → 10 |
| Fresh | 1, 9 → 2, 9 | 5 → 5 | 8 → 8 |
| Wide | 1, 7 → 1, 7 | 10 → 10 | 11 → 11 |
| Factor | 1, 9 → 3, 10 | **10 → 5** | **11 → 7** |

So with small factors the numbers don't change, and a derivation has a line more. With larger ones the numbers are half as long, for about two lines more.

## 5. Controls

| Control | Result | Test |
| --- | --- | --- |
| Constants 1, 2 and 3 on both sides of 0, divisor 2, mixed signs | rounded up each time | `either_side` |
| Rounded down | `2a ≤ 1` would allow 1 | `rounded_down` |
| No coefficients, divisor 1, another width | unchanged | `kept` |
| **References one place off**: the sources, or the rows of the lines | refused at the first line that uses one, with the reason | `off_by_one` |
| The derivation from the divided rows, not translated | refused for the original rows | `not_as_it_stands` |
| A stop, with every row times ten | the same stop, and no claim | `same_stop` |

## 6. Recommendation

- **P1. Put this division before step M30's finder wherever that is used.** It costs one pass over the guards, and common factors stop mattering. That is what step M46's proposal P3 asked for.
- **P2. After a stop, try the original rows once.** In these sets that brings back each lost point. The replies can't contradict each other, since both are checked.
- **P3. Keep a limit on divisions all the same.** A row such as `1000a ≤ 999b` has no common divisor, and this step doesn't help it.
- **P4. Add the full equation of a value** if the finder is to answer for a requested value. `seekFull` shows how.

These are for the next design round. Nothing is adopted.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M56Tests`; `scripts/m56/run.sh DIR` (15 seconds after `lake build`).

**Checks of the runs:** each derivation is worked out again in Python on the original rows, and each point is put into them, in all 33,546 runs. The two ways never contradict each other. `factor` and `large` do the same work as `fresh`, apart from requests that have a row without
coefficients. For the queries of this tree Lean's kernel counts the rows, with 0 for each public number.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main cfb3c4b merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and `mypy --strict` on the new script. Left to CI: `scripts/test-checks.sh`. The measurement
ran before the merge.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M56Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M56Tests`. **Finite checks, not proofs:** section 4. The sets are generated, and the queries of this tree are mostly tests, so neither says much about real queries.

**Not proved:** that no exclusion is ever lost. **Not measured:** time.
