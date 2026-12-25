# Report: step M21 (positive answers that the guard search leaves open)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-478.md`, M21 (PR 501) · base: main b3d20536 · experiment: `Cleap/Bridge/M21Point.lean` · client: `M21Client.lean` · tests: `M21Tests.lean` · measurement: `scripts/m21` · trace: `doc/trace/M21.md`

**All 48 requests that step M15 left open are settled.** 37 have a result, each now with a derivation that Lean's kernel checks. The other 11 have none, each with a proof.

- **A small complete search finds all 37.** It tries every list of numbers up to 1, 3, 7, … 255, in dictionary order, and takes from each row the range that is left for the next number. The median is 88 numbers tried, the largest 11,112. It also finds the 11 results that step M15 recorded.
- **The missing step is proved.** For a named grammar, a value is a result exactly when some numbers satisfy the rows (`derives_iff_rows`). Outside it the rows can hold where the term doesn't give the value. There is an example for each of the two reasons.
- **Of the 11 without a result**, 3 fall to the sums that step M15 supplied from outside, and 8 have a solution in fractions, so no sum excludes them. Each of the 8 is excluded by a proof of its own, in linear arithmetic. That isn't a rule.
- **A positive reply needs nothing new.** Suggested numbers become the library's own `Member`, checked on the original term, and a certified reply can't change.

No rule, table, finder or default is changed by this step.

## 1. The eleven recorded results (M21.1)

`scripts/m15/run.sh` regenerated the systems, and `scripts/m21/check.py` read them without Lean and without this step's code. For each recorded result it checked one natural number for each unknown, every guard, and the requested result. The requests have no public value, so the environment is empty. **All eleven hold.** Lean checks them again on the terms (`M21Tests.results_ok`).

## 2. From rows to a derivation (M21.1)

The rows of a request are its guards and two more for the value, "at most" and "at least". The library proves that a derivation gives numbers that satisfy them (`valueSystem_sol`), which is what an exclusion needs. An answer needs the converse.

**The grammar** (`Readable`): every public value is total, and the equation of the requested value is read. So the term binds its private numbers first, then has comparisons as guards, and its result is one private number, perhaps plus a constant (`readable_body`).

| Theorem | Says |
| --- | --- |
| `reachOk_of_rows` | in the grammar, numbers that satisfy the rows pass the library's check of a member on the term |
| `derives_iff_rows` | in the grammar, a total value is a result exactly when some numbers satisfy the rows |

**Why the grammar is needed**: two terms whose rows are satisfied, and which don't give the value.

| Term | What the rows leave out | Theorems |
| --- | --- | --- |
| `a ≤ 0 &> b ≤ 0 &> a + b`, asked for 3 | The result is two private numbers, so no row states the value. Zeros satisfy both guards, and the result is 0. | `twoSum_gap`, `twoSum_excluded` |
| `a ≤ p &> a`, asked for 0, where `p` has no value | The rows read `p` as 0. Zero satisfies them, and the guard has no truth value. | `noPublic_gap`, `noPublic_excluded` |

So a solution of the rows is a proposal and not an answer. `accept` evaluates the term each time, and needs no fact about the grammar.

## 3. The search (M21.2)

| Choice | What it is |
| --- | --- |
| Bounds | each number at most 0, 1, 3, 7, … 255 in turn (`sides`); 100,000 units of work for a request, all boxes together (`work`) |
| Order | the unknowns as in the rows, the innermost binder first; each from its least number up |
| Tie break | the first solution in dictionary order, in the first box that has one (`box_says`) |
| Work counter | one unit for each number tried for one unknown |
| Range of a number | what each row leaves possible when the later unknowns are anywhere in the box |

`box_says` is the whole specification: what is found is the first solution of the box, and where the box was gone through no numbers in it satisfy the rows. `sweep_says` says the same for the boxes in turn. **A miss is not an exclusion.** The reply `missed` has the side that was cleared, `spent` says only which boxes were cleared before, and `seek?_missed` states what is left: a derivation would need a larger number. `beyond_box` shows one request with too few boxes, too little work, and enough.

**Results**, on the 59 requests that step M15 left open or answered:

| Step M15 | Requests | Found | Missed up to 255 |
| --- | --- | --- | --- |
| Open | 48 | **37** | 11 |
| A recorded result | 11 | 11 | 0 |

- **Distinct requests:** the 48 found are 48 different pairs of system and value, in 35 systems, 13 of which give both 0 and 3. The 37 new ones are in 27 systems, 10 of which give both. None of the 37 is among the recorded eleven.
- **Overlap with the stored numbers:** 4 of the 11 are found with the same numbers. For the other 7 the search gives another solution, no larger in its largest number.
- **Size:** the largest number is at most 3 for 3 requests, 7 for 11, 15 for 13, 31 for 13, 63 for 4 and 255 for 4.
- **Work:** at most 11,112 units for a result and 65,256 for a miss. In compiled code that is 6 and 33 ms.
- **Control:** the search missed on all 841 requests that step M15 excludes.
- **The library's finder has a member for none of the 59.** The recorded eleven came from the search of step M13, which no table reads.

These figures are about 900 requests to generated systems. They say nothing of the results that other measurements left uncounted, those of step M17 among them.

## 4. The eleven without a result

| Requests | Evidence | In Lean |
| --- | --- | --- |
| `A:12374` at 0, `A:18771` at 0 and at 3 | one sum with the value's equation, from `scripts/m15/supplied.tsv` | `summed_excluded` |
| `A:8533`, `A:9648`, `A:10830`, `A:13958`, `A:17996`, `A:18624` at 0; `A:15036`, `C:4679` at 3 | a solution in fractions, so no multipliers are accepted (`fractions_no_sum`); a proof for each that no numbers satisfy the rows | `fractions_excluded` |

**The brief asked for one such proof, and there are eight.** `omega` proves each from the rows, and the kernel checks what it writes. A proof found by a tactic isn't a certificate that a table could check, so this shows only that the eight values aren't results.

## 5. Controls (M21.3)

| Control | Outcome | Theorem |
| --- | --- | --- |
| A contradictory system, `a ≤ 2` and `3 ≤ a` | every box missed, no numbers accepted; the exclusion is a sum's | `contradictory_none` |
| Fractions only | above | `fractions_ok`, `fractions_excluded` |
| One more or one less in each place, another length, another order | refused, with the guard or the length named | `off_by_one` |
| The right guards and the wrong result | refused with the result that the numbers give | `two_both`, `twoSum_gap` |
| 0 and 3 from one system (`A:17159`) | each accepted for its own value and refused for the other | `two_both` |
| Two public values swapped (`priced`, the system `A:17055` with two constants public) | the numbers for 2 and 3 fail the first guard at 3 and 2, which has others | `priced_swapped` |

## 6. Costs in the kernel, and using a supplied result (M21.4)

`scripts/m21/replay.sh` adds a theorem `Derives .nil (query …) (.ofNat v)` for each of the 48, and refuses one with a wrong number.

| | Median | Largest |
| --- | --- | --- |
| Check of the numbers | 35 ms | 78 ms |
| Proof, in nodes (with sharing) | 1,573 (379) | 1,945 (460) |
| The search itself in the kernel, for the 42 that take at most 500 units | 280 ms | 2.5 s |

So the search belongs in compiled code, and only the numbers go to the kernel.

**Suggestions and derivations have different types.** A `Suggestion` is a list of numbers and a note of who made it, with no proof. `accept ρ e v` gives a `Member ρ e v`, which has the environment, the term, the value and the derivation in its type, or it gives the reason of the refusal. `seek?_accept` proves that what the search finds is always accepted.

**In a reply**, `orPoints` puts suggestions behind the library's finder. It is a `MemberSource`, which is what `replyAt` takes, so no new status is needed.

| Theorem | Says |
| --- | --- |
| `orPoints_old` | a member that the library finds stays, with its numbers |
| `orPoints_new` | where the finder has none, the first suggestion that checks is the reply "has a result" |
| `certified_refuses` | where the table has a certificate, no suggestion is accepted |
| `orPoints_certified` | so a certified reply is the same reply, with its certificate and its listing |

**The scope of a certificate doesn't move.** A certificate excludes one value at one input, or every value there. A member answers one value at one input (`hint_points`). In `certificate_stays` the value 5 keeps its certificate while 0 is a result of the same query.

## 7. What this suggests

- **P1. Ask the bounded search after the finder of `q.reply`, with a limit on its work.** 250 units would find 33 of the 48 and 1,000 would find 43. It changes a public reply from "unanswered" to "has a result", so it is a decision for a later step. Whether it helps depends on real queries, and none was measured here.
- **P2. A box can be a refutation where the rows bound the unknowns.** Six of the eight systems with fractions only have a bounded set of solutions in fractions, of size at most 82, which the search went through. A sum that bounds each unknown, with a box that misses, would be a certificate. The other two aren't bounded, and need something else.

## 8. Checks, trusted inputs, and what is open

**Acceptance.** M21.1: `check.py`, `results_ok`, `reachOk_of_rows`, `derives_iff_rows`, and the two terms outside the grammar. M21.2: `box_says`, `sweep_says`, `seek?_missed`, `seek?_accept`, `results_derive`, `points.tsv`. M21.3: section 5. M21.4: `results_count`, `replay.sh`, section 6.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M21Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem, the 48 derivations and the 11 exclusions. **Finite checks, not proofs:** that the text of the systems is that of the landed generator, that the search misses on the 841, and that no smaller box has a solution (`check.py --z3`). They rest on compiled Lean, on Python and on Z3 5.5.0, which is outside the repository. Z3 gave the fractions, and Lean checks them. The counts of work and the times come from compiled code. The kernel repeats the search for the 42 cheapest results, 16 of them in `M21Tests`. The exclusions of the 841 are those of step M15.

**Open:** equations with several private numbers in the result (step M20's question), and whether real queries leave requests of this kind open.
