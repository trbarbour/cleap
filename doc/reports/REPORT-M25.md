# Report: step M25 (when a finite box excludes a value)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-501.md`, M25 · base: main fc304421, Lean 4.36.0 · experiment: `Cleap/Bridge/M25Box.lean` · client: `M25Client.lean` · tests: `M25Tests.lean` · measurement: `scripts/m25` · trace: `doc/trace/M25.md`

**A finite box excludes a value when two things are proved: every solution is inside it, and the search went through all of it.** Both are now one check, with a proof that it is sound. On the ten named requests it excludes eight. For the other two no certificate of this kind exists, and that is proved too.

- **The box isn't chosen, it is deduced.** Each side comes from a sum of the original rows with supplied multipliers. A certificate has only multipliers and a limit of work.
- **In six of the eight there is nothing to search.** Rounding each side down to a whole number already leaves a box where one row fails everywhere. So the rounding does the work there, and not the enumeration.
- **All eight have solutions in fractions**, so no sum of step M15 excludes any of them.
- **The method is narrow.** Of the 58 requests that step M17 left open, 45 have an unknown without a bound. The box decides the other 13: 8 excluded, and 5 with numbers that satisfy the rows.

No rule, table, finder or default is changed by this step.

## 1. The sides (M25.1)

The rows say `Σ cᵢ·yᵢ + k ≤ 0` over natural numbers. A list of multipliers, none negative, adds them up to `A · y + K ≤ 0`. `edge` reads that for one unknown `i`:

| The sum | Reply |
| --- | --- |
| some coefficient `Aⱼ` is negative | refused: `leftover j`, since `yⱼ` can make room for `yᵢ` |
| none is, and `K > 0` | `empty`: a bound below zero, so nothing satisfies the rows |
| none is, `K ≤ 0` and `Aᵢ > 0` | `yᵢ ≤ ⌊-K / Aᵢ⌋` |
| none is, and `Aᵢ = 0` | refused: `unbounded` |
| a multiplier is negative or missing, or a row has another length | refused: `malformed` |

`edge_upTo` proves the side for every solution in natural numbers, and `sides_cover` puts the sides together. **Multipliers that give a bound below zero are accepted by step M15's check of a sum too** (`edge_empty`).

**No unknowns:** the box has one point, the empty list, and looking at it takes one unit of work (`no_unknowns`).

## 2. The search (M25.2)

`scan` takes the first unknown from 0 up to its side, and for each number the other unknowns. One unit of work is one partial list looked at. With cuts it leaves a partial list as soon as some row fails for everything below it.

| Outcome | What is proved |
| --- | --- |
| `cleared` | no list in the box satisfies the rows (`scan_cleared`) |
| `found y` | `y` is in the box and satisfies the rows (`scan_found`). That isn't yet a derivation of the term. |
| `spent` | nothing |

With `full` units of work the outcome is never `spent` (`scan_enough`), so a box from valid multipliers is always decided (`judge_decides`).

**An exclusion comes from `empty` or `cleared` and from nothing else** (`judge_excludes`). `valueBoxOk_excl` says it for a total requested value, and `guards_excl` for every value where only the guards are read. A value whose equation isn't read is refused, as in step M15.

**A query.** `halves` is `a + 2b + 2c = p` with the result `a`, through the public commands.

- With `p = 7` its table leaves the value 0 open, and the box excludes it (`halves_zero`).
- The same multipliers find numbers for 1 at `p = 7` and for 0 at `p = 6`, so nothing is excluded there (`halves_others`).

## 3. The ten named requests (M25.3)

`propose.py` draws the systems again from the seeds, and finds for each unknown the multipliers with the least bound, in exact arithmetic. It is not trusted: Lean draws the systems itself and checks every line on the term.

| Request | Sides | Candidates | Work without cuts | Work with cuts |
| --- | --- | --- | --- | --- |
| `A:645` at 3 | 3, 2, 0, 3 | 48 | 77 | 5 |
| `A:1895` at 3 | 3, 0, 0, 0 | 4 | 17 | **1** |
| `A:8533` at 0 | 0, 0, 1 | 2 | 5 | **1** |
| `A:9648` at 0 | 0, 2, 0, 0 | 3 | 11 | **1** |
| `A:10830` at 0 | 0, 3, 3 | 16 | 22 | 18 |
| `A:13958` at 0 | 0, 0, 0, 2 | 3 | 7 | **1** |
| `A:17996` at 0 | 0, 2, 1, 2 | 18 | 29 | **1** |
| `C:4679` at 3 | 3, 0, 81, 26 | 8,856 | 9,193 | **1** |
| `A:15036` at 3, `A:18624` at 0 | none | | | |

- **Excluded:** `boxed_excluded` is the theorem for the eight, on the terms. `boxed_no_sum` proves for each that step M15's check refuses every list of multipliers.
- **Blocked:** in the last two the unknowns 1, 2 and 3 can grow together for ever. `unbounded_blocks` proves that then **every** certificate is refused, with any amount of work, and `blocked` applies it. Neither request has a solution (`blocked_unsolved`, by `omega`). That is a proof of its own and no certificate for this check.

**A wider sample**, the 58 requests to the sets A, B and C that step M17 left open: 8 are excluded, 5 have numbers that satisfy the rows, and 45 are unbounded. Every unbounded one comes with the premises of `unbounded_blocks`, checked by evaluation in Lean. These are generated systems, and say nothing about how often real queries are bounded.

## 4. Controls (M25.3)

| Control | Outcome | Theorem |
| --- | --- | --- |
| A solution just outside a claimed box | the box up to 2 is cleared, and 3 is a solution; no multipliers give a side below 3 | `outside` |
| A point on the last face | found, in a small system and in `A:11989` at 3, whose sides are its solution | `last_branch`, `corner_found` |
| The last branch interrupted | with one unit too few the verdict is `spent`, both where a solution is there and where none is | `last_branch`, `interrupted` |
| Solutions in fractions only | the eight above | `boxed_fractions`, `boxed_excluded` |
| A negative coefficient left over | refused; read without it, the row would exclude a solution | `leftover_unsound` |
| Another value, another public number | nothing excluded where a solution is | `halves_others` |

## 5. Candidates, fractions and costs (M25.4)

**The volume counts whole numbers.** `A:10830` at 0 has 16 candidates in its box. Its rows have solutions in fractions without end, one for every `t ≤ 7m`: `t/2m` and `7/2 - t/2m` (`halves_many`). So a small volume says nothing of how many fractions there are, and a bounded set of fractions is what makes the volume finite.

**In Lean's kernel**, in milliseconds. The parts are medians of five, and the whole theorem is measured once.

| Request | Sides | Search | Search without cuts | Whole theorem | Nodes (shared) |
| --- | --- | --- | --- | --- | --- |
| `A:645` | 29 | 9 | 42 | 87 | 1,375 (368) |
| `A:1895` | 14 | 3 | 11 | 56 | 1,399 (374) |
| `A:8533` | 14 | 3 | 5 | 57 | 1,411 (375) |
| `A:9648` | 15 | 3 | 8 | 55 | 1,075 (298) |
| `A:10830` | 10 | 36 | 26 | 89 | 1,387 (369) |
| `A:13958` | 25 | 5 | 7 | 69 | 2,023 (520) |
| `A:17996` | 19 | 3 | 24 | 61 | 2,023 (520) |
| `C:4679` | 14 | 1 | not run | 58 | 1,699 (444) |

- **The sides cost more than the search in seven of the eight.** They cost 10 to 29 ms for three or four unknowns. A unit of work costs about 1 to 3 ms.
- **Where the search costs more:** `2x + 2y = 2u + 1` keeps two sides at 4 ms while the box grows. The search costs as much at about 4 candidates. It takes 0.2 s at 256 candidates and 1 s at 1,024.
- **Cuts don't help there.** Each row can still hold until the last unknown is fixed, so nearly every partial list is looked at. At `A:10830` they save 4 units of 22 and cost more than that.
- **Proof size** is the text of the request and the multipliers. It doesn't grow with the box; the time does.

## 6. What this suggests

- **P1. Try rounding before a box.** Six of the eight need only the rounded sides and one row. A checker that rounds sums (step M23's question) may cover them without a search, and perhaps the two blocked ones as well. This report has no evidence on that.
- **P2. If boxes are ever adopted, limit the volume before the search.** `volume` is known as soon as the sides are, and at about 1 ms a unit a limit of 250 keeps the kernel under half a second. An open request would stay open with its reason, "unbounded" or "too large".
- **P3. Don't replace step M15's sum by this check.** That needs one list of multipliers and no search, and this check meets it only as its first case.

## 7. Checks, trusted inputs, and what is open

**Acceptance.** M25.1: section 1. M25.2: section 2, `judge_excludes`, `halves_zero`. M25.3: sections 3 and 4. M25.4: section 5.

**Commands.** `scripts/m25/run.sh FILE` repeats section 3's sample and section 5 in less than a minute; `scripts/m25/propose.py --check` alone compares the certificates. The kernel refuses the control, a certificate with one list of multipliers set to 0.

**Run locally**, all with exit code 0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh`. The branch has its own worktree and build directory, copied from an earlier step's build.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M25Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel for every theorem. **Finite checks, not proofs:** the 5 points found and the 45 unbounded cases of the wider sample are evaluated by compiled or interpreted Lean, apart from `A:11989` and the two in `blocked`. That `propose.py` finds the least bounds rests on Python and is used for no theorem; larger sides would be as sound.

**Open:** the 45 unbounded requests, which this method can't settle, and any request with several private numbers in its result.
