# Report: step M93 (reuse of refused and completed sums)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M93 (PR 867) · base: main 9c48a28c, Lean 4.36.0 · store: `Cleap/Bridge/M93Store.lean` · finder: `M93Reuse.lean` · tests: `M93Tests.lean` · measurement: `scripts/m93`, results in `recorded.txt` · trace: `doc/trace/M93.md`

**Reuse is safe, but it saves nothing. Don't adopt it.** The second half of step M83's search can take over every sum of the first one, and every reply stays the same, which is proved for all requests and limits (`find_same`). On 7,000 new requests no way of reuse saves time overall. A store of all sums knows about half of the sums on small numbers, and still costs 1% more machine instructions there and about 2% more on long numbers.

- **The six exceptions are explained.** A repeated refusal is nearly always the first round run again. In the six cases the halves got to a second round, where they have other facts and meet another last sum. Two of the six then find an answer.
- **There is an exact condition for leaving out the second half**, and it is proved (`later_repeats`): the first half met its contradiction in its first round, with at most half of the simplex steps. It halves the time of the requests it applies to. They are the cheapest ones, so all together it is 0.2%.
- **Stopping after any refused last sum is wrong.** That loses 2 answers of 3,000 requests with long numbers.

No rule, table, command or default is changed.

## 1. The six exceptions

Step M83 found that a last sum which the first half refuses is refused again by the second half in 1,067 of 1,073 cases (64 bits for all sums). I ran its finder on the same requests again and compared the two sums by their rows and multipliers:

| Round of the last sum, in both halves | The sum | How the second half ends | Requests |
| --- | --- | --- | ---: |
| 1 | the same | refused | 1,058 |
| 2 | the same | refused | 9 |
| 2 | another one | refused | **4** |
| 2 | another one | **excluded** | **2** |

The six exceptions are the last two lines:

| Request | Set | Bits of the first half's sum | Second half |
| --- | --- | ---: | --- |
| `S:83` | `stretched` | 104 | another sum, refused |
| `S:341` | `stretched` | 127 | another sum, refused |
| `S2:633` | `stretched2` | 92 | another sum, refused |
| `S2:729` | `stretched2` | 110 | another sum, refused |
| `L2:509` | `long2` | 95 | **excluded** |
| `L2:631` | `long2` | 72 | **excluded** |

**Why.** Both halves start from the same guards, so they make the same first table, and the same contradiction if it has one. After the first round they have other facts: only the second half bounds sums and differences of two unknowns, and it drops facts that a new one implies. So its second table can have a contradiction elsewhere, with a shorter sum or a longer one.

## 2. The store

| Design choice | Instead of | Why |
| --- | --- | --- |
| A key is the list of rows with their multipliers, in order | the names of the sources | "line 0" is another row in the other half (`swapped`) |
| `0 ≤ y` is named by its unknown | its row | that row is the same everywhere, and most terms of a cut are such rows |
| An entry holds the bits that a sum needs | a verdict, with the limit in the key | one entry then decides for every limit (`any_limit`) |
| **An entry carries the proof that it is right** | a proof about how the store is filled | then no store can give a wrong answer, however it was made. The agreement holds for every store, and hashes need no lemma |
| A new line names this half's own sources | the stored line | the derivation has to check in its own archive |
| Buckets in an array | Lean's `HashMap` | its operations depend on the axiom of choice, which L13 excludes |

A row times 2, the same row with half the multiplier, and the same terms in another order all miss the store (`exact_key`). They are other sums, though the result can be the same.

| Theorem | Says |
| --- | --- |
| `keyOf_says` | a sum and its estimate depend on the key only |
| `add_held`, `rounds_same`, `finish_same` | with any store, each sum, each half and each last sum goes as in step M83 |
| `later_repeats` | where `repeats` holds, the second half would have the same last sum and the same end |
| `find_same` | **the reply is step M83's**, for every way, all rows and all limits |
| `find_first`, `find_second` | a half that is run is step M83's in every field |
| `skipped_work` | what step M83 would have reported for a half that isn't run |
| `seek_excl`, `seekValue_excl`, `seek_result` | exclusions and points hold for the original term |

## 3. When the second half can be left out, and what is charged

`repeats` asks for two things: the first half ended at a contradiction **in its first round**, and as many simplex steps are left as it took. The second condition matters, because the second half gets only what is left. With too few steps it stops for that reason, and the reply is another one (`few_steps`).

**What changes in the charges.** With a store alone nothing changes: rounds, simplex steps and divisors are counted as before, also where a sum came from the store. Where the second half isn't run, its work isn't reported. Step M83 reports one more round for it, as many simplex steps again as the first half took, and no divisor (`skipped_work`). No answer depends on that, since nothing runs afterwards.

By the kernel, in `M93Tests`:

| Case | Result |
| --- | --- |
| **A repeated first round** (`repeated`) | refused with 10 bits, as in step M83, and the second half isn't run. With only a store it is run, and the store knows the bits |
| **A refusal that isn't repeated** (`second_answers`): `9b + 4 ≤ 5a`, `6a ≤ 3b + 5`, `6b + 2 ≤ 9a`, with 4 bits | the first half ends at a sum that needs 6 bits, in round 2. The second half excludes the request |
| **Too few steps** (`few_steps`) | with one step the second half is run, with two it isn't |

## 4. What it saves

`scripts/m93/PROTOCOL.md` was fixed and committed before the first run, and all 7,000 requests are new: 4,000 with small numbers and 3,000 with long ones. All ways but `stop` gave step M83's reply and evidence on every request.

| | Small numbers, instructions | Long numbers, clock, 64+64 | 64+128 | Long numbers, instructions, 64+64 | 64+128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| step M83 | 13.67 · 10⁹ | 11.07 s | 11.11 s | 139.9 · 10⁹ | 139.6 · 10⁹ |
| the new code with an empty store | +1.2% | +5.0% | +1.1% | +0.4% | +0.4% |
| refused sums carried over | +1.4% | +5.1% | +2.4% | +0.4% | +0.4% |
| all sums reused | +1.0% | +6.3% | +5.4% | +2.2% | +2.2% |
| no repeated first round | +1.2% | +2.8% | +0.8% | +0.2% | +0.4% |
| both | +1.0% | +0.9% | +5.8% | +2.0% | +2.2% |
| `stop`, the broken control | 0.0% | +2.4% | +1.3% | -0.4% | 0.0% |

**By the rules fixed before the run, every way fails.** A way had to take 5% less time on long numbers with both limits, and at most 1% more instructions on small ones. None takes less time. The clock is uneven by some percent: `stop` does no more work than step M83 and shows 2.4% more.

- **The store knows many sums, and that doesn't help.** On small numbers it was asked 143,664 times and knew 74,720 sums (52%). On long ones it was 503,829 and 120,664 (24%), with 64+64. But the rows have three to five entries, and looking them up, hashing them and comparing them costs as much as adding them.
- **Carrying only the refusals saves one estimate** for each repeated last sum. The second half has done all its work by then.
- **Leaving out a repeated first round does halve the work, where it applies**: 729 of the 3,000 long requests with 64+64, 48.8 ms together before and 24.7 ms after. All 3,000 take 11 seconds, because the time goes to searches with many rounds. With 128 bits for the last sum it applies to 74.
- **On `joined5` alone it saves 17% of the instructions** with 64+64. There 308 of 500 requests end in this way.

**Repeated last sums on the new requests**, with 64+64:

| Set | Refused in the first half | Same sum in round 1 | Same sum later | Another sum, refused | Another sum, excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| `middle` | 39 | 38 | 0 | 0 | 1 |
| `long4` | 227 | 224 | 1 | 2 | 0 |
| `stretched4` | 160 | 159 | 0 | 0 | 1 |
| `joined5` | 308 | 308 | 0 | 0 | 0 |
| **All** | 734 | 729 | 1 | 2 | **2** |

The two in the last column are the answers that `stop` loses. With 128 bits for the last sum it lost none here, but that isn't proved, and `second_answers` shows that such requests exist.

## 5. What this suggests

- **P1. Don't add a store of sums.** Step M83's proposal P4 is answered: half of the sums are there already, and taking them from there isn't cheaper.
- **P2. Don't stop at a first refusal** (step M83's proposal P3), unless with the condition of `repeats`. That one is safe and needs only a comparison, but it isn't worth a change for its time alone.
- **P3. For a faster search, look at the long runs of rounds first.** The requests that repeat their first round take 0.4% of the time. I expect more from the simplex tables than from the sums, but I haven't measured their share here.

All systems are generated. Nothing here says how long the numbers in users' queries are.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build`, then `scripts/m93/run.sh DIR` (one hour, needs valgrind). For section 1, `m93 FILE 64+64 repeats` on step M83's five sets with long numbers.

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| The reply and the evidence are step M83's | `find_same`, and `summary.py` on every request, way and limit |
| With a store alone the reported work is the same, too | `find_first`, `find_second`, and `summary.py` |
| The store and the finder, on small examples | Lean's kernel (`M93Tests`) |

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 9c48a28c: `lake build --wfail` (2,659 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m93/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M93Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** nothing that this step needs. Whether a repeated first round is worth leaving out for other stops than a contradiction wasn't looked at.
