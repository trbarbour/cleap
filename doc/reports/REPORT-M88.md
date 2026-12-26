# Report: step M88 (translate the contradiction, account for the size)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M88 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · translation: `Cleap/Bridge/M88Plan.lean` · bounds: `M88Size.lean` · tests: `M88Tests.lean` · measurement: `scripts/m88` · trace: `doc/trace/M88.md`

**A contradiction found after eliminations can be written out for the original rows, line by line, and step M23's check accepts the result** (`translate_check`). Step M70 had proved only that such a derivation exists.

- **Shared rows never need more lines than copies** (`shared_le`), and at most two for each row of the chain (`by_rows`).
- **On 2,293 generated cases sharing hardly mattered**: 5,265 lines against 5,277, fewer in 10 cases. The chains are short, and rows multiply in a chain faster than copies do.
- **Asking the finder about the original rows is better where it answers.** It answered in all 2,293 cases, with 2,374 lines in all. The translated ones are longer in 1,796 cases and shorter in one.

No rule, table, command or default is changed.

## 1. The translation

`translate share c D` takes a chain `c` of step M53 and a derivation `D` for its last rows. It works in two passes.

1. **From the end to the start**, `plan` collects the rows that `D` names, then the rows of the link before that they come from, and so on. Each row of a link comes from at most two:

   | Recipe | The row is | Lines |
   | --- | --- | ---: |
   | `keep` | a row without the hidden unknown | 0 |
   | `raise` | an upper bound, with 0 for the unknown | 1 |
   | `both` | a lower and an upper bound added up | 1 |
   | `meet` | the same, after exact integer bound tightening of one of them | 2: a division and a sum |

2. **From the start to the end**, `write` makes the lines. The unknowns that were taken out come back with zeros, and the unknowns that `D` names get their original numbers.

The chain doesn't record recipes. `made` finds them from the rows, and `made_needs` proves that they give step M44's rows in the same order.

**`translate_check`**: if every guard has one coefficient for each unknown and `D` passes step M23's check on the last rows, then `translate share c D` passes it on the original rows, with either value of `share`. The result is an ordinary derivation. Whoever checks it needs neither the chain nor this step.

## 2. Bounds on the lines

Let `k` be the number of links, `u` the number of places where `D` names a row, and `|D|` its lines.

| Theorem | Says | Holds for |
| --- | --- | --- |
| `translate_lines` | exactly `|D|` plus the costs of the needed rows | both |
| `by_rows` | at most `|D|` + 2 · (all rows after each link) | shared rows |
| `by_depth` | at most `|D|` + 2 · u · (2^k - 1) | both |
| `shared_le` | shared rows need no more lines than copies | both |

- **The number of links alone bounds nothing.** `depth_alone` has one link and one row, used `u` times. With copies that adds `2u` lines, which is `by_depth` with equality. With shared rows it adds two.
- **The branching hypothesis is a theorem here.** `by_depth` needs that a row has at most two parents (`uses_le`) and it counts the uses.
- **What "copies" means:** a needed row is written once for each use. Its lines are as many as with repeated substitution, but every user names the first copy, so the others stay unused.

## 3. Bounds on the numbers

- **`translate_numbers`: the translation has no number that is larger than all of those it starts from.** A coefficient or constant is at most the largest in the chain's rows and in `D`. A multiplier or divisor is at most the largest magnitude, or in `D`.
- **`chain_within`: the rows themselves grow by at most a factor `2 · d` for each link**, with `d` the link's magnitude. So the bound for the chain is the largest original number times the product of these factors.
- So growth comes from eliminating, not from translating. In `larger_rows` one link with magnitude 90 takes 10 to 162. The bound is 1,800.

## 4. Small cases

| Case | Result (`M88Tests`, worked out by the kernel) |
| --- | --- |
| A diamond, four links: `1 ≤ t ≤ s`, `s ≤ p`, `s ≤ q`, `p + q ≤ a ≤ 1` | six lines, and `1 ≤ s` has one that two others name. Seven with copies (`diamond_shared`, `diamond_copied`). The original term has no total value (`diamond_excl`) |
| Its neighbour with a solution, `a ≤ 2` | refused before and after (`diamond_loose`) |
| A hidden unknown with bounds of one kind, or in no guard | no line is added, only names change (`oneSided_back`, `unused_back`) |
| A hidden unknown that vanishes in a sum | one line (`between_back`) |
| An unknown of `D` behind a hidden one | gets its original number (`gap_back`) |
| `2a + 1 ≤ 2t ≤ 2a + 1` | the chain has the row `1 ≤ 0`. The translation divides first: `a + 1 ≤ t` (`tight_back`). Without the division the sum says `0 ≤ 0` (`tight_without`) |
| A guard with one coefficient for two unknowns | the chain accepts it, step M23's check doesn't, so the translation is refused (`narrow_refused`). The hypothesis of `translate_check` is needed |
| A line of `D` of the wrong length, or a row that isn't there | refused before and after (`line_refused`, `no_row`) |
| Step M70's example `back_again` | four lines (`back_again`) |

## 5. Measurement

`scripts/m88/PROTOCOL.md` was fixed before the first run. The five sets are step M70's, and none was made for this step. The chain takes out all unknowns but the first in the written order, with at most 100 rows, and step M46's finder gets its last rows. A case is a request that is excluded there after at least one link.

| Set | Cases | Links, most | Lines after the chain | With copies | Shared | Finder on the original rows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `known`, 45 | 1 | 2 | 1 | 3 | 3 | 2 |
| `fresh`, 2,000 | 632 | 3 | 644 | 1,486 | 1,483 | 652 |
| `wide`, 2,000 | 270 | 3 | 277 | 661 | 659 | 278 |
| `m45`, 4,345 | 1,354 | 5 | 1,368 | 3,031 | 3,025 | 1,404 |
| `thousands`, 1,000 | 36 | 2 | 38 | 96 | 95 | 38 |

- **The rest aren't cases:** 3,257 have a point, 3,130 are excluded but the chain stopped before its first link, and 710 have no answer.
- **All 4,586 translations pass** step M23's check, and `scripts/m26/join.py` works them out again without Lean. Lines, numbers and multipliers were within the bounds in each.
- **Numbers:** at most 21 binary digits in `m45`, where the last derivations have 19 and the chains 29. The bound of `chain_within` is up to 59 digits above the chain (`thousands`), so it is safe and loose.

**A family made to be bad for copies** (`doubled`): `s_k ≥ p_k + q_k` with both at least `s_(k-1)`. In principle copies double at each level. But the rows of an uncleaned chain multiply faster: with 100 rows it stops after 5 links, with 12 lines against 8. With 1,000 rows, a set added after the first run, it stops after 8 links and 28 lines against 12.

Milliseconds of the compiled code for all cases of a set. Each case counts with its median of three runs.

| Set | Chain and finder | Translate and check, copies | Shared | Cases slower with sharing, by |
| --- | ---: | ---: | ---: | ---: |
| `known` | 0.01 | 0.02 | 0.01 | 0 |
| `fresh` | 6.97 | 3.14 | 3.10 | 280, 0.08 |
| `wide` | 2.54 | 1.19 | 0.93 | 2, 0.00 |
| `m45` | 8.84 | 6.06 | 5.13 | 22, 0.00 |
| `thousands` | 8.48 | 0.83 | 0.50 | 3, 0.01 |

**These times are too short to rank the two ways.** In a first run of the same program `m45` had 7.09 with copies and 7.24 shared. By the rule fixed before, sharing is recommended: no case has more lines, and the times are less or within 5% in both runs. The reason to choose it is `shared_le` and `by_rows`.

## 6. What this suggests

- **P1. Ask the finder about the original rows first**, as step M70 advised. A translation is for a contradiction that is found after an elimination and not before. None of these cases is one.
- **P2. If a translation is used, share rows.** It costs nothing and is the only way with a bound that doesn't double with each link.
- **P3. To store or show evidence for the original question, a translation is enough**: the chain needn't be kept.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m88/run.sh DIR` (ten seconds after `lake build`).

**Open:** whether the shared derivation is ever shortest, which isn't claimed; removing rows of the chain that others imply before the translation; the kernel's time on translated evidence, which wasn't measured. All systems are generated, so nothing here says how often a user's query leads to such a case.

**Timing:** one container with 4 cores and nothing else running, compiled Lean. The second of the three runs has the two ways exchanged.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m88/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M88Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks the evidence by other code.
