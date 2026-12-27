# Report: step M114 (what to keep of "no solution" while the guards change)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M114 · base: main 9bae6434adebca59ee41a5746efa68aa2b2c683a, Lean 4.36.0 · theory: `Cleap/Bridge/M114Keep.lean` · tests: `Cleap/Tests/M114Tests.lean` · measurement: `scripts/m114` · trace: `doc/trace/M114.md`

**Keep the derivation, but only with the rows that it names.** Such a short derivation carries "no solution" over as many edits as the names of the used rows do, and it survives a changed bound that the names don't.

- **For a derivation after each edit** it takes 59 to 86% of the time of finding one again from the names, in all six sets. This meets the rule fixed before.
- **For yes or no only**, names and short derivation are about equal (92 to 100%), and the rule prefers neither.
- **A new run of step M53 each time is a hard baseline.** For yes or no it takes the least time of all in five of the six sets, and it finds more. For derivations the short one is faster in five, and equal in one. So by the rule, keeping is recommended over it for neither.
- **An edit can only make the end wrong, not a line** (`verdict`). Leaving unused lines out never changes what an edit does (`small_verdict`).

No rule, table, command or default is changed.

## 1. What is proved

| | |
| --- | --- |
| `write`, `write_check` | step M89's evidence as a derivation about the original rows, from step M52's cleaned rows, for any number of links. **Step M23's check accepts it, always** |
| `gate`, `gate_error` | a derivation from outside is checked as it is. What is returned otherwise is the check's own refusal. Only an accepted one can be made shorter (`Kept.small`) |
| `verdict` | if each named row is found again with its coefficients, whatever its constant is, the derivation is accepted, or refused because **the last row holds now**, with its number |
| `small_verdict` | without the unused lines the verdict is the same, with the same number |
| `after`, `after_reuse` | step M99's reuse, with the reason where it finds nothing: a row that is gone, or a refusal |
| `Keeper`, `Held`, `Held.sound` | step M105's stream with any kind of evidence. "No solution" is true whatever is kept |
| `Held.stops` | a stop is step M52's own |
| `Cert.shown`, `again?` | a derivation for the rows of the moment. Its type says that it is accepted |

| Design choice | Instead of | Why |
| --- | --- | --- |
| One stream with the evidence as a parameter | a stream for each kind | the ways differ in nothing else, and soundness is proved once |
| The derivation comes from step M89's evidence | from another finder | all ways start from the same contradiction |
| It stays the first one | the one worked out last | a constant that got smaller and larger again loses nothing |
| It is written when an edit first asks for it | at once | a stream that only grows never pays for it |

## 2. One edit at a time

`a + 4 ≤ t`, `s ≤ t + 5`, `t ≤ s`, `s ≤ a + 1`. The second one isn't used. All of this is checked by the kernel.

| Edit | Names | Whole derivation | Short one | Test |
| --- | --- | --- | --- | --- |
| the bound 4 becomes 6 | stays | stays | stays | `bound` |
| **the bound becomes 3**, still no solution | **lost** | stays, 2 is left at the end | stays | `bound` |
| it becomes 1, and there is a solution | lost | lost, "0 holds" | lost, "0 holds" | `bound`, `reasons_after` |
| the unused row gets weaker | stays | stays | stays | `unused_weaker` |
| **the unused row goes** | stays | **lost**, the row isn't found | stays | `unused_gone` |
| an ancestor of the last row goes | lost | lost | lost | `ancestor_gone` |
| `t ≤ s` becomes `2t ≤ 2s` | stays | lost | lost | `multiple` |

**The original refusal comes first** (`refused_first`): a derivation with a wrong line that nothing uses is refused by `gate`, with the line and what it should say, although the short one is accepted.

## 3. Coverage in the streams

7,254 streams with 16 edits each, from step M35's four generated sets, a held-out one (`later`) and one with longer chains. Requests with a row that can't hold by itself are left out. The classes of edits are equally frequent because I chose them so.

**Evidence carried over**, among the edits before which all three had evidence:

| Edit | Edits | Names | Whole | Short | No solution afterwards, by any way |
| --- | ---: | ---: | ---: | ---: | ---: |
| **named bound**, a used row changes | 3,711 | 2,130 | 3,077 | 3,080 | 3,331 |
| only others change | 2,352 | 2,352 | 2,339 | 2,345 | 2,352 |
| **weaker**, a used row | 1,766 | 504 | 1,238 | 1,234 | 1,427 |
| another row | 4,414 | 4,414 | 4,398 | 4,402 | 4,414 |
| **dropped**, a used row | 1,879 | 229 | 169 | 245 | 821 |
| another row | 4,643 | 4,643 | 1,107 | 4,583 | 4,643 |
| stronger | 5,712 | 5,712 | 5,712 | 5,712 | 5,712 |
| another order | 6,009 | 6,009 | 6,009 | 6,009 | 6,009 |
| a multiple of a row | 6,018 | 6,018 | 1,176 | 4,400 | 6,018 |

A changed row counts as used if step M105 accepts it for one of the names. The names then survive every edit of other rows, and `kept.py` insists on it. The derivations can be about other rows by then, and so a few differ.

- **The short derivation and the names carry over equally often in all**, 32,010 and 32,011 of 36,504, with opposite strengths: a smaller constant against a multiple. Without multiples it is 27,610 against 25,993 of 30,486.
- **The whole derivation fails when an unused row goes**, because it looks for all rows of the system in which it was found.
- **Leaving lines out does nothing here:** there was no unused line in 4,334 pairs. All of the gain comes from the rows. This agrees with step M101, which found the same for step M88's shared rows.
- **Why it is lost** (short one): 1,342 times the end holds, 3,181 times a row is gone. No line was ever refused. Where both derivations were of the same moment and found their rows, they had the same verdict in 4,616 of 4,616 edits.

**Known moments without a solution**, of 60,233 that some way knows:

| Step M53 again | Forgotten at each edit | Names | Whole | Short |
| ---: | ---: | ---: | ---: | ---: |
| 60,107 | 51,803 | 52,396 | 52,166 | 52,445 |

Step M53 finds more because it takes out an unknown with any coefficient. In `fresh` the others know only 41% of what it does, and in the other sets 91 to 100%.

## 4. Time and size

Compiled code, all six sets, with the search where nothing could be carried over. Each time is the median of five runs. A moment is an edit or the start.

| | Step M53 again | Forgotten | Names | Whole | **Short** |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Yes or no**, µs for a moment on average | **10.1** | 17.4 | 12.7 | 16.3 | 13.2 |
| median of one edit | 6.7 | 9.6 | 6.1 | 8.3 | **5.9** |
| 99 of 100 edits are below | **54** | 125 | 110 | 122 | 107 |
| **With a derivation each time**, on average | 17.3 | | 20.7 | 17.1 | **13.6** |
| median of one edit | 10.1 | | 12.6 | 8.1 | **5.8** |
| 99 of 100 edits are below | **110** | | 129 | 135 | 114 |
| numbers kept for one piece of evidence | 0 | 0 | 14 | 70 | 32 |

**By set**, as parts of the other's time:

| | `fresh` | `unit` | `sparse` | `difference` | `later` | `long` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Yes or no: short against whole | 0.95 | 0.86 | 0.83 | 0.81 | 0.82 | 0.76 |
| names against short | 0.98 | 0.92 | 0.93 | 0.97 | 0.96 | 1.00 |
| short against forgotten | 0.98 | 0.94 | 0.85 | 0.74 | 0.77 | 0.65 |
| names against step M53 | 1.10 | 0.94 | 1.03 | 1.64 | 1.41 | 1.39 |
| short against step M53 | 1.11 | 1.02 | 1.10 | 1.70 | 1.47 | 1.39 |
| Derivations: short against names | 0.86 | 0.65 | 0.66 | 0.59 | 0.61 | 0.68 |
| short against step M53 | 0.86 | 0.63 | 0.65 | 1.00 | 0.87 | 0.79 |

A second run had the same counts, and each of these ratios within 0.02.

**The rules fixed before:**

| Rule | Result |
| --- | --- |
| short instead of whole: knows as much, at most 2% slower | **met** in all six sets |
| for yes or no, names or short: 10% faster in all sets | **not met by either** |
| for derivations, short instead of names: 10% faster in all sets | **met** |
| for yes or no, keeping instead of step M53: 10% faster in all sets | **not met**, slower in five sets |
| for derivations, the same | **not met**: `difference` is equal |

- **Where keeping loses is the search**, not the evidence. An edit with evidence takes the short one 2 to 3 µs. But step M52's driver, which has to run again after a loss and for all ordinary replies, takes about twice as long as step M53's. Step M105 saw the same.
- **Step M53 has no derivation in 3,023 moments**, since I translate only a row that is left at the end, and not one beside a condition on remainders. From the names there is none in 48. The kept derivations always had one.
- **Losses:** the largest for one stream against forgetting were 0.41, 0.35 and 0.37 ms, for names, whole and short.
- **Allocation** wasn't measured. The table has the numbers kept instead.

## 5. What this suggests

- **P1. Whoever needs a derivation after each edit keeps the short one.** `#logic_neg_confirm` takes it as it is.
- **P2. Whoever needs only yes or no runs step M53 again**, unless most edits keep the contradiction.
- **P3. Lead, not measured: find with step M53, and keep the short derivation.** This joins the faster search with the evidence that costs 2 to 3 µs an edit. Step M125 compares ways to keep step M53's outcome and could include it.
- **P4. Before looking for a kept row, divide by the common divisor.** That would close the gap for multiples. I didn't try it.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Tests.M114Tests`; `scripts/m114/run.sh DIR` (2 minutes after `lake build`). `PROTOCOL.md` was committed before the first run. `recorded.txt` has the first run. Afterwards I added the medians of single edits and the count of unused lines to `kept.py`, and corrected how it tells used rows from others: it had compared the changed row with the name itself, which misses a used row that an earlier edit had made stronger. Nothing else changed, and no rule depends on it.

| What | By |
| --- | --- |
| "No solution" | `Held.sound`, and a search through small numbers in every such moment |
| Derivations | step M23's check, by their type. For step M53's by running it |
| Ordinary replies | the same in all four ways of the stream, and step M89's in every moment |

**Open:** how real edits are distributed, on which the comparison depends; `small_verdict` is proved for the lines, and for the rows it is measured only; allocation.

**Timing:** one container with 4 cores and nothing else running, compiled Lean.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; the seven `scripts/check-*.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M114Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the theorems and `M114Tests`. For the measurement also the compiler and the Python scripts.
