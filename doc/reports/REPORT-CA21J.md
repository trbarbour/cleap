# Report: step CA21J (counting distinct visible tuples)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA21.md`](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA21.md), CA21J · Trace [`doc/trace/CA21J.md`](../trace/CA21J.md) · Base `c48309a` · Sources [`agda/clients/CA21J/`](../../agda/clients/CA21J), [`agda/test/refused/CA21J/`](../../agda/test/refused/CA21J)

## 1. Answer

**Yes. The different values of any selected bits can be read out, each once, without listing a private completion.** The caller selects j bits, for any j. Each may be one that the caller sees or a common one of the search. The bits are decided one after another. For each decision CA20E's count says whether any completion is left, over all answers together. A prefix with none is dropped.

**The theorem is an equivalence:** a tuple is in the list exactly if some tagged completion of the answers of `Kics.Runtime.search` shows it (`exact`). Its first half gives such a completion, with the tag of its path and the private bits. No tuple occurs twice (`distinct`). So the length of the list is the number of different tuples.

**Adding the numbers of the paths fails.** With x free on two paths each path has two values of x. The sum is 4, and there are 2 tuples (`added-up`, `not-sums`).

**At a cut, a tuple that is there stays, and one that is missing may still come** (`stays`, `not-for-good`). Only the status `exhausted` settles the list (`final`).

All of it is in the verified core. Nothing was compiled or timed.

## 2. The parts

| Module | Content |
| --- | --- |
| `Tuples` | The part that runs: `Selection`, `tuple-of`, `any-left`, `tuples`, `tuples-now`. No proof |
| `Exact` | The equivalence with its witness, no repetition, and what a cut allows |
| `Controls` | Closed cases, and wrong ways |

Landed definitions used: CA20E's `completions`, `one-answer` and `readout-now`, CA19D's `Branch`, `Tagged` and `lifted`, CA19C's `runtime-noted` and `path-by-path`, CA18H's lists without repetition.

## 3. What is proved

For every selection, every search whose answers bring CA19D's alternatives, distinct keys, every fuel and all conditions of the caller:

| Statement | Name |
| --- | --- |
| **A tuple is in the list if and only if a tagged completion shows it. The first half returns the completion** | `exact` |
| **No tuple occurs twice** | `distinct` |
| The status is the runtime's, whatever the list holds | `same-status` |
| A tuple that is there stays with more fuel | `stays` |
| If the status is `exhausted`, more fuel doesn't change the list | `final` |
| A common bit can be selected, and shows what the tag says of it | `common-bit`, `shows-common` |

The brief asked for one or two bits first. The general case needed no more than an induction on the number of bits, so there is no separate small version.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| x is free on both paths, and the second path has four private extensions of each value: 10 completions | 2 tuples | `shared-seen` |
| The same, with the path's bit selected too | 4 tuples | `shared-others` |
| One bit selected twice | 2 tuples, not 4 | `shared-others` |
| Two paths with equal results | 2 tuples | `equal-returns`, `nothing-new` |
| A later path that adds no tuple | The list of the first path alone | `nothing-new` |
| No bit selected | One empty tuple if there is any completion, else none | `any-at-all` |
| A witness, computed | It shows the tuple and has two private bits | `back`, `back-shows` |
| A cut before the first answer in search order | One tuple, then both | `by-fuel` |
| A cut where the list is already whole | Same list, other status | `whole-at-cut` |

| Wrong way | It gives | Right | Shown by |
| --- | ---: | ---: | --- |
| **The numbers of the paths, added** | 4 | 2 | `not-sums`, `Added` refused |
| Completions taken for tuples | 10 | 2 | `Extensions` refused |
| The number at a cut as the final one | 1 | 2 | `not-for-good`, `CutAsWhole` refused |
| A whole list taken as `exhausted` | `cut` | `exhausted` | `WholeAsFinal` refused |
| Repetitions left out only between neighbours | 4 | 2 | `listed-first` |

Four refused files, each with an accepted twin. Adding is right if the selection tells the paths apart (`unnoticed`), so a test must use overlapping paths.

## 5. What a cut allows one to conclude

- Every tuple in the list is real, and has a witness. The length is a lower bound of the final number, because the list has no repetition and its tuples stay.
- A missing tuple says nothing.
- A list can be whole at a cut. The status can't show it, and it stays `cut`. With all 2ʲ tuples present the caller could conclude it without the status. I didn't add this rule.

The lower bound follows from `stays` and `distinct` by a short counting argument that I didn't write in Agda.

## 6. Limits

- The order of the list is by the bits, not by the search. New tuples at more fuel can come before old ones, as in `by-fuel`. A client that wants them as they are found needs another program.
- **The work can grow as 2ʲ**, with one question to the answers for each prefix that is alive, and for its two continuations. That is no more than the size of the result allows, up to a factor of about 2j, but the result itself can have 2ʲ tuples.
- Each question uses a count, although only "more than none" is asked. A satisfiability test that stops early would do. I didn't look for one.
- Distinct keys, and the same common bits for all alternatives, as in CA20E. Tuples of bits only.

**Recommendation:** use this readout where a caller wants different values, and CA20E's count where it wants completions. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh` | Passed. In the first run the parts `modules` and `studies1` passed, and `studies2` stopped at `WholeAsFinal`, whose expected text said `Status` for `Kics.Runtime.Status`. I corrected that line and ran the other parts again (`check.sh studies2 clients generator collision routes`). All passed. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca21j/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing. The remarks on work in section 6 are read off the program, not proved.
