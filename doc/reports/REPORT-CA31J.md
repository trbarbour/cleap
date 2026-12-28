# Report: step CA31J (many small demands for one ticket)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA31.md` (PR 1259), CA31J · Trace [`doc/trace/CA31J.md`](../trace/CA31J.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31J/`](../../agda/clients/CA31J), [`agda/test/refused/CA31J/`](../../agda/test/refused/CA31J), [`agda/ca31j/`](../../agda/ca31j)

## 1. Answer

**A batch of demands compares the question's code once, and nothing else changes.** Each demand still gets its own reply, with its verdict or bounds and the units that are left. At the end there is one ticket. For any question, code, ticket and list of units, replies and ticket are the ones that CA30J gives if every demand brings the code. This is proved.

**Another code is refused before any work,** by the comparison alone.

**255 grants of one unit take 10 ms instead of 45.** That is the time that 255 demands without any code take. For two large grants nothing shows: 9.4 ms against 10.2.

**One case differs, on purpose.** Without a demand, checking one by one never looks at the code, so another question's code goes through. A batch refuses it.

**Recommendation:** offer the batch to clients that give many small grants, beside CA30J's `resume`. For two or three demands there is no reason to change.

## 2. How it works

| Module | Content |
| --- | --- |
| `Batch` | `each-of`, the demands one after the other; `batch`, with the code first; `one-by-one`, CA30J's demands with the code each time; `short`, a step that stops looking after the end |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

**A `Run` has its question in its type,** as CA30J's saved reply has. So the replies of a batch can't go on as another question.

**The interpretation is fixed** for a desk, as in CA30J: one function from codes to questions. Only codes are compared, which are lists of numbers. No function is.

**`short` leaves out two things.** A grant of no unit returns the saved reply as it is. After a verdict, the units are handed back without a look at the plan's pieces. The credit and the units granted are counted in both ways.

## 3. What is proved

For every step that counts its units, so for `short` and for CA30J's own `more`.

| Statement | Name |
| --- | --- |
| **Each reply is that of one demand for all units granted so far** | `EACH-REPLY` |
| At the end all units are granted, and the last reply is that of one demand | `all-granted`, `last-reply` |
| Both steps give the same replies and the same last one | `same-replies`, `same-last` |
| Every verdict and all bounds on the way are right about the final number | `all-truthful` |
| **After a verdict all later replies repeat it, and hand back every unit** | `after-the-end` |
| Two batches one after the other are one | `two-batches` |
| **One comparison is enough: the batch is what demands give that are checked one by one** | `once-is-enough` |
| The same for every code, if there is a demand | `as-one-by-one` |
| Another code is refused, for every list of units | `batch-refuses` |
| Without a demand only the batch refuses it | `no-demand` |

## 4. Controls

The question is CA30J's: do all 8 rows of `deep` win? Seven do.

| Case | What happens | Name |
| --- | --- | --- |
| Are there 7? Grants of 1, 1, 4 and 2 | Bounds 4 to 8, then 6 to 8, then yes with 3 units back, then 5 | `on-the-way`, `the-short-way` |
| No unit, twice in a row at the start, and between other grants, also after the end | The reply stays, bounds and credit too | `zeros` |
| Early end: no after 3 units, then 9 more | No again, 9 back | `own-batch` |
| Another code, a shorter one, another one without a demand | Refused | `refused-codes` |
| The own code without a demand | No reply, the ticket as it was | `empty-batch` |
| Another code without a demand, one by one | Goes through | `let-through` |

| Wrong account | Refused file |
| --- | --- |
| The last verdict for an earlier demand | `LastForAll` |
| Units used up after the end | `UnitsKept` |
| A batch's reply for another plan's question | `OtherQuestion` |
| Another code let through without a demand | `EmptyBatch` |

I also planted eight faults in copies. The types of `Batch` refuse two: units that aren't handed back, and units that aren't counted. The proofs in `Exact` refuse the other six: only the last reply kept, each demand on the first ticket, a unit used up by a grant of none, no comparison of the code, the old ticket returned, and later demands dropped after the end.

## 5. Compiled

[`agda/ca31j/run.py`](../../agda/ca31j/run.py) compares each reply and the last one with an account in Python that counts rows. **4,257 lists of up to six grants agree** in five ways: in a batch with either step, one by one with the code and without it, and as one demand. 2,520 have a grant of no unit, 598 no grant at all, and 445 go on after the end. If the first question's reply goes on as the second question, 695 lists show it.

**Work in the running program,** by GHC's own counting, for a full plan with 255 splits and a code of 2,316 numbers:

| Rows wanted; grants | Steps over codes: batch, one by one | Bounds added: `short`, `more` | Solver starts, all ways |
| --- | ---: | ---: | ---: |
| 1; 255 of 1 | **2,317**, 590,835 | 81, 2,304 | 2 |
| 1; two | 2,317, 4,634 | 46, 55 | 2 |
| 128; 255 of 1 | **2,317**, 590,835 | 16,641, 33,024 | 128 |
| 257 of 256; 255 of 1 | **2,317**, 590,835 | 65,536, 65,536 | 256 |
| 257 of 256; 255 of none, then 255 | **2,317**, 593,152 | 32,897, 33,152 | 256 |

**Times** in milliseconds for 5 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.40 (2.97 to 3.72).

| Rows wanted; grants | Batch, `short` | Batch, `more` | One by one, with the code | Without a code | One demand |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1; 255 of 1 | **10.23 (10.02 to 12.04)** | 10.81 (9.98 to 11.60) | 45.30 (44.41 to 46.40) | 9.91 (9.10 to 10.85) | 9.25 (8.78 to 10.56) |
| 1; two | 9.43 (8.86 to 10.30) | 9.61 (9.01 to 10.26) | 10.20 (9.59 to 11.37) | 8.48 (8.22 to 9.46) | 9.66 (8.93 to 10.95) |
| 128; 255 of 1 | **17.73 (15.71 to 18.62)** | 18.16 (17.96 to 19.96) | 51.93 (51.57 to 56.74) | 17.10 (16.34 to 18.07) | 14.53 (14.11 to 15.46) |
| 128; two | 13.94 (13.44 to 14.60) | 13.70 (13.12 to 14.37) | 14.35 (13.26 to 15.84) | 13.56 (12.15 to 14.28) | 14.39 (13.82 to 16.04) |
| 257 of 256; 255 of 1 | **30.70 (28.67 to 32.32)** | 31.46 (29.09 to 33.12) | 66.06 (63.70 to 71.15) | 31.94 (29.20 to 34.77) | 21.58 (20.48 to 22.14) |
| 257 of 256; two | 22.38 (21.23 to 23.34) | 21.59 (21.10 to 22.37) | 22.60 (21.98 to 24.18) | 21.70 (20.91 to 23.13) | 21.77 (21.30 to 22.91) |
| Another code; 255 of 1 | 9.36 (8.21 to 9.94) | 9.14 (8.67 to 9.86) | 9.41 (8.20 to 10.24) | | |

**What this says:**

- **The comparison was all that small grants paid extra for codes.** It is linear in the code and was repeated for each grant.
- **`short` saves steps and no time that shows.** Its ranges overlap those of `more` in every case. I would take `more`, which is less code.
- **Many small grants still cost more than one large one** if the search is long, since each has its own bounds.
- **A refusal takes what reading the request takes.** The last line has two codes to read and no search.

Four processors, a load of 0.75 before the start. While the timing ran there were some short Agda checks on that machine. The rounds are interleaved, so they touch all ways alike. All cases are in `times.txt`, all rounds in `raw.csv`.

## 6. Limits

- A ticket lives in one process, as in CA30J. There is no stored format.
- The code stands for its question only through the desk's fixed function. Two codes of one question are different codes.
- All replies of a batch come in one list. They are made on demand in the compiled program. The proof says nothing about that.
- The Python account knows full plans and small lists. The largest plan has 256 rows.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh` | Passed, all 12 parts, on 28 December, in one tree with the other two steps of this thread, which share no file with this one |
| `agda/caf2/run.sh roots $(cat agda/ca31j/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31j/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
