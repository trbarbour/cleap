# Report: step CA11J (the shared Agda changes, and what is left to decide)

24 December 2026 · Claude for Timothy Barbour · Sources: [the brief of the joint review](../TASK-AGDA-AFTER-474.md), [the review through #488](../REVIEW-AGDA-THROUGH-488.md), [the review through #553](../REVIEW-AGDA-THROUGH-553.md) · Trace [CA11J](../trace/CA11J.md) · Sources [`agda/clients/CA11J/`](../../agda/clients/CA11J)

## 1. Answer

**Nothing that runs by default has changed.** The list of decisions and today's strict `join` are still the reference and the default. A client can now name another store and another `join`, and Agda proves that it gets the same answers, in the same order, with the same status and the same certificate.

**One plan should change.** Tim agreed on 24 December that the runtime's own `join` should wait. CA13A has since found that its memory can grow with the square of the number of answers, and has a stream that avoids this. Astra's review through #553 (section 1) advises to keep the runtime's `join` strict, and I recommend the same: the waiting one is offered by name, as now. The change of plan is Tim's to make.

## 2. The decision table

| Subject | State after these changes | Gain | Cost | Recommendation | To go back |
| --- | --- | --- | --- | --- | --- |
| **Interface.** The smaller certificate `Answers`, in modules apart from the search | In use. `check.sh` refuses a search below it | A client reads answers without the search or the bridge | One more record to keep up to date, `interface-imports.txt` | Keep | Revert change 2. Clients' imports still hold |
| **Join.** The runtime's own | Strict, as before | | | **Leave it strict**, as the review advises. This replaces the earlier plan | Nothing to do |
| **Join.** The waiting one, by name | `CA11J.Engines` | First answer of `triangle 128` with 0.13 MB allocated and not 21. After a cheap cut the status in 5 ms and not 84 | All answers and then the status: 88 MB and not 36 with 2^18 answers; on a chain to the left 48 MB and not 0.4 with 2,000 choices | Offer it for a first answer, or for the status alone (the review agrees) | The client names `reference` |
| **Stream** that ends with its status (CA13A) | Not in this step | All answers and then the status with 0.04 MB. A third of the time on a full tree, about the same as strict on `upTo 600` | The status alone needs the whole search | Offer it beside the outcome, for clients that read all answers and want the status last. The review advises the same. A change of its own | It is a module of its own |
| **Store.** Compressed paths | By name | `upTo 1500` in 164 ms and not 6,176. Never much slower than the list on generated programs | A module of about 100 lines and its proofs. Up to 15% slower than the plain trie on some shapes | Use it where speed matters. The list stays the reference | The client names `list` |
| **Store.** The plain trie | By name, for comparison | | Twice as slow as the list for a few choices very deep in calls | Keep it for comparison only | |
| **CI gate.** The audit in two classes | Prepared and rehearsed (CAF5). Last to go in | A new module without a class, or a proof that reaches executable support, fails in CI | An eighth Agda job of about 6 to 9 minutes, and one line for each new module | Switch it on, as agreed | Revert its PR. The other seven parts are untouched |

The figures are from [CA11B](REPORT-CA11B.md), [CA11C](REPORT-CA11C.md) and [CA13A](https://github.com/trbarbour/cleap/pull/547) (sections 4 and 5), and the first allocation from `ca11j/engines.py`. The times are medians on shared machines and can't be compared across reports.

## 3. What is left for Tim

1. **The runtime's `join`:** strict for good, with the waiting one by name (recommended), or waiting for everyone as planned before. The second is one line, `agda/ca11b/2-join.patch`.
2. **The stream as a second interface in the study.** Recommended, after CA13A has landed.

Neither blocks other work. No default engine, pin or foundational policy changes with this step.

## 4. What the shared examples now catch

The library had no call with three arguments, no binding that is read across another one, and no nested bindings of plain parameters. Four faults in the generator or its reader therefore passed everything that the library checks. Each is now refused by the library's own evidence:

| Fault | Found by | Shared example | Refused in |
| --- | --- | --- | --- |
| Colliding supplies from the third argument on | CA12F | `slotted` | `Coverage` |
| Two arguments exchanged in a call of three | CA12F | `slotted` | `Coverage` |
| A use of the outer variable read as the inner one | CA12H | `outerOfTwo` | `Agreement` |
| A binding of a parameter replaced by the parameter, in the wrong place | CA13F | `rebound` | `Agreement` |

A fault that the generator and the source reader make alike can only be found by a source term written by hand. So each new form of the source language should come with one, for each kind of binder.

## 5. Limits

- `Search.Programs` still uses the reference. An engine is chosen in `CA11J.Engines`, by clients of the study.
- Memory figures are seen at collections and are lower bounds.
- The types can't say which `join` waits, since all are equal by `refl`. `ca11j/engines.py` and `ca11j/frozen.py` compare what is allocated.
- A call inside a derived recursion step still takes at most two arguments (CA12E). Adopting its rules is a change of its own.
