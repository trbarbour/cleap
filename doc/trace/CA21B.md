# Step CA21B: a client that saves only its actual work (26 December)

Source: the brief CA21B in `doc/TASK-AGDA-CA21.md` (PR 724). Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21B.md`. New files only: `agda/clients/CA21B/`, `agda/test/refused/CA21B/`, `agda/ca21b/`, `agda/caf3/inventory/CA21B.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The number comes from counted replies alone | `Paging.pages`, over CA20I's `more-counted` | `Exact.same-pages`: each page's number is the sum of `used-by` |
| R2. Restoring keeps the exact session and all later replies, after any history | `Paging.go-back` | `Exact.back-again`, `goes-on`, from CA20J's `restored` |
| R3. A compiled cycle of saving, discarding, restoring and going on | `Program`, clients p and o | `run.py check`, parts 1 and 2 |
| R4. The replayed prefix is dropped before new answers come | `Paging.without-answers` | `run.py check`, part 4: no more answers are put in order than without saving |
| R5. Live paging, replay at every page, occasional restart | The period of client p | `Exact.same-pages` for every choice; `run.py measure` |
| R6. Transitions, retained data, reconstruction of old answers | `run.py` part 4; the driver `Marked` | The clients r (root held) and k (all answers again) as controls |
| R7. Duplicate answers | `Controls.equal-answers` | The tree c in `run.py` |
| R8. A long gap | The tree h in `run.py` | The model |
| R9. The last legal number and one past it | `Paging.read-back` | `Exact.real-taken`, `beyond-refused`; `Controls.last-number`, `one-past`; `OnePast` refused |
| R10. A summed quota is wrong | `Controls.answer-lost` | `SummedQuotas` refused; client q in `run.py` |
| R11. No proof in the executable | `Paging` and `Program` import none | `run.py check`, part 3 |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21B/{Paging,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA21B/Program` | Executable support | `--safe --cubical-compatible` | Strings and characters, for reading and printing |
| `ca21b/{Main,Marked}` | Drivers | `--cubical-compatible` | Input and output, the only postulate of each |
| `test/refused/CA21B/*` | Refused, outside both | The core's | None |

## Manual checks

`python3 agda/ca21b/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca21b/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**A builder and a seed, not a tree (R6).** CA18G has this for its searches. The client r shows what holding the root keeps.

**What to do after a page is looked at before the page is given out (R6).** If the client looked only when it goes on, the search would still be live in between, although the client has "put it away".

**CA20J's functions restated without answers, and proved equal.** Importing CA20J.Checkpoint would compile its proofs into the client.

**Two ways back.** `go-back` trusts the client's own number. `read-back` makes the last transition apart, so that it can refuse a number from outside.

**One theorem for all choices of when to save (R5).** Three theorems, for never, always and sometimes, would say less.

## Left open

The same with the compressed store. A bound on the work of checking an untrusted number (CA21D).
