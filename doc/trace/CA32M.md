# Step CA32M: a declined search goes on at a second desk with its own budget (28 December)

Source: the brief CA32M in `doc/TASK-AGDA-CA32.md` (#1315), over CA31M (#1265), CA30M (#1233) and CA29K. Base `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32M.md`. New files only: `agda/clients/CA32M/`, `agda/test/refused/CA32M/`, `agda/ca32m/`, `agda/caf3/inventory/CA32M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The last frame of a desk that declined a page has the text at T | `Moving.frame-of` | `Right.frame-at-end`, `after-decline`; `Controls.stops`; `run.py check`, part 2 |
| R2. Reopening at a fresh desk with a budget of its own | `Moving.Budget`, `going-on`, `at-desk` | `Right.goes-on`; `Controls.enough`, `two-pages` |
| R3. The same suffix as a search that never stopped: answers, order, number of transitions, status | `Right.suffix` | `Right.goes-on`, `never-stopped`; `run.py check`, parts 1 and 2 |
| R4. Explicit premises on room, replay, commands and fuel | `Right.Arrives`, `Enough`, `Covers`, `reserve` | `Right.goes-on`; `run.py check`, part 1, with just enough and one less |
| R5. Accounts of all desks, failed attempts included | `Moving.attempts` | `Right.accounts`; `Controls.all-tries`; `run.py check`, parts 1, 2 and 4 |
| R6. T−1, and T | | `Right.one-short`, `declined-again`; `Controls.below-T`, `at-T`, `one-less`, `kept-with-T`; `OneLess`, `CreditT` refused |
| R7. A changed query | | `Right.other-query`; `Controls.changed-query`; `OtherQuery` refused |
| R8. No refill is inferred from a refusal | `attempts` takes all budgets from its caller, and a caller stops at a refusal | `Right.in-vain`; `Controls.in-vain`, `no-refill` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA32M/{Moving,Steps,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA32M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA29K.Program` |
| `ca32m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA32M/*` | Refused, outside both | The core's | None |

`Moving` imports `CA31M.Adding` as it is, and no proof. `Right` uses CA31M's `same-lines` and `limits`, and CA30S's `same-lines`, to work at CA30M's desk, which scans. `Steps` uses CA23D's `Within` for the search at T, and `Right` uses `only-own` and `one-text` of Saved for the text.

## Manual checks

`python3 agda/ca32m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca32m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The credit is T and what the pages need, and not T (R4).** The replay spends T. A desk that declines pages wants T free once more before the first page, and more before later ones, since the number grows. `reserve` is the largest number at which a page begins. A first version of the theorem asked for T only, and `Controls.at-T` is the counterexample.

**The caller stops at the first word that it didn't ask for (R8).** It never asks again at the same desk. `in-vain` says that this would not help, however often it is done and whatever the pages and the room are.

**The next budget comes from outside (R8).** `attempts` has the list of all budgets from the start. It goes to the next one if no page came, and makes none.

**What a desk said is passed on as an argument (R5).** `attempts` uses it twice: it is given out, and looked through for a page. Named by `where`, it was worked out twice by the compiled client. GHC's counts showed it. No proof can, as the values are the same.

**The room of the theorem is enough, and isn't the least.** It is given by CA31M's rule, by which each reply leaves room for the last frame. `run.py` compares the client with the model at smaller rooms, too.

## Left open

A search whose last frame can't be sent, because the first desk's room was too small for any frame. The number of desks for a whole search with small credits.
