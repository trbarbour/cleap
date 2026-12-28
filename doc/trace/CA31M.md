# Step CA31M: saved searches in turn at a shared desk, and one part less to work out (28 December)

Source: the brief CA31M in `doc/TASK-AGDA-CA31.md` (#1259), over CA30S (#1250), CA30M (#1233) and CA30L (#1237). Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31M.md`. New files only: `agda/clients/CA31M/`, `agda/test/refused/CA31M/`, `agda/ca31m/`, `agda/caf3/inventory/CA31M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Several saved searches, small pages in turn and a large one between them | `Controls.Mixed`; `run.py`, `mixed`, `slices` | `Controls.at-the-number`, `sent`; `run.py check`, parts 1 and 2 |
| R2. T is added to a sum in place of the third part, if that is justified | `Adding.set-aside-too`, `page-with` | `Right.moving-adds` |
| R3. Service equal to CA30S, for both ways without credit | | `Right.as-joined` |
| R4. Final delivery equal to CA30S | | `Right.same-lines`, `same-books`, `limits`; `run.py check`, part 1 |
| R5. Refused with T−1, and done with T | | `Right.short-at`, `paid-at`; `Controls.at-the-number`, `one-too-few`, `one-too-few-declined`; `OneLess` refused |
| R6. A notice, and then no commands | | `Controls.at-the-number`, `not-too-long`; `run.py check`, part 1 |
| R7. No double reservation | | `Right.set-aside-once`, `not-again`; `Controls.again`; `Twice` refused |
| R8. How often a growing T forces a decline under fixed credit | | `Right.for-good`; `Controls.outgrown`, `just-outgrown`; `run.py check`, part 5 |
| R9. What it saves | | `run.py check`, part 4, and `measure` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA31M/{Adding,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA31M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA29K.Program` |
| `ca31m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA31M/*` | Refused, outside both | The core's | None |

`Adding` imports `CA30S.Joined`, `CA30L.Kept` and `CA30M.Returning` as they are, and no proof. `Right` uses CA30S's `as-scanned` and `limits`, CA30L's `step-right`, and CA30M's `told-stays`, `same-owed`, `move-pays` and `balances`.

## Manual checks

`python3 agda/ca31m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca31m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**The number is added to the sums with the search in them (R2).** At the desk to come back to, the last frame of the search is owed as before. Added to the sums without the search, that frame would be missing (`Compared.onto-rest`).

**The way back carries its number (R2).** CA30M's `Way-back` has only the desk. Looking the search up there again would cost what is saved. So `Adding` has a type of its own, and `Right` relates the two.

**`moving-adds` assumes nothing of the desk (R2).** CA30M's `move-pays` gives the same sums for desks that a caller can reach. A direct proof about the table is as short, and `as-joined` then holds whenever the sums agree with a scan, as CA30S's theorem does.

**The equality is with CA30S's desk itself (R3).** Both have the same type of reply. So `as-joined` is about replies, charges, desks and sums at once.

## Left open

The desk isn't offered in Saved. A name is still found by going through the table. A search whose number is larger than all credit left can only go on at a new desk with more credit.
