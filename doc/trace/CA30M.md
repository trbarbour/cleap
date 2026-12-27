# Step CA30M: large pages at the shared desk (27 December)

Source: the brief CA30M in `doc/TASK-AGDA-CA30.md` (#1203) and the reviews of CA29K and CA29L in `doc/REVIEW-AGDA-CA29.md`, over CA29K (#1184), CA29L (#1195) and CA27Q (#1077). Base `087b1f369ed54d39dcb70968ec6951830119a4de`. Report `doc/reports/REPORT-CA30M.md`. New files only: `agda/clients/CA30M/`, `agda/test/refused/CA30M/`, `agda/ca30m/`, `agda/caf3/inventory/CA30M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA29L's pages in CA29K's own desk | `Returning.page-with`, over `CA29K.Room` as it is | `Right.followed`; `Controls.fits`; `run.py check`, part 1 |
| R2. The way back and the last replay are both reserved before the old search is let go | `Returning.way-back`, `set-aside` | `Right.move-pays`, `Paid-first`, `balances`; `Controls.at-the-cap`; `NoReplay` refused |
| R3. Too little credit: keep the old search, or refuse before any work | `When-short`, `Returning.declined` | `Right.followed`, `same-reply`; `Controls.one-too-few`, `one-too-few-declined`; `OneTooFew` refused |
| R4. What is reserved for other searches isn't used, nor lent to them | `way-back` looks only at what is free | `Right.Paid-first`; `Controls.not-from-others`, `nothing-lent`; `Lent` refused; `run.py check`, part 1 |
| R5. The output is atomic | `CA29K.Room.taken` | `Right.pages-right`, `within-room`; `run.py check`, part 2 |
| R6. The place of every search is unchanged after a failure | the desk after a move | `Right.told-stays`, `stays-put`; `Controls.goes-on` |
| R7. Vetoed work is charged | `CA29K.Room.charged` | `Right.balances`; `run.py check`, part 5 |
| R8. A notice for the last command, with two searches open, and one unit too little | | `Controls.at-the-cap`, `one-too-few`, `both-at-the-end`, `not-from-others`, `room-ends` |
| R9. Live memory on success and failure | nothing of the old search is in `set-aside` | `run.py check`, part 4, and `measure` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30M/{Returning,Compared,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA29K.Program` |
| `ca30m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA30M/*` | Refused, outside both | The core's | None |

`Returning` imports no proof, and nothing of CA29L: its session holds one search, and only its idea is used. Everything imported is in the base. CA30L isn't used. The model in `run.py` takes one command, the frames and what is owed from the model of `ca29k/run.py`, and models anew what a page leaves behind.

## Manual checks

`python3 agda/ca30m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca30m/recorded/` has the measurements. No time is a threshold. One check bounds live data: at most 10 MB where the old search isn't kept, and at least 50 MB for a page of 50,000 where it is.

## Decisions, and what was rejected

**One reservation serves both purposes (R2).** The brief asks for a rollback and a final replay. They are never due together: before the replay is made, it is what the last frame needs, and after it the search is ready and its last frame needs none. A second reservation would only make more pages fall short. The proof is that the last frames always come (`recovered`) and all sums add up (`balances`).

**The way back is the desk after a move to the search's own store (R2, R6).** So CA27Q's accounting and its theorems for a move are used, and no new kind of state is needed.

**It is made whole before the page.** If a part of it waited to be computed, it would hold the old search, and nothing would be saved.

**What is free after a page that was sent is free again.** So a run of pages needs one replay set aside, not one for each.

**Both ways without credit are offered (R3).** Neither is better for all callers: one costs memory, the other an answer.

**A desk that pays the replay out of other searches' reserves was rejected (R4).** One of their last frames could then not be made.

## Left open

The desk isn't offered in Saved. What is owed is still computed by a scan for each command. That is CA30L's subject, and joining both is CA30S's.
