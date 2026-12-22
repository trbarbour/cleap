# Report: step I6 (the two held pull requests: the build cache, then V18)

20 December 2026 · `doc/TASK-I6.md` · trace `doc/trace/I6.md` · measures `doc/integration/merge-log.md` sections 3.3, 3.4, 4

## 1. Merges

| Part | PR | Recorded `main` | Head | Landing run | Codex |
| --- | --- | --- | --- | --- | --- |
| I6.1 | 258 (CB1) | 1b2c55a | 02ee8d8 | [50649974078](https://github.com/trbarbour/cleap/actions/runs/50649974078), green, cold (no store to restore, no `.lake` from elsewhere: T2) | no finding on 02ee8d8 |
| fix forward | 263 | 15a29f6 | f06ebb8 | [50657246253](https://github.com/trbarbour/cleap/actions/runs/50657246253), green | no finding |
| I6.4 | 254 (V18) | 0d00090 | 9451658 | [50703890917](https://github.com/trbarbour/cleap/actions/runs/50703890917), green | no unresolved finding; last review clean on 0a9ad20 (the I6.3 fix); the refresh was a clean merge, so not asked again (C8) |

No other open branch was refreshed for these merges (acceptance 2): the other PRs that landed in the same period
were refreshed one at a time when each reached the front, under the ordinary procedure.

## 2. C3: the cache on the real tree (I6.2)

On `main` 1f824e8. Push run [50658950920](https://github.com/trbarbour/cleap/actions/runs/50658950920) restored
`main`'s store for c6c1234 (the previous `main`): 395 jobs built, 20.5 min. Manual run
[50658972971](https://github.com/trbarbour/cleap/actions/runs/50658972971) with the restores skipped: 705 built,
17.8 min. Audit, inventory, coverage, self-test and check lines identical; live sets identical (705 mappings,
1,829 artifacts). No difference, so the queue went on. The same-tree case is 263's landing run: 0 built, 7 min.

## 3. Findings

**F1. Main broke once, on a path the landing run could not exercise.** With the store on, every `lake exe` and
`lake env` prints a "Fetched" line on stderr per fetched module; `scripts/test-checks.sh` section 2 compares an
executable's stderr with an expected text. PR 258's landing run was cold, so nothing was fetched and the fault
was invisible until `main`'s first warm run. Fixed forward in 52 minutes (`lake -q`, PR 263). Lesson for any
change to the cache: the first warm run is a separate test, and the scratch test (`scripts/test-lake-store.sh`)
covered the build verdict, not the output of executables.

**F2. The store saves little on PRs that touch near-root modules, under any cache keyed this way.** Lake keys a
module on the `.olean` of every transitive import (Lean environments are transitive). On a scratch package,
Lake cut off a change that left the `.olean` byte-identical, but a change to an unused definition rebuilt every
transitive importer, whose `.olean` files came out byte-identical. The experimental module system did not avoid
this under Lake 4.25 (scratch only, unverified on the tree). *Corrected on 22 December (step I15): in a chain whose
files are all modules it does, on the same Lean 4.25.0. `python3 scripts/module_experiment.py` shows it: an edit of a
private helper, or of a hidden body, builds only the edited module again. It doesn't where a client is a legacy file,
which reads every private part, or where a proof beside the definition uses its equation lemmas (`simp [f]`), which
state the body in the public file; `doc/reports/REPORT-I15.md` section 2. This tree holds legacy files only, so for it
the finding stands.* The same fan-out appeared under the old cache. Most
PRs of the round touched near-root modules, so their landing runs built 350 to 400 of about 700 jobs.

**F3. Refreshing before `main`'s store is saved costs rebuilds.** 364 of 1,121 rebuilt modules in three landing
runs were not downstream of the PR's own change (A4's run: 346 of 375, two landings behind). From round 3 the
integrator starts the next refresh run only after `main`'s push run for the new base has finished (Fable's
ruling, recorded in the merge log, section 4).

**F4. I6.4: the refreshed comparison found no new disagreement.** PR 254 was refreshed twice locally, on
9854fac and then on 0d00090 (main after G8, E11, E12, P18, G9, A4, R4, M3 and the panic fix), and pushed once.
`Cleap.Bridge.V18Tests` imports `AuditAll`, so it reads every record of the audited tree: its six per-module
pins came out unchanged and `#record_parallel_rest` found no disagreement in any other module, so the pins
are the new baseline as they stand (C7). Whatever records G8 (open projection choices), E11 (the renamed addition, owner-generated
auxiliaries) and the later steps wrote are among those it checks. Counted once
(not pinned): 570 keyed bodies, 31 levels; the validator accepts 519, refuses 5, has no record for 46. All 46
are sites handed to a function value with no name (V16.3, step V19's subject), apart from validation failures.
The first comparison (REPORT-V18) counted 480 bodies, 429 accepted, 6 refused, 45 with no record. No
production verdict changed (acceptance 3): the production pins in every module and V18's pins built unchanged,
also with `LEAN_ABORT_ON_PANIC=1`.

## 4. C9

The table, the incident and the withdrawn PRs are in `doc/integration/merge-log.md` section 3.3; the reading is
in section 4. Nothing there is attributed to the serial rule or to the cache alone.

## 5. Decided after three rounds (Fable, 21 December)

The single-integrator rule stays, one PR at a time; the store stays; a refresh waits for `main`'s push run unless
the landed PR changed no Lean source or build file; a PR is approved only when every check on its head has
completed; the memo-equality job gates as CM1 says. Details: `doc/integration/merge-log.md` section 4.

## 6. Not decided here (for Tim)

Batching PRs in the queue (a card to Tim, open; nothing waits on it).

A notice, not a request (Fable): each landing compiles twice, once in the PR run and once in `main`'s push run,
because `main` cannot read a PR's cache scope. Only a shared remote store (a bucket and a secret) removes that.
It will be proposed in round 3 only if the cost is still material once refreshes wait for `main`'s store.
