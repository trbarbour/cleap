# Report: step I6 (the two held pull requests: the build cache, then V18)

20 December 2026 · `doc/TASK-I6.md` · trace `doc/trace/I6.md` · measures `doc/integration/merge-log.md` sections 3.3, 3.4, 4

## 1. Merges

| Part | PR | Recorded `main` | Head | Landing run | Codex |
| --- | --- | --- | --- | --- | --- |
| I6.1 | 258 (CB1) | 1b2c55a | 02ee8d8 | [50649974078](https://github.com/trbarbour/cleap/actions/runs/50649974078), green, cold (no store to restore, no `.lake` from elsewhere: T2) | no finding on 02ee8d8 |
| fix forward | 263 | 15a29f6 | f06ebb8 | [50657246253](https://github.com/trbarbour/cleap/actions/runs/50657246253), green | no finding |
| I6.4 | 254 (V18) | PENDING | PENDING | PENDING | PENDING |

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
this under Lake 4.25 (scratch only, unverified on the tree). The same fan-out appeared under the old cache. Most
PRs of the round touched near-root modules, so their landing runs built 350 to 400 of about 700 jobs.

**F3. Refreshing before `main`'s store is saved costs rebuilds.** 364 of 1,121 rebuilt modules in three landing
runs were not downstream of the PR's own change (A4's run: 346 of 375, two landings behind). From round 3 the
integrator starts the next refresh run only after `main`'s push run for the new base has finished (Fable's
ruling, recorded in the merge log, section 4).

**F4. I6.4 (the refreshed corpus comparison).** PENDING.

## 4. C9

The table, the incident and the withdrawn PRs are in `doc/integration/merge-log.md` section 3.3; the reading is
in section 4. Nothing there is attributed to the serial rule or to the cache alone.

## 5. Not decided here (for Tim)

A notice, not a request (Fable): each landing compiles twice, once in the PR run and once in `main`'s push run,
because `main` cannot read a PR's cache scope. Only a shared remote store (a bucket and a secret) removes that.
It will be proposed in round 3 only if the cost is still material once refreshes wait for `main`'s store.
