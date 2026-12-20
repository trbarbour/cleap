# Merge log: does the single-integrator rule help?

Requirement (Tim, 20 December, 14:27 UTC): "We should find out whether the single-integrator rule is
helping or not, although that may take a few runs to get enough data." GitHub's merge queue needs an
Enterprise plan, so the queue is kept by hand (CLAUDE.md "Pull request integration", doc/TASK-I5.md).

This file is written only by the integrator thread ("Cut integration cost per PR"), one row per PR, appended
in merge order. All times are UTC and come from the GitHub API (check runs, Codex comments and reviews, merge
time). When enough rounds are logged, the integrator summarises here (section 4) and asks Fable to interpret
the data and to say whether the rule should change.

## 1. What is recorded

| Column | Meaning |
|---|---|
| opened | PR opened |
| green | first time the head had a successful `build` check and a clean Codex review |
| queued | when the integrator took the PR into the queue (= green unless noted) |
| refreshes | each merge of main into the PR before it landed: time, cause (which merge made it stale), conflict or clean |
| CI runs | `build` runs on the PR: count, and wall time of each refresh run |
| rebuilt | modules Lake built in a refresh run, out of all jobs, and which cache it restored |
| Codex | review rounds with findings (P1/P2), and when |
| merged | merge time; open-to-merge minutes |
| cache | the cache policy of the PR's CI runs: lean-action (to PR 258), base-keyed `.lake` (PR 258's first runs), store (CB1, after PR 258) |

## 2. Baseline: merge when green, each thread merges its own PR (18 to 20 December)

Measured by this thread before the rule (memory, doc/reports/REPORT-I5.md): 65 merges of main into
branches over 18 to 20 December; most conflicts in E4Boundary (32), doc/TRACE.md (31), AuditAll (26);
median open-to-merge rose from about 15 to about 55 minutes; U1 merged main five times (about 2.5 h).

Open-to-merge for PRs 196 to 240 (19 to 20 December, before I1 to I4 and before the single integrator),
code PRs only (docs-only design PRs, which merge on review alone, left out):

| PR | additions | files | open to merge (min) |
|---|---|---|---|
| 198 | 203 | 6 | 8 |
| 199 | 1037 | 8 | 6 |
| 200 | 1843 | 15 | 14 |
| 201 | 550 | 27 | 25 |
| 202 | 1446 | 29 | 48 |
| 205 | 371 | 15 | 11 |
| 206 | 848 | 25 | 98 |
| 207 | 1626 | 5 | 165 |
| 208 | 389 | 13 | 59 |
| 209 | 553 | 29 | 17 |
| 210 | 1519 | 13 | 11 |
| 211 | 1175 | 12 | 10 |
| 212 | 1103 | 18 | 9 |
| 215 | 895 | 11 | 11 |
| 216 | 1354 | 18 | 34 |
| 217 | 483 | 12 | 13 |
| 218 | 1462 | 4 | 28 |
| 219 | 2148 | 13 | 41 |
| 220 | 1784 | 47 | 47 |
| 221 | 1800 | 16 | 12 |
| 224 | 1505 | 13 | 11 |
| 225 | 1026 | 17 | 41 |
| 226 | 1127 | 11 | 25 |
| 227 | 1539 | 17 | 50 |
| 228 | 1406 | 15 | 118 |
| 229 | 963 | 23 | 48 |
| 230 | 1909 | 36 | 44 |
| 231 | 2748 | 152 | 21 |
| 234 | 199 | 22 | 21 |
| 236 | 23 | 3 | 13 |
| 237 | 1037 | 14 | 15 |
| 238 | 1368 | 9 | 15 |
| 239 | 2332 | 24 | 28 |
| 240 | 598 | 11 | 33 |
| 242 | 1946 | 22 | 22 |
| 243 | 610 | 159 | 57 |
| 244 | 679 | 13 | 35 |

Median 25 minutes; the baseline did not record refreshes, queue waits or rebuild counts per PR, so it compares
only on open-to-merge time and on main-merges per PR (from the 65-merge count).

## 3. Log under the single-integrator rule (from 20 December, PR 248)

PRs 241 and 245 were held by Tim from 09:05 to 09:42; their open-to-merge time includes the hold.

| PR | opened | green | refreshes (time: cause, kind) | CI runs (refresh run wall time) | Codex rounds with findings | merged | open to merge (min) |
|---|---|---|---|---|---|---|---|
| 241 E10 | 07:35 | 09:11 | 10:02: rename in M1Tests for consumers newer than its branch (rule 7), edit | 4 (8 min) | 0 after green | 10:11 | 156 |
| 250 A3 | 10:33 | 10:40 | none | 1 | 0 | 10:42 | 9 |
| 251 R3 | 10:36 | 10:54 | none (own push) | 2 | 0 | 10:59 | 23 |
| 245 I4a | 08:54 | 10:45 | 10:59: after 250, clean; 11:17: after 251, clean | 3 (8, 9 min) | 1 (08:55, before green) | 11:27 | 153 |
| 255 M2 | 11:35 | 11:49 | none | 1 | 0 | 11:51 | 15 |
| 249 U3 | 10:22 | 10:47 | 11:45: after 245, conflict (old-scheme AuditAll/Inventory); 12:08: after 255 landed during that run, clean union | 3 (15, 13 min; 59 of 682 rebuilt) | 0 | 12:23 | 121 |
| 257 pin fix | 12:37 | 12:46 | none | 1 | 0 | 12:51 | 15 |
| 252 P17 | 10:55 | 12:24 | 13:04: after 257, by its own thread | 5 (15 min) | 3 (10:57, 11:41, 11:50, before green) | 13:25 | 151 |
| 253 G8 | 11:03 | 13:12 (Codex clean only after refresh) | 13:00: after 257, by integrator; 13:37: after 252, by its own thread | 4 (12, 24, 26 min; 367 of 693 rebuilt) | 0 | 14:04 | 181 |
| 254 V18 | 11:11 | 12:15 | 13:25: after 257, clean; 13:51: after 252, conflict in P15Inventory | 6 (11, 23 min; 367 of 693 rebuilt) | 2 before green; 1 after the second refresh (13:55, P2 in its own code) | left queue 14:15 | - |
| 256 E11 | 11:48 | 12:04 | 14:29: after 253, conflict in Coverage.lean (took main's) | 2 (pending) | 0 (clean 14:31) | pending | - |

Note on PR 254: the Codex finding after the refresh was in V18's own code, not in the refresh; every round it
was asked, Codex found something new. It went back to its thread.

### 3.1 Why a refresh run of a green PR is long (Tim, 14:31)

From the `build` logs of four refresh runs (1eb384b, 6bc56c3, 2687035, e3f71ec):

- Cache chosen: each run restored the newest cache of its own PR (key suffix = the PR's previous test-merge
  commit, built on the old main), not main's cache for the new base. A PR run looks in its own scope first.
  It then rebuilds everything downstream of what main changed since that old base.
- Fan-out: after P17 (which changed the root modules `KicsLean.KeyShape` and `Cleap.Meta.Keys`) a refresh
  rebuilt 367 of 693 jobs, 2,740 s of compile on 2 vCPUs (26 min run). After merges that touched only leaf
  modules, a refresh rebuilt 59 of 679 to 682 jobs (9 to 13 min run).
- Fixed tail: `Cleap.Bridge.AuditAll` (100 to 180 s) and `Cleap.Bridge.AbsCases` (80 to 120 s) rebuild in
  nearly every run, since they import nearly every module; `E4Boundary` and `E5Registration` (30 to 45 s) too.

Fable's ruling (first commit of PR 258, label CB1 in the workflow at the time): restore main's cache for the
exact base first. Its first run restored main's `.lake` for 0086962 and rebuilt nothing (6 min job).
Fan-out work (root modules, the AuditAll tail) is deferred: revisit if the tail exceeds 8 minutes or 40% of
leaf-only refresh runs. Queue order: a PR that touches a root module lands last in a round, flagged here.

### 3.2 A per-item, content-addressed cache (Tim, 14:37)

Requirement (Tim): "a finer grained cache, keyed on a Nix-style hash of the item (so that an item with the
exact same dependencies is never rebuilt/retested, while it remains cached)". Fable's requirements: R1 the
unit is the item (module, object file, executable); R2 its key hashes all its transitive inputs; R3 a cached
item is never rebuilt or retested, whichever commit built it; R4 a hit is equivalent to a rebuild, verdict
included; R5 eviction costs only time; R6 only trusted writers.

Lake 4.25 already has this: `LAKE_ARTIFACT_CACHE` turns on a store of `outputs/<scope>/<inputHash>.json`
(input hash to output names) and `artifacts/<contentHash>.<ext>`. Measured locally: after building two
mains into one store, `rm -rf .lake` and a rebuild of either took 1 s and built nothing. Compile-time tests
(#guard) are part of a module's build, so a fetched module is not retested; the whole-tree checks (audit,
inventory, coverage, scripts; about 2.5 min) still run, since their input is the whole tree.

Adopted (CB1 in doc/CHECKS.md; options weighed: this, an S3/R2 remote store with `lake cache put/get`, Nix
with Cachix, or the base-keyed `.lake` cache alone): GitHub's cache holds the store. A run restores the PR's
own store and main's store for its exact base (else main's newest) into one directory, a union; builds with
`-o` to record its live set; and, only if every step passed, prunes the store to that live set
(`scripts/prune-lake-cache.py`) and saves it. Before any store exists, a `.lake` cache seeds it.

- R3 is met for main and the PR itself, not for sibling PRs (their caches are in scopes this PR cannot read);
  the S3/R2 remote store would meet it fully, at the cost of a bucket and a secret from Tim.
- R4 hazard, found by Fable in Lake's source and confirmed locally: a module fetched from the store replays
  no log, so a module that warned, stored by a failed `--wfail` build, passed silently on the next build.
  Hence save only on green. Consequence: warnings of a cached module are not shown again.
- The review in PR 259 (§6) held PR 258 for two pruner inconsistencies (a kept mapping naming a deleted
  artifact; `null` outputs emptying the store) and asked for a verdict-equivalence test. Repaired: the pruner
  plans before deleting, validates Lake's output format, checks each kept mapping against the live file, keeps
  one scope, refuses conflicting entries, and is idempotent; `scripts/test-lake-store.sh` compares fetched and
  cold verdicts on a scratch package (warning, failing `#guard`, changed import, removed module, merged
  stores). Store keys are versioned (`lakestore-v1`); the one-time seed takes only a `.lake` that lean-action
  saved after a green build (and Lake replays a `.lake` module's log, so a warning there would fail the run).
- Reuse is from the stores a run restores: main's and the PR's own. A live-set snapshot drops older mappings,
  and sibling PRs' stores are outside this guarantee.
- Lake's input hash is not cryptographic; acceptable here (private repository, no untrusted writer, the same
  hash Lake already uses to skip local rebuilds).

## 4. Summary

Not yet: one round of data. Early reading (to be tested on later rounds): under the rule, a PR that is ready
when the queue is empty lands in 9 to 23 minutes whatever its size; a PR that waits behind others is
refreshed one to three times and takes 120 to 180 minutes. Waiting and refreshing, not size, dominate.
