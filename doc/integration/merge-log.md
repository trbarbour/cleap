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
| 256 E11 | 11:48 | 12:04 | 14:29: after 253, conflict in Coverage.lean (took main's) | 2 (27 min) | 0 (clean 14:31) | 15:01 | 193 |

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
(`scripts/prune-lake-cache.py`) and saves it. With no store to restore the build is cold.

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
  stores). Store keys are versioned. Step I6 (PR 260) removed the one-time seed from older `.lake` caches:
  `lakestore-v2` starts cold.
- Reuse is from the stores a run restores: main's and the PR's own. A live-set snapshot drops older mappings,
  and sibling PRs' stores are outside this guarantee.
- Lake's input hash is not cryptographic; acceptable here (the repository is public since this was written; a store is restored only from this
  repository's own runs, and step I7 adds that a fork's run is never a source; the same
  hash Lake already uses to skip local rebuilds).

### 3.3 Second round: the C9 measures (20 December, 16:23 to 19:32; step I6)

Measures asked for by `doc/TASK-I6.md` C9. Times UTC, from the GitHub API (PR, run and Codex timestamps).

- *approved*: the PR is green on CI and Codex has no unresolved finding on its head, so the integrator may take it.
- *front*: from the moment it became the next PR to land (the previous landing, or its approval if later) to its landing.
- *CI min, no merge*: wall minutes of the PR's `build` runs whose head did not land (failed runs, and green runs
  superseded by a fix or a refresh). Main's push runs are not counted.
- *cache*: what the landing run restored, and how many build jobs it ran (`Built` lines; fetched jobs are not counted).

| PR | opened | approved | landed | approval to landing | front | refreshes | CI min, no merge | landing run: cache, built, wall |
|---|---|---|---|---|---|---|---|---|
| 258 CB1 | 14:34 | 16:46 | 16:47 | 1 | 24 (from 16:23, Tim's PR 260) | 0 (one edit, I6.1) | 52 | store, cold (nothing to restore): 694 built, 22 min |
| 263 fix | 17:32 | 17:39 | 17:39 | 0 | 7 | 0 | 0 | store: main 15a29f6; 0 built, 7 min |
| 261 E12 | 17:08 | 17:26 | 17:48 | 22 | 9 | 1 (17:39, after 258 and 263, clean) | 18 | store: own + main 15a29f6; 0 built, 8 min |
| 265 audit memo | 17:37 | 18:25 | 18:26 | 0 | 38 | 1 (18:08, after 261, by its own thread) | 10 | store: main 1f824e8; 362 built, 16 min |
| 264 P18 | 17:37 | 18:20 | 18:42 | 22 | 16 | 1 (18:26, after 265, clean) | 37 | store: own + main 1f824e8; 363 built, 16 min |
| 262 G9 | 17:12 | 18:20 | 19:04 | 44 | 22 | 1 (18:43, after 264, clean) | 43 | store: own + main 67e72f1; 394 built, 21 min |
| 266 A4 | 17:42 | 19:02 | 19:32 | 30 | 28 | 1 (19:05, after 262, clean) | 21 | store: own + main 67e72f1; 380 built, 27 min |

Open to merge (min): 258 133, 263 7, 261 40, 265 48, 264 65, 262 112, 266 110. Approval to landing: median 22.
Five of the seven code PRs opened within 35 minutes (17:08 to 17:42). Opened to approved against approved to
landed (min): 261 18/22, 265 48/0, 264 43/22, 262 68/44, 266 80/30. Four of the five spent longer reaching
approval (their own CI and review) than in the queue.

Broken `main`: one incident. 15a29f6 (PR 258, 16:47) to c6c1234 (PR 263, 17:39), 52 minutes. Main's first
store-backed run failed `scripts/test-checks.sh` section 2: with the store on, `lake exe` prints a "Fetched" line
on stderr for each fetched module, and the self-test compares that stderr with an expected text. PR 258's own
landing run was cold (nothing fetched), so the path that failed could not run before the merge. The last
merger fixed forward (`lake -q`).

Withdrawn or held, listed apart:

| PR | state | why |
|---|---|---|
| 254 V18 | held 16:01 by Tim; out of the queue until step I6.3 is Codex-clean | Astra's review (PR 259, section 5): forwarding decided by head name |
| 267 R4 | CI green 19:10 on base 3530b47; conflicts with A4 (266) in five files | its own thread resolves the conflict (A4 renamed what R4 extends) |

Docs-only PRs 259 and 260 (review and design round) were merged by Tim and did not pass through the queue.

### 3.4 What the store saved in this round (C3 and the landing runs)

C3 (step I6.2), on `main` 1f824e8: from the store 395 built, 20.5 min; cold (manual run, restores skipped)
705 built, 17.8 min. The audit, inventory, coverage, self-test and check lines are identical, and so are the two
live sets. The store run restored c6c1234, the previous `main`, so 395 is a figure one landing behind; the
same-tree case is 263's landing run (main 15a29f6 restored, 0 built, 7 min). On this one pair the store run was
slower than the cold one, on different runners.

Serial compile time (sum of the `Built` durations) of the landing runs above: cold 2,077 to 2,477 s; from the
store, with 350 to 400 jobs built, 1,520 to 2,900 s. Halving the jobs did not halve the work: the jobs rebuilt are
the downstream half (the bridge tests, `AbsCases`, `AuditAll`, `Fairness`), and they are the expensive ones.
These runs differ in commit and runner, and differences of this size are within run-to-run spread: the data
shows no saving on these runs, not a loss. The store removed compilation only where what had changed since the
restored store was a script or a leaf (263: 0 built; 261's refresh: 0 built).

Why so many jobs rebuild: in Lean an importer's environment contains every transitive import, so Lake's key
for a module hashes the `.olean` of every module it transitively imports. Checked on a three-module scratch
package (A imported by B imported by C) on Lean 4.25.0:

- a change to A that leaves `A.olean` byte-identical (trailing blank lines): only A rebuilds, so Lake cuts off on
  output content;
- a change to an unused definition in A: A, B and C all rebuild, and B's and C's `.olean` files come out
  byte-identical, so the cut-off does not apply to transitive importers;
- the experimental module system (`module`, `public import`, option `experimental.module`): a change to a private
  definition or to a proof still rebuilt B and C under Lake 4.25. **Corrected on 22 December (step I15):** when A, B
  and C are all modules, only A is built again, on the same Lean 4.25.0 (`python3 scripts/module_experiment.py`). B and
  C follow if the public file of A changes: for an exposed body, and for a hidden one that a proof in A unfolds by
  its equation lemmas (`simp [f]`). A legacy C is always built again. The scratch project behind the first
  statement wasn't kept, so which of these it met isn't known (`doc/reports/REPORT-I15.md` section 2).

So among legacy files, which is all this tree has, a cache keyed on all transitive inputs (requirement R2 above)
rebuilds every module downstream of a changed module, by construction; what each PR touches decides the cost. The fan-out was the same under the old cache
(section 3.1: 367 of 693 jobs, 2,740 s): it belongs to the import graph and to what the PRs touch, not to CB1. The PRs of this round touched modules near
the root (`Cleap.Meta.Audit` in 265; `KicsLean.KeyShape`, `Cleap.Meta.Keys` in 264; `Cleap.Meta.Ext` in 261;
`Cleap.Bridge.PairEnvKit`, `GraphGen` in 262). The section 3.1 rule "a PR that touches a root module lands last"
decided nothing this round, since nearly every PR touched one.

A second cost: the integrator refreshed the next PR as soon as the previous one landed, before `main`'s push run
had saved the store for the new base (each push run takes 14 to 26 minutes). The refresh run then restored an
older `main` store and rebuilt what had landed since, as well as its own change. A sibling PR's store, which holds
exactly the tree that just landed, is outside this PR's cache scope. Measured on the landing runs (modules built
that are not downstream of the PR's own changed files, by the import graph of the landed tree):

| PR | restored `main` | landings behind | built modules | outside the PR's own downstream closure |
|---|---|---|---|---|
| 264 | 1f824e8 (67e72f1's run still going) | 1 | 360 | 2 |
| 262 | 67e72f1 (3530b47's run still going) | 1 | 386 | 16 |
| 266 | 67e72f1 (3530b47's and 2334014's runs still going) | 2 | 375 | 346 |

364 of 1,121 rebuilt modules (32 percent) were due to the stale base, almost all in one run: A4's (266) own change
reaches 29 modules, but it followed P18 and G9, which changed near-root modules.

### 3.5 Third round: refresh only after `main`'s run (20 to 21 December, 19:32 to 01:11)

From PR 268 on, the integrator started a refresh run only once `main`'s push run for the new base had
finished (section 4, Fable's ruling), so each landing run restored `main`'s store for its exact base. Measures as
in section 3.3. *Near-root edit*: the library or audit modules the PR edited (tests, scripts and docs left out).

| PR | opened | approved | landed | approval to landing | front | refreshes | CI min, no merge | near-root edit | landing run: cache, built, wall |
|---|---|---|---|---|---|---|---|---|---|
| 267 R4 | 18:49 | 20:07 | 20:08 | 1 | 1 | 1 (own thread, conflict with A4) | 21 | none (bridge generators) | own + main a8932d9; 77 built, 14 min |
| 268 audit memo | 19:36 | 19:59 | 20:44 | 45 | 36 | 1 (20:28, after 267, clean) | 15 | `Cleap.Meta.Audit` (check 1's memo) | own + main 141e1fc; 71 built, 12.5 min |
| 269 R4.5-6 | 20:08 | 20:38 | 21:17 | 39 | 33 | 1 (21:03, after 268, clean) | 37 | none (tests) | own + main 82b1500; 25 built, 9.5 min |
| 270 sampled check | 20:46 | 21:07 | 21:51 | 44 | 34 | 1 (21:30, after 269, clean) | 20 | `Cleap.Meta.Audit` (a sampled check) | own + main 1b84560; 26 built, 17 min |
| 272 M3 | 21:41 | 21:57 | 22:25 | 28 | 28 | 1 (22:09, after 270, clean union) | 14 | none (bridge) | own + main b3e4995; 19 built, 8 min |
| 271 CM1 | 21:02 | 21:47 | 23:24 | 97 | 59 | 1 (22:39, after 272, clean) | 7 | none (workflow, script) | main 9854fac; 0 built, 10 min (memo job 44 to 113 min) |
| 273 panic fix | 23:00 | 23:27 | 00:19 | 52 | 52 | 1 (own thread, conflict in CHECKS) | 22 | `Cleap.Bridge.GraphGen` (a nil check) | own (v3); 0 built, 8 min |
| 254 V18 | 11:11 | 22:09 (I6.3 Codex-clean) | 01:11 | 182 | 52 | 1 (00:54, after 273, clean) | 173 (ten runs over the step) | `Cleap.Meta.CaseTree`, `Lift`, `PairTarget` (lifter records) | main 0d00090 (own store was `lakestore-v2`); 372 built, 16 min |

272 landed before 271, though 271 was approved first: 271's refresh had not started, its check was advisory
work, and the M3 thread was waiting on 272. Withdrawn or held: none.

A landing run restores the PR's own store from its previous run, so its build count measures what changed
since that run (the PR's own change was built then), not the PR's change. Each refresh waited for `main`'s push
run (8 to 26 minutes). Seven of eight landing runs built 0 to 77 jobs; 254 built 372, because its own store was
in the retired `lakestore-v2` namespace and its change is in the lifter. Approval to landing: median 44.5
minutes (22 in round 2), since the wait for `main`'s run is now part of every landing.

No red `main` in this round. Green runs printed Lean panics from 19:04 (PR 262, round 2) to 00:19 (PR 273),
5 h 15 min; PR 273 made a panic abort the build (C2b) and moved the store to `lakestore-v3`. Procedure slips:
PR 271 was merged while its memo-equality check was still running (it passed later); PR 268 was merged before
its thread's last commit arrived (that commit became PR 270).

### 3.6 Round 3 again, from the API (step I7.1, test T1)

From step I7 the hand-kept tables stop. `scripts/merge-log.py` computes each landing's stages from GitHub's API
(`doc/TASK-I7.md` K1, K2) and its output is appended here per round. Run inside a clone, with the pull requests in
landing order: `scripts/merge-log.py 267 268 269 270 272 271 273 254`. Times UTC, stages in minutes; the
script truncates to the minute, so an approval at 19:58:48 shows as 19:58.

Definitions. *Frozen head*: the last commit that is not a merge of `main`. *Approved*: the latest of the frozen
head's push, every check on it complete and green, and a clean Codex receipt for it (or after it). *Selected*: the
later of approval and the previous landing. *Refresh*: the first merge of `main` pushed at or after selection,
classified with `git merge-tree` as clean (equal to git's own conflict-free merge), conflict, or edited (K11). The
wait from selection to a clean refresh is split into the part when a push run of `main` was going ("waiting for
main's run") and the rest ("idle before the refresh"); before a conflicted or edited one it is "conflict
resolution", a cause added to K1's list because no listed cause describes it. Checks that end after the landing
run, and a new Codex review after a conflicted refresh, are "a gate other than the build".

| PR | opened | approved | selected | refresh | landed | approval to landing | own CI and review | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 267 | 18:49 | 19:10 | 19:10 | 19:53 (conflict) | 20:08 | 57 | 21 | 0 | 0 | 0 | 43 | 0 | 14 | 0 | 1 | 0 | 35 | 50672272267 (14 min) |
| 268 | 19:36 | 19:58 | 20:08 | 20:28 (clean) | 20:44 | 46 | 22 | 9 | 18 | 2 | 0 | 0 | 12 | 0 | 4 | 0 | 27 | 50675925508 (12 min) |
| 269 | 20:08 | 20:38 | 20:44 | 21:03 (clean) | 21:17 | 39 | 30 | 7 | 15 | 3 | 0 | 0 | 10 | 0 | 5 | 0 | 46 | 50679570241 (10 min) |
| 270 | 20:46 | 21:06 | 21:17 | 21:30 (clean) | 21:51 | 45 | 20 | 11 | 10 | 3 | 0 | 0 | 17 | 0 | 4 | 0 | 37 | 50682567580 (17 min) |
| 272 | 21:41 | 21:56 | 21:56 | 22:09 (clean) | 22:25 | 29 | 15 | 0 | 11 | 2 | 0 | 0 | 8 | 0 | 8 | 0 | 21 | 50686625253 (8 min) |
| 271 | 21:02 | 23:24 | 23:24 | 22:39 (clean) | 23:24 | 0 | 142 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 17 | 50689746582 (10 min) |
| 273 | 23:00 | 23:27 | 23:27 | 23:25 (conflict) | 00:19 | 53 | 26 | 0 | 0 | 0 | 0 | 0 | 6 | 46 | 1 | 0 | 29 | 50694506793 (8 min) |
| 254 | 11:11 | 22:22 | 00:19 | 00:54 (clean) | 01:10 | 168 | 671 | 117 | 26 | 9 | 0 | 0 | 16 | 0 | 1 | 0 | 187 | 50703890917 (16 min) |

Landings: 8. Approval to landing: median 45.4 min, slowest 168; within 45 minutes: 4 of 8 (targets N3: median 15, nine in ten within 45).
- own CI and review: median 24.2 min, slowest 671
- waiting for the front: median 3.3 min, slowest 117
- waiting for main's run: median 10.5 min, slowest 26
- idle before the refresh: median 1.7 min, slowest 9
- conflict resolution: median 0.0 min, slowest 43
- refresh run: median 11.0 min, slowest 17
- a gate other than the build: median 0.0 min, slowest 46
- idle after the last gate: median 2.6 min, slowest 8
- ready queue: at most 2; busy 5.9 h; landings per busy hour 1.35
- runner minutes per landing (the jobs' durations, every CI run on the PR's commits): median 32
- PR 271: the frozen head's checks did not all complete green; approval taken at the landing head
- PR 271: no clean Codex review state found; approval from checks alone
- PR 271: approval computed after the merge (merged before every check completed); capped
- PR 271: refreshed (clean) at 22:39, before its selection at 23:24
- PR 273: refreshed (conflict) at 23:25, before its selection at 23:27

Differences from the hand table of section 3.5, each explained:

1. **267, approval 19:10 against 20:07 (approval to landing 57 against 1).** The hand table took approval on the
   head the R4 thread made when it resolved the conflict with A4. That head is a refresh, not the frozen head; the
   review's correction (K2: approval counts only on a frozen head) moves approval to 19:10, and the 43 minutes
   after it are the thread's conflict resolution, which the hand table hid.
2. **271, approval 21:47 against "capped at the landing" (97 against 0).** The frozen head (68b0a41, a docs commit
   pushed with a merge) had no run of its own, and on the landing head the memo-equality check ended at 00:32,
   after the merge at 23:24. Under K1 the change was never approved before it landed: this is the procedure slip of
   section 3.5, which the hand table counted as a normal 97-minute wait. Its time at the front is 0 in the script
   (59 in the hand table), so the review's other correction (a time at the front can't exceed approval to
   landing) holds by construction.
3. **254, approval 22:09 against 22:22.** The hand table took the I6.3 Codex receipt; the last check on that head
   ended at 22:22, and K1 requires both.
4. **"front" against "waiting for the front".** The hand table's *front* is selection to landing; the script's
   *waiting for the front* is approval to selection. Selection to landing in the script (landed minus selected)
   matches the hand column within a minute for 268, 269, 270, 272, 273 and 254; it differs only where approval
   moved (267, 271).
5. **One-minute differences (268, 270, 272) and the median (45.4 against 44.5).** Truncation of seconds against
   the hand table's rounding, plus items 1 to 3.

By the script, the five clean refreshes made after selection waited 10 to 26 minutes for `main`'s run (8 to 26 by
hand, which counted from the previous landing rather than from selection).

### 3.7 The first round under step I7 (21 December), from the API

`scripts/merge-log.py 279 282 281 283 285 284 286 280 287 288 291 289`, run at `2be31e9`; definitions as in section 3.6. The review's table of the same landings (`doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md`, section 6) measures the final run only; its eleven intervals were recomputed from the API and agree within 0.1 minute.

| PR | opened | approved | selected | refresh | landed | approval to landing | own CI and review | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 279 | 07:42 | 08:36 | 08:36 | - (none) | 08:37 | 1 | 54 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 139 | 50760847868 (5 min) |
| 282 | 08:33 | 08:44 | 08:44 | 08:45 (clean) | 08:52 | 8 | 11 | 0 | 0 | 1 | 0 | 0 | 6 | 0 | 1 | 0 | 22 | 50763008592 (6 min) |
| 281 | 08:21 | 08:51 | 08:52 | 08:53 (clean) | 09:02 | 11 | 30 | 1 | 1 | 0 | 0 | 0 | 8 | 0 | 1 | 0 | 40 | 50764226912 (8 min) |
| 283 | 08:36 | 09:08 | 09:08 | 09:22 (clean) | 09:38 | 31 | 32 | 0 | 0 | 14 | 0 | 0 | 16 | 0 | 1 | 0 | 92 | 50769039939 (16 min) |
| 285 | 08:55 | 09:27 | 09:38 | 09:41 (clean) | 09:48 | 21 | 32 | 12 | 3 | 0 | 0 | 0 | 7 | 0 | 1 | 0 | 50 | 50772395035 (7 min) |
| 284 | 08:36 | 09:34 | 09:48 | 09:50 (conflict) | 10:45 | 71 | 58 | 14 | 0 | 0 | 2 | 0 | 13 | 41 | 1 | 0 | 76 | 50774068890 (13 min) |
| 286 | 08:56 | 10:17 | 10:45 | 11:00 (conflict) | 11:16 | 59 | 81 | 28 | 0 | 0 | 16 | 0 | 15 | 0 | 1 | 0 | 80 | 50785882331 (15 min) |
| 280 | 08:07 | 11:23 | 11:23 | 11:17 (conflict) | 11:35 | 12 | 196 | 0 | 0 | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 143 | 50788777050 (17 min) |
| 287 | 11:36 | 11:44 | 11:44 | - (none) | 11:44 | 0 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 50792024362 (7 min) |
| 288 | 13:26 | 14:09 | 14:09 | 13:17 (conflict) | 14:10 | 1 | 43 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 74 | 50815272053 (18 min) |
| 291 | 15:16 | 15:23 | 15:23 | - (none) | 15:23 | 1 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 14 | 50831827027 (7 min) |
| 289 | 15:13 | 15:32 | 15:32 | 15:25 (clean) | 15:33 | 1 | 19 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 41 | 50833815166 (6 min) |

Landings: 12. Approval to landing: median 9.5 min, slowest 71; within 45 minutes: 10 of 12 (targets N3: median 15, nine in ten within 45).
- own CI and review: median 32.1 min, slowest 196
- waiting for the front: median 0.0 min, slowest 28
- waiting for main's run: median 0.0 min, slowest 3
- idle before the refresh: median 0.0 min, slowest 14
- conflict resolution: median 0.0 min, slowest 16
- refresh run: median 6.2 min, slowest 16
- a gate other than the build: median 0.0 min, slowest 41
- idle after the last gate: median 0.7 min, slowest 1
- ready queue: at most 3; busy 2.7 h; landings per busy hour 4.47
- runner minutes per landing (the jobs' durations, every CI run on the PR's commits): median 62
- PR 284: 2 refreshes after selection (main moved during integration)
- PR 280: refreshed (conflict) at 11:17, before its selection at 11:23
- PR 288: refreshed (conflict) at 13:17, before its selection at 14:09
- PR 289: refreshed (clean) at 15:25, before its selection at 15:32

Reading it:

- Against round 3 (section 3.6: median 45.4, 4 of 8 within 45 minutes): the median target of N3 is met, the other (nine in ten within 45) is missed by two landings. The mix of changes differs between the rounds, so the whole difference isn't credited to I7. What is direct: waiting for `main`'s run fell from a median of 10.5 minutes to 0 (3 at most).
- 284 took 71 minutes: 41 of them waiting for the memo comparison (CM1) after `all green`. 286 took 59: 28 behind 284, and 16 on a conflict.
- Four landings had a refresh with a conflict (284, 286, 280, 288).
- Before approval, "own CI and review" has a median of 32 minutes and is now the longest stage.

### 3.8 The round of step I10 (22 December), from the API

`scripts/merge-log.py 295 301 297 296 298 300 304 299 302 303`, run at `8066854`; the gates and the runner minutes are counted as step I10.2 defines them. 295 is step I10 itself, which landed alone; 301 is its report.

| PR | opened | approved | selected | refresh | landed | approval to landing | last gate | last gate to landing | own CI and review | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 295 | 03:38 | 04:29 | 04:29 | - (none) | 04:30 | 1 | memo comparison | 0.7 | 52 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 14 | 42 | 50970544515 (7 min) |
| 301 | 04:31 | 04:32 | 04:32 | - (none) | 04:33 | 1 | review | 1.0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 50972764204 (1 min) |
| 297 | 03:50 | 04:43 | 04:43 | 04:46 (clean) | 04:54 | 10 | all green | 0.7 | 54 | 0 | 0 | 3 | 0 | 0 | 7 | 0 | 1 | 0 | 14 | 36 | 50974972006 (7 min) |
| 296 | 03:43 | 04:05 | 04:54 | 04:56 (clean) | 05:10 | 65 | all green | 0.5 | 22 | 48 | 2 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 19 | 48 | 50976367756 (14 min) |
| 298 | 03:51 | 04:44 | 05:10 | 05:12 (clean) | 05:33 | 49 | all green | 0.8 | 53 | 26 | 2 | 0 | 0 | 0 | 20 | 0 | 1 | 0 | 28 | 38 | 50978797816 (20 min) |
| 300 | 04:12 | 05:54 | 05:54 | 05:34 (clean) | 05:55 | 1 | all green | 0.7 | 102 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 27 | 56 | 50982216293 (20 min) |
| 304 | 05:23 | 05:44 | 05:55 | 05:55 (clean) | 06:10 | 26 | all green | 0.5 | 22 | 10 | 1 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 20 | 48 | 50985421177 (14 min) |
| 299 | 03:56 | 04:28 | 06:10 | 06:11 (clean) | 06:30 | 122 | all green | 0.4 | 32 | 102 | 1 | 0 | 0 | 0 | 19 | 0 | 0 | 0 | 25 | 68 | 50987839342 (19 min) |
| 302 | 04:49 | 05:44 | 06:30 | 06:31 (clean) | 06:39 | 55 | all green | 0.6 | 56 | 46 | 1 | 0 | 0 | 0 | 8 | 0 | 1 | 0 | 14 | 53 | 50991024600 (8 min) |
| 303 | 05:05 | 07:07 | 07:07 | 07:08 (clean) | 07:17 | 10 | all green | 0.7 | 121 | 0 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 17 | 23 | 50997038140 (8 min) |

Landings: 10. Approval to landing: median 18.0 min, slowest 122; within 45 minutes: 6 of 10 (targets N3: median 15, nine in ten within 45).
- last gate to landing: median 0.7 min, slowest 1.0; the last gate was all green 8 times, memo comparison 1 times, review 1 times
- own CI and review: median 52.4 min, slowest 121
- waiting for the front: median 5.1 min, slowest 102
- waiting for main's run: median 0.3 min, slowest 2
- idle before the refresh: median 0.0 min, slowest 3
- refresh run: median 8.1 min, slowest 20
- idle after the last gate: median 0.7 min, slowest 1
- ready queue: at most 4; busy 2.7 h; landings per busy hour 3.66
- runner minutes per landing (the jobs' durations): on the landing head, median 18; on superseded heads, median 45, slowest 68
- PR 300: the frozen head's checks did not all complete green; approval taken at the landing head
- PR 300: refreshed (clean) at 05:34, before its selection at 05:54

**The table overstates the wait of 296, 298 and 299.** I10 split two files that they had edited, so each thread merged `main` once, by hand, and was reviewed again. The script takes a merge of `main` for a refresh, and so counts from the approval before it. From the moment the converted head was green and clean, the times are:

| PR | ready | landed | minutes | why |
|---|---|---|---|---|
| 297 | 04:43 | 04:54 | 11 | |
| 296 | 04:50 | 05:10 | 20 | behind 297 |
| 298 | 04:53 | 05:33 | 40 | behind 296; its own run took 20 minutes |
| 299 | 04:45 | 06:30 | 105 | 296 (which others waited for), 298, 300 and 304 went before it |
| 300 | 05:18 | 05:55 | 37 | behind 298; its own run took 20 minutes |
| 304 | 05:44 | 06:10 | 26 | behind 300 |
| 302 | 05:44 | 06:39 | 55 | behind 300, 304 and 299 |
| 303 | 07:07 | 07:17 | 10 | |

With 295 and 301 (1 minute each), the median is 23 minutes and eight of ten are within 45. Neither target of N3 is met.

Reading it:

- **The wait is now the queue itself.** Five changes became ready between 04:43 and 05:18, and each occupies the front for 9 to 22 minutes. The last of a group of five then waits for the four before it, however short each step between them is. Those steps are short: one to two minutes from a landing to the next refresh (half a minute once the pair log had moved, PR 302), and 0.7 from the last gate to the merge.
- **What the front costs is the build.** The refresh runs took 7 to 20 minutes, of which the self-tests took four to eight. The two of 20 minutes are changes near the root (298, 300).
- **No refresh had a conflict,** against four of twelve in the round before. Six of the eight added examples. The generated-file refresh of I10.3 was not needed: the generated lists merged as text each time. It has run only in the test of the step's report.
- **Possible pairs (I10.6): none of 32 admitted.** In 28 a change touches the audit's code. Two pairs, 296 with 299 and 304 with 299, were refused only because both edit the generated lists, which import every module, so that each change also "depends" on the other. If the trial is reopened, that is the rule to look at first; each would have saved 15 to 20 minutes.
- 300 counts as approved at its landing, because its last commit that isn't a merge was red and a merge fixed it.

### 3.9 The round of step I11 (22 December), from the API

`scripts/merge-log.py 308 310 309 311 312 313`; readiness is the event of step I11.1, written by the script. 308 is step I11 itself, which landed alone; 310 is P21, the change near the root, put before the others by the plan.

| PR | opened | ready | selected | refresh | landed | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 308 | 09:14 | 10:08 | 10:08 | - (none) | 10:09 | 1 | - | all green | 1.0 | 55 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 18 | 168 | 89 | 51029105088 (6 min) |
| 310 | 10:01 | 10:22 | 10:22 | 10:11 (clean) | 10:29 | 8 | - | all green | 0.5 | 20 | 0 | 0 | 0 | 0 | 0 | 7 | 0 | 0 | 0 | 27 | 28 | 0 | 51030784171 (18 min) |
| 309 | 09:45 | 09:55 | 10:29 | 10:30 (clean) | 10:41 | 47 | 308 | all green | 0.8 | 9 | 34 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 22 | 17 | 0 | 51034605364 (10 min) |
| 311 | 10:08 | 10:37 | 10:41 | 10:42 (clean) | 10:57 | 20 | - | all green | 0.5 | 29 | 5 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 24 | 36 | 0 | 51036964997 (14 min) |
| 312 | 10:11 | 10:52 | 10:57 | 10:57 (clean) | 11:09 | 17 | - | all green | 0.7 | 41 | 5 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 24 | 67 | 0 | 51039899755 (11 min) |
| 313 | 10:51 | 11:50 | 11:50 | 11:09 (clean) | 11:52 | 1 | - | all green | 1.2 | 59 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 29 | 36 | 7 | 51046694115 (18 min) |

Landings: 6. Ready to landing: median 12.4 min, slowest 47; within 45 minutes: 5 of 6 (targets N3: median 15, nine in ten within 45). Overtakes: 1, most of one change 1.
- PR 309: overtaken by 308: no reason given
- PR 309: blocked 10:10 by PR 310
- PR 309: unblocked 10:29
- last gate to landing: median 0.8 min, slowest 1.2; the last gate was all green 6 times
- before readiness: median 34.7 min, slowest 59
- waiting for the front: median 2.4 min, slowest 34
- idle before the refresh: median 0.3 min, slowest 1
- refresh run: median 8.8 min, slowest 14
- idle after the last gate: median 0.8 min, slowest 1
- ready queue: at most 2; busy 1.3 h; landings per busy hour 4.78
- runner minutes per landing (the jobs' durations): on the landing head, median 24; on superseded heads, median 36, slowest 168; of these on heads that no review and no check refers to, 96 in all
- PR 310: refreshed (clean) at 10:11, before its selection at 10:22
- PR 313: refreshed (clean) at 11:09, before its selection at 11:50

| change | front | tree as predicted | shadow ended | refresh | jobs the refresh built | its build, min | shadow runner min | would have saved, min |
|---|---|---|---|---|---|---|---|---|
| 309 | 310 | yes | 10:31 | 10:30 | 32 | 4.8 | 5 | 3.6 |
| 311 | 309 | yes | 10:45 | 10:42 | 58 | 9.0 | 8 | 5.6 |
| 312 | 311 | yes | 10:58 | 10:57 | 51 | 5.5 | 5 | 4.1 |
| 313 | 312 | yes | - | 11:10 | 125 | 6.8 | 9 | 0.0 |

Shadow runs: 4; the tree was as predicted 4 times; 13.3 minutes in all would have been saved.

Reading it:

- **The longest wait, 47 minutes, is the plan's doing.** V22 (309) was ready at 09:55, before I11 and P21, which the brief put first. From the moment nothing was set before it, it took 12 minutes.
- **The others waited 1 to 20 minutes** from readiness to landing, so by the rule the median, 12, is within N3, and five of six are within 45. The next point qualifies this. The queue was never longer than two, so this round doesn't test a burst of seven as the last one was.
- **Two were ready twice.** Readiness starts again when a change is edited. G12 (312) was first ready at 10:37, and moved five lines at the integrator's request. A7 (313) was first ready at 11:07; its refresh at 11:09 merged as text and failed in the build, because a test of G12 pinned a refusal that A7 removes. From the first readiness they took 32 and 44 minutes, and the round's median would be 26.
- **What remains is the refresh run,** 10 to 18 minutes from its start, of which 5 to 13 are the build. For 309, 311 and 312, 10 to 14 and 5 to 9; the shadow would have taken away 4 to 6 of those minutes.
- **One slow job, not the queue:** a self-test job of 311 took 15 minutes to download the build's store, against a median of 34 seconds for that step over the last 500 jobs, where the next longest took 114. Nothing is changed for one case.
- **One append point was left:** M6 and G12 both added to the end of the list in `scripts/check-classical.sh`. G12 moved its lines before its turn came, so no refresh conflicted. A step now adds a file of its own, `scripts/classical-free/<step>.txt`.

### 3.10 The round of step I12 (22 December), from the API

`scripts/merge-log.py 318 320 321 324 323 322 326 327`, with the two early builds made by hand (`--pair`). 318 is step I12 itself, which landed alone. 325 (A8) is not here: it waited for its conflict with 323 to be resolved.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 318 | 14:41 | 15:10 | 15:10 | - (none) | 15:11 | 1 | 1 | - | all green | 1.1 | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 17 | 36 | 19 | 51090352876 (6 min) |
| 320 | 14:54 | 15:14 | 15:14 | 15:26 (clean) | 15:34 | 20 | 20 | - | all green | 0.5 | 20 | 0 | 0 | 0 | 12 | 0 | 0 | 8 | 0 | 0 | 0 | 22 | 37 | 17 | 51095513382 (8 min) |
| 321 | 15:01 | 15:35 | 15:35 | 15:36 (clean) | 15:46 | 11 | 11 | - | all green | 0.5 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 23 | 88 | 35 | 51097766545 (10 min) |
| 324 | 15:29 | 15:57 | 15:57 | 15:47 (clean) | 16:11 | 15 | 15 | - | all green | 0.7 | 27 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 0 | 1 | 0 | 34 | 41 | 0 | 51100385924 (24 min) |
| 323 | 15:25 | 15:39 | 16:11 | 16:12 (clean) | 16:29 | 49 | 49 | 324 | all green | 0.4 | 14 | 0 | 32 | 0 | 1 | 0 | 0 | 16 | 0 | 0 | 0 | 28 | 28 | 0 | 51106149530 (16 min) |
| 322 | 15:25 | 15:57 | 16:29 | 16:30 (clean) | 16:42 | 45 | 45 | - | all green | 2.4 | 33 | 0 | 32 | 0 | 1 | 0 | 0 | 10 | 0 | 2 | 0 | 23 | 52 | 0 | 51110112700 (10 min) |
| 326 | 16:31 | 16:41 | 16:42 | 16:43 (clean) | 16:55 | 14 | 14 | - | all green | 0.4 | 10 | 0 | 1 | 0 | 1 | 0 | 0 | 12 | 0 | 0 | 0 | 23 | 42 | 22 | 51113123286 (12 min) |
| 327 | 16:52 | 17:07 | 17:07 | 17:08 (clean) | 17:20 | 14 | 14 | - | all green | 1.1 | 14 | 0 | 0 | 0 | 2 | 0 | 0 | 11 | 0 | 1 | 0 | 23 | 27 | 0 | 51118837487 (11 min) |

Landings: 8 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 14.2 min, longest 49, within 45 minutes 7 of 8
- from the latest readiness to landing: median 14.2 min, longest 49, within 45 minutes 7 of 8
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 14.2 min, longest 49, within 45 minutes 7 of 8
- overtakes: 1, most of one change 1
- PR 324: registered 15:30 to land after 321
- PR 324: 321 was closed 15:46
- PR 323: overtaken by 324: the change near the root, so the others are rebuilt once
- last gate to landing: median 0.6 min, slowest 2.4; the last gate was all green 8 times
- before readiness: median 23.7 min, slowest 34
- waiting for the front: median 0.0 min, slowest 32
- idle before the refresh: median 0.9 min, slowest 12
- refresh run: median 10.6 min, slowest 16
- idle after the last gate: median 0.6 min, slowest 2
- ready queue: at most 3; busy 1.9 h; landings per busy hour 4.17
- runner minutes per landing (the jobs' durations): on the landing head, median 23; on superseded heads, median 39, slowest 88; of these on heads that no review and no check refers to, 92 in all
- PR 324: refreshed (clean) at 15:47, before its selection at 15:57

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | saved, min |
|---|---|---|---|---|---|---|---|---|---|---|
| 323 | 324 | yes | used | 3 / 529 / 19 / 12 | 199 / 187 / 0 | 9.9 | 16 | 14 | verified, 31 | +0.5 |
| 322 | 323 | yes | used | 3 / 192 / 10 / 15 | 105 / 55 / 0 | 4.2 | 10 | 10 | verified, 30 | +2.8 |
| 318, its own tree (by hand) | 318 | yes | used | 3 / - / 5 / 14 | 0 / 0 / 0 | 1.1 | 8 | 1 | -, 0 | +0.3 |
| 319, disposable (by hand) | 318 | yes | used | 2 / 548 / 14 / 4 | 142 / 141 / 0 | 10.0 | 14 | 10 | -, 0 | +0.0 |

Early builds: 4 with a run to serve, 0 without one. Predicted exactly: 4 of 4. There when wanted: 4 of 4. Used: 4 of 4.
Saved, signed: +3.7 min in all, for 35 runner minutes of early builds, 0 of them for no run.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 4 so far, no red and no late and no unused one; replays aren't counted.

Reading it:

- **The median, 14 minutes, is within N3; the longest, 49, isn't.** 323 was ready at 15:39 and gave way to 324, the change near the root, so that the others were rebuilt once. 322 was behind both and took 45.
- **320 lost twelve minutes to GitHub.** An outage of about a minute stopped the queue's script, and it was started again by hand. A read now goes on trying for about five minutes while GitHub says that it is down; a write is still made once.
- **Both early builds that the queue made were used, and saved 3.3 minutes** (323: 0.5, 322: 2.8) for 24 runner minutes. The first came when the ordinary build had compiled 187 of 199 modules, the second when it had compiled 55 of 105.
- **What bounds the saving.** An early build starts from the store of the change in front, so it can't begin before that change's build has ended; the next change begins when the front has landed. The head start is therefore the front's remaining checks (4 to 5 minutes here) and the time to land it and refresh the next (about 2), and no saving can be larger.
- **The first reckoning flattered 323** with 4.2 minutes, because its early build ran on a slower machine than the ordinary one. The ordinary build's own pace now stands for it where that gives less.
- **No early build came for 326 or 327:** each was the only change in the queue when its turn came.

### 3.11 Every landing of that round, and the overtake replayed (step I13)

`scripts/merge-log.py 318 320 321 324 323 322 326 327 328`, last table. Section 3.10 left out 325, whose conflict with 323 its thread resolved by hand.

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 318 | 14:41 | 15:11 | 30 | 1 | alone |
| 320 | 14:54 | 15:34 | 40 | 20 | alone |
| 321 | 15:01 | 15:46 | 45 | 11 | - |
| 324 | 15:29 | 16:11 | 42 | 15 | - |
| 323 | 15:25 | 16:29 | 63 | 49 | - |
| 322 | 15:25 | 16:42 | 77 | 45 | - |
| 326 | 16:31 | 16:55 | 24 | 14 | - |
| 327 | 16:52 | 17:20 | 28 | 14 | alone |
| 325 | 15:38 | 17:42 | 124 | 81 | conflict, not in the series |
| 328 | 17:26 | 17:50 | 24 | 15 | - |

- Every landing (10), from opening to landing: median 41.2 min, longest 124
- Every landing (10), from the first readiness to landing: median 15.1 min, longest 81, within 45 minutes 8 of 10
- The series (9), from opening to landing: median 40.5 min, longest 77
- The series (9), from the first readiness to landing: median 14.7 min, longest 49, within 45 minutes 8 of 9

With 325, the round's median is still 15 minutes, but eight of ten were within 45, not seven of eight, and the longest took 81. From opening, half took more than 41.

**What if 324 hadn't gone before 323?** (I13 Q7.) 324 (P22) was put first "so the others are rebuilt once". Replayed from 15:47, when 321 had landed on `main` (`8e5db7d496`), with the heads of that time and `next_step` of `scripts/integrate.py`. **All of it is an estimate,** the order that was taken too: the modules come from the import graph, the minutes from a line through fifteen landings (9 minutes and 0.0205 for each module, 1.5 between two; the residual's deviation is 3 minutes).

| Order | Modules rebuilt | 323 lands | 322 lands | 324 lands |
| --- | --- | --- | --- | --- |
| 324, 323, 322 (taken) | 445 + 196 + 101 = 742 | 16:21 | 16:34 | 16:07 |
| 323, 322, 324 | 191 + 100 + 459 = 750 | 16:01 | 16:14 | 16:34 |
| 323, 324, 322 | 191 + 453 + 101 = 745 | 16:01 | 16:34 | 16:21 |

What happened: 324 at 16:11, 323 at 16:29, 322 at 16:42, so the estimate is four to eight minutes short.

- **The reason that was given isn't borne out.** The three orders rebuild the same number of modules, within one percent: each change's own modules are rebuilt after its refresh in any order.
- **The oldest first would have been better for 323,** by about twenty minutes, and every change would still have landed within 45 minutes of its readiness, by the estimate: 323 in 22, 322 in 17, 324 in 37.
- It doesn't show that a change near the root should never go first: where the others need what it brings, that is a prerequisite, and is registered as one.

### 3.12 The round of step I13 (22 December, evening), from the API

`scripts/merge-log.py 332 334 333 335 336 337 338 339 341 342 343 348 340 349`. 332 is step I13 itself; 348 is docs only.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 332 | 20:30 | 20:49 | 20:49 | - (none) | 20:50 | 1 | 1 | - | all green | 1.1 | 19 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 20 | 38 | 0 | 51164911807 (7 min) |
| 334 | 20:48 | 21:09 | 21:09 | 21:10 (clean) | 21:18 | 10 | 10 | - | all green | 1.1 | 20 | 0 | 0 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 31 | 0 | 51170831969 (7 min) |
| 333 | 20:44 | 21:18 | 21:18 | 21:19 (clean) | 21:34 | 16 | 16 | - | all green | 0.8 | 34 | 0 | 1 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 28 | 29 | 5 | 51172683978 (14 min) |
| 335 | 21:05 | 21:21 | 21:34 | 21:34 (clean) | 21:44 | 23 | 23 | - | all green | 0.7 | 16 | 0 | 13 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 23 | 30 | 0 | 51175813950 (9 min) |
| 336 | 21:15 | 21:37 | 21:44 | 21:45 (clean) | 21:59 | 22 | 22 | - | all green | 0.7 | 22 | 0 | 7 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 26 | 33 | 0 | 51177936663 (14 min) |
| 337 | 21:25 | 21:39 | 21:59 | 22:00 (clean) | 22:07 | 28 | 28 | - | all green | 0.5 | 14 | 0 | 20 | 0 | 1 | 0 | 0 | 6 | 0 | 0 | 0 | 18 | 26 | 0 | 51180935444 (6 min) |
| 338 | 21:26 | 21:40 | 22:07 | 22:08 (clean) | 22:18 | 38 | 38 | - | all green | 0.8 | 14 | 0 | 27 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 27 | 0 | 51182531850 (9 min) |
| 339 | 21:46 | 22:04 | 22:18 | 22:19 (clean) | 22:30 | 26 | 26 | - | all green | 0.6 | 18 | 0 | 14 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 24 | 32 | 0 | 51184758541 (11 min) |
| 341 | 21:59 | 22:16 | 22:30 | 22:31 (clean) | 22:41 | 26 | 26 | - | all green | 0.5 | 16 | 0 | 14 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 24 | 28 | 0 | 51187098686 (10 min) |
| 342 | 22:09 | 22:24 | 22:41 | 22:42 (clean) | 22:50 | 26 | 26 | - | all green | 1.0 | 15 | 0 | 17 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 18 | 27 | 0 | 51189289403 (7 min) |
| 343 | 22:37 | 23:10 | 23:10 | 22:51 (conflict) | 23:11 | 1 | 1 | - | all green | 1.0 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 32 | 36 | 36 | 51191061958 (19 min) |
| 348 | 23:33 | 23:34 | 23:34 | - (none) | 23:35 | 1 | 1 | - | review | 1.3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 51198785889 (1 min) |
| 340 | 21:51 | 00:28 | 00:28 | 00:02 (clean) | 00:29 | 1 | 1 | - | all green | 0.9 | 157 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 37 | 70 | 0 | 51203922755 (26 min) |
| 349 | 00:27 | 01:01 | 01:01 | 00:39 (clean) | 01:05 | 4 | 4 | - | all green | 1.3 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 1 | 0 | 39 | 47 | 0 | 51210411623 (25 min) |

Landings: 14 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 18.8 min, longest 38, within 45 minutes 14 of 14
- from the latest readiness to landing: median 18.8 min, longest 38, within 45 minutes 14 of 14
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 18.8 min, longest 38, within 45 minutes 14 of 14
- overtakes: 0, most of one change 0
- PR 336: registered 21:17 to land after 334
- PR 336: 334 was closed 21:18
- PR 339: registered 21:51 to land after 336
- PR 339: 336 was closed 21:59
- PR 349: registered 00:27 to land after 340
- PR 349: 340 was closed 00:29
- last gate to landing: median 0.8 min, slowest 1.3; the last gate was all green 13 times, review 1 times
- before readiness: median 18.6 min, slowest 157
- waiting for the front: median 3.6 min, slowest 27
- idle before the refresh: median 0.8 min, slowest 2
- refresh run: median 7.1 min, slowest 14
- idle after the last gate: median 0.8 min, slowest 1
- ready queue: at most 4; busy 1.8 h; landings per busy hour 7.61
- runner minutes per landing (the jobs' durations): on the landing head, median 23; on superseded heads, median 31, slowest 70; of these on heads that no review and no check refers to, 40 in all
- PR 343: refreshed (conflict) at 22:51, before its selection at 23:10
- PR 340: refreshed (clean) at 00:02, before its selection at 00:28
- PR 349: refreshed (clean) at 00:39, before its selection at 01:01

**The early builds made by hand** (step I12, L9). The queue brought no red, late or unused one, so they were made on four disposable drafts (344 to 347, closed), each with the commit and the run given by `--pair`. All but the last run of 346 had a trial branch as their base, not `main`.

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 344, red (by hand) | 342 | yes | red: none admissible (run 51192861827: it concluded failure) | 2 / 63 / - / - | 0 / 90 / 0 | 5.5 | 6 | 2 | -, 0 | 270 | - | -0.0 |
| 346, unused (by hand) | 345, not landed | yes | unused: none admissible (run 51192852652: the front change 11f72c9cd7 it was built on has not landed) | 2 / - / - / - | 0 / 1 / 0 | 1.9 | 7 | 1 | -, 0 | 50 | - | -0.0 |
| 346, late (by hand) | 343 | yes | late: none for this tree | 3 / - / - / - | 2 / 2 / 0 | 2.9 | - | 3 | -, 0 | 58 | 89 | -0.1 |
| 345, "late" that came in time (by hand) | 342 | yes | used | 3 / 169 / 11 / 15 | 1 / 67 / 0 | 3.8 | 10 | 3 | -, 0 | 163 | 69 | -1.5 |
| 347, "late" that came in time (by hand) | 342 | yes | used | 3 / 190 / 28 / 10 | 1 / 81 / 0 | 4.6 | 10 | 3 | -, 0 | 193 | 73 | -2.0 |
| 347, "late" that came in time (by hand) | 343 | yes | used | 3 / 117 / 55 / 10 | 1 / 95 / 0 | 3.6 | 12 | 2 | -, 0 | 137 | 64 | -1.2 |

Reading it:

- **Every landing was within 45 minutes of its readiness,** and none was overtaken: the oldest ready change went first each time. The median is 19 minutes, against 14 in the round before and a target of 15. Four changes (343, 348, 340, 349) were already up to date with `main` when they became ready, and landed within four minutes. For the nine that queued behind one another (334 to 342) it was 26. What was left for them is the wait for the front (longest 27): up to four changes were ready at once, and each run of the front takes 6 to 14 minutes.
- **No look at `main` was thrown away and no merge request went unanswered,** in the thirteen landings after I13's own. The rule cost nothing that can be seen.
- **All seven early builds were used,** each of a tree predicted exactly: +19.4 minutes by the cautious estimate, for 62 runner minutes. By one clock, against ordinary builds of the same trees on other machines, 34 to 47. With the two of the round before (3.10), nine of nine: +22.7 minutes for 86 runner minutes.
- **A red, an unused and a late one did no harm.** The red one was refused for its conclusion, and the change's own build then failed by itself, with the same error. The unused one was refused because the change that it was built on had not landed, which is the safeguard at work. The late one was not there at the look-up. The three cost 0.1 minutes at most.
- **P23 (340) was open for 157 minutes before it was ready.** That isn't the queue's: the audit found that it took away the key proofs of a program that A9 had brought in the meantime, and its thread corrected the change.
- **It took four tries to be late.** Three early builds that were started 12 to 28 seconds after the change's own run still ended before it. The loss shown for these three (1.2 to 2.0 minutes) isn't one: the estimate supposes an ordinary build from the same stores, but the run's own stores were those of the trial branch, and it had 67 to 95 modules to compile where the early build had one.
- **The judgement asked for by L9** (after ten pairs, with a red, a late and an unused one): there are nine from the queue and eight by hand. Early builds save about two and a half minutes for each change that has another in front of it, and cost nothing when they fail. They pay, and stay.

### 3.13 The round of the port to Lean 4.36.0 (23 December), from the API

`scripts/merge-log.py 354 355 356 358 357 360 361 362 359 364 365 363`. 354 is step I16, 355 the preparations for the port, 356 the port itself; 358 is docs only. Before them the design round, PR 353, docs only, landed at 02:58.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 354 | 03:05 | 03:13 | 03:13 | - (none) | 03:14 | 0 | 0 | - | all green | 0.4 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 | 0 | 0 | 51234233986 (8 min) |
| 355 | 04:16 | 04:54 | 04:54 | - (none) | 04:55 | 1 | 1 | - | memo comparison | 0.9 | 37 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 40 | 0 | 0 | 51245463410 (24 min) |
| 356 | 05:48 | 06:25 | 06:25 | - (none) | 06:31 | 5 | 5 | - | memo comparison | 5.4 | 38 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 | 27 | 13 | 0 | 51262189094 (17 min) |
| 358 | 06:54 | 06:55 | 06:55 | - (none) | 06:56 | 1 | 1 | - | review | 1.0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 51270430483 (1 min) |
| 357 | 06:54 | 07:04 | 07:04 | 06:56 (clean) | 07:08 | 3 | 3 | - | all green | 1.1 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 1 | 0 | 20 | 20 | 0 | 51270866983 (10 min) |
| 360 | 07:03 | 07:14 | 07:14 | 07:09 (clean) | 07:19 | 6 | 6 | - | all green | 0.8 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 | 1 | 0 | 19 | 21 | 0 | 51273003795 (10 min) |
| 361 | 07:05 | 07:13 | 07:19 | 07:21 (clean) | 07:28 | 15 | 15 | - | all green | 0.5 | 8 | 0 | 6 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 15 | 16 | 0 | 51275076222 (7 min) |
| 362 | 07:06 | 07:19 | 07:28 | 07:29 (clean) | 07:40 | 21 | 21 | - | all green | 0.5 | 12 | 1 | 9 | 0 | 1 | 0 | 0 | 10 | 0 | 0 | 0 | 20 | 22 | 0 | 51276432975 (10 min) |
| 359 | 06:57 | 07:15 | 07:40 | 07:41 (clean) | 07:58 | 43 | 43 | - | all green | 1.0 | 18 | 25 | 0 | 0 | 1 | 0 | 0 | 16 | 0 | 1 | 0 | 26 | 26 | 0 | 51278421946 (16 min) |
| 364 | 07:27 | 07:41 | 07:58 | 08:00 (clean) | 08:16 | 35 | 35 | - | all green | 0.7 | 14 | 0 | 17 | 0 | 2 | 0 | 0 | 16 | 0 | 1 | 0 | 24 | 23 | 0 | 51281690763 (16 min) |
| 365 | 07:35 | 07:42 | 08:16 | 08:17 (clean) | 08:25 | 43 | 43 | - | all green | 0.4 | 6 | 0 | 34 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 16 | 16 | 0 | 51284794930 (7 min) |
| 363 | 07:10 | 07:45 | 08:25 | 08:25 (clean) | 08:40 | 55 | 55 | - | all green | 0.5 | 35 | 0 | 40 | 0 | 1 | 0 | 0 | 14 | 0 | 0 | 0 | 24 | 54 | 29 | 51286294331 (14 min) |

Landings: 12 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 10.5 min, longest 55, within 45 minutes 11 of 12
- from the latest readiness to landing: median 10.5 min, longest 55, within 45 minutes 11 of 12
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 10.5 min, longest 55, within 45 minutes 11 of 12
- overtakes: 0, most of one change 0
- PR 362: blocked 07:20 by its thread checks it against V25 first
- PR 362: unblocked 07:20
- PR 362: registered 07:08 to land after 360
- PR 362: 360 was closed 07:19
- PR 359: blocked 07:15 by PR 362
- PR 359: unblocked 07:40
- PR 359: registered 07:04 to land after 360
- PR 359: registered 07:08 to land after 362
- PR 359: 360 was closed 07:19
- PR 359: 362 was closed 07:40
- last gate to landing: median 0.7 min, slowest 5.4; the last gate was all green 9 times, memo comparison 2 times, review 1 times
- before readiness: median 11.7 min, slowest 38
- waiting for a prerequisite: median 0.0 min, slowest 25
- waiting for the front: median 0.0 min, slowest 40
- idle before the refresh: median 0.3 min, slowest 2
- refresh run: median 5.9 min, slowest 16
- idle after the last gate: median 0.7 min, slowest 5
- ready queue: at most 4; busy 1.6 h; landings per busy hour 7.33
- runner minutes per landing (the jobs' durations): on the landing head, median 20; on superseded heads, median 18, slowest 54; of these on heads that no review and no check refers to, 29 in all
- PR 357: refreshed (clean) at 06:56, before its selection at 07:04
- PR 360: refreshed (clean) at 07:09, before its selection at 07:14

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 361 | 360 | yes | used | 3 / - / 6 / 7 | 14 / 0 / 0 | 2.4 | 7 | 4 | verified, 15 | 87 | 170 | +1.4 |
| 362 | 361 | yes | used | 2 / 252 / 5 / 9 | 227 / 114 / 0 | 6.4 | 10 | 9 | verified, 24 | 330 | 465 | +2.3 |
| 359 | 362 | yes | used | 4 / 577 / 23 / 3 | 409 / 389 / 0 | 11.9 | 16 | 13 | verified, 24 | 628 | 755, 583 | -0.8 |
| 359 | 362 | yes | used | 4 / 577 / 23 / 3 | 409 / 389 / 0 | 11.9 | 16 | 12 | verified, 24 | 628 | 631, 583 | -0.8 |
| 365 | 364 | yes | used | 5 / - / 37 / 6 | 16 / 0 / 0 | 2.7 | 7 | 4 | pending, 18 | 66 | 189 | +2.1 |
| 363 | 359 | no | used | 3 / 483 / 8 / 14 | 412 / 310 / 0 | 10.5 | 14 | 9 | pending, 0 | 552 | - | -1.0 |
| 363 | 365 | yes | used | 3 / 483 / 8 / 14 | 466 / 310 / 0 | 10.5 | 14 | 13 | pending, 0 | 552 | 723 | +2.3 |

Early builds: 7 with a run to serve, 0 without one. Predicted exactly: 6 of 7. There when wanted: 6 of 6. Used: 6 of 6.
Saved, signed, by estimate: +5.4 min in all, for 64 runner minutes of early builds, 0 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (6 pairs): from +7.0 to +10.7 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 6 so far, no red and no late and no unused one; replays aren't counted.

- Every landing (12), from opening to landing: median 35.8 min, longest 90
- Every landing (12), from the first readiness to landing: median 10.5 min, longest 55, within 45 minutes 11 of 12

Reading it:

- **The upgrade went in as three changes, each alone:** I16 at 03:14, the preparations at 04:55 and the port at 06:31. No code landed between the last two, so that the baseline and the port differ in the port only. `main`'s own runs on all three are green.
- **Eleven of twelve landed within 45 minutes of being ready,** with a median of 10.5. The median flatters the round: the first six had nobody in front of them (at most 6 minutes). The other six, which queued, had 39 at the median, against 26 in the round before (3.12).
- **I18 (363) took 55 minutes, ten over the limit.** Six changes became ready between 07:13 and 07:45, and it was the last of them. In front of it went, among others, A10 (16 minutes in CI), G15 (16) and I19's second part (7). The order was by age, as the rule says, and nothing overtook it. The threads all start when the port lands, so they are all ready together; three long rebuilds in a row are then enough to pass the limit.
- **The port waited 5 minutes for nothing.** It was ready at 06:25; the queue wasn't running, and started when its thread said that it was ready, at 06:30. The queue is a process in the integrator's session and ends when the session rests.
- **The queue stopped once by its own rule** (07:59): the list named I18 before G15, which would have put G15 over its 45 minutes. It was started again a minute later in the order of age.
- **Five changes used an early build** (361, 362, 359, 365, 363), each of a tree predicted exactly. The table has seven rows: the queue was started again while A10 waited, and then built A10's tree a second time; and one build of I18's tree was made for a front that G15 then replaced. Counting each change once, the cautious estimate is +7.3 minutes; the 64 runner minutes include the two that weren't needed. The script counted a repeated early build as a second saving or loss; repaired the same day, it gives these five rows and +7.2 minutes.
- **A10's early build lost 0.8 minutes:** the change's own run waited 577 seconds for it. An early build of a change that rebuilds more than half of the tree ends little before the ordinary one.
- **After the port CI's own checks are shorter.** The audit job took 430 seconds on 4.25.0 (354) and 120 to 175 in the runs looked at after the port. `doc/reports/REPORT-I17.md` section 6 has the comparison made for that purpose.

### 3.14 The round with a second implementation (23 December, evening), from the API

`scripts/merge-log.py 385 387 389 388 386 392 393 395 391 394`. 385 is step V26, 387 M10, 389 A11, 388 C5, 386 and 395 the two parts of I21, 392 G16, 393 CA4A (Agda only), 391 I20, 394 the study of constructive recursion. Before them the design round, PR 382, landed at 19:43 and CA3, PR 384, at 19:46.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 385 | 20:14 | 20:27 | 20:27 | - (none) | 20:27 | 1 | 1 | - | all green | 0.5 | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 22 | 0 | 0 | 51428263539 (12 min) |
| 387 | 20:23 | 20:33 | 20:33 | 20:28 (clean) | 20:39 | 6 | 6 | - | all green | 1.1 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 | 1 | 0 | 19 | 20 | 0 | 51430875000 (10 min) |
| 389 | 20:32 | 20:48 | 20:48 | 20:40 (clean) | 20:57 | 9 | 9 | - | all green | 0.8 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 9 | 0 | 1 | 0 | 25 | 50 | 0 | 51433220969 (16 min) |
| 388 | 20:28 | 21:20 | 21:20 | 20:58 (clean) | 21:21 | 1 | 1 | - | all green | 1.1 | 52 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 26 | 59 | 38 | 51437709815 (16 min) |
| 386 | 20:16 | 21:23 | 21:23 | 21:22 (clean) | 21:45 | 41 | 22 | - | all green | 13.3 | 67 | 0 | 0 | 0 | 0 | 0 | 0 | 9 | 13 | 0 | 0 | 21 | 99 | 60 | 51441232870 (9 min) |
| 392 | 21:17 | 21:29 | 21:45 | 21:46 (clean) | 21:54 | 25 | 25 | - | all green | 0.8 | 12 | 0 | 16 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 17 | 22 | 0 | 51445583667 (7 min) |
| 393 | 21:26 | 21:30 | 21:54 | 21:55 (clean) | 22:00 | 29 | 29 | - | all green | 0.5 | 5 | 0 | 23 | 0 | 1 | 0 | 0 | 4 | 0 | 0 | 0 | 4 | 5 | 0 | 51447280267 (4 min) |
| 395 | 21:45 | 22:08 | 22:08 | 22:08 (clean) | 22:23 | 15 | 15 | - | all green | 1.2 | 23 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 0 | 1 | 0 | 24 | 61 | 29 | 51449764430 (14 min) |
| 391 | 21:08 | 22:50 | 22:50 | 22:29 (clean) | 22:52 | 74 | 2 | - | review | 1.5 | 102 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 28 | 91 | 29 | 51453502573 (18 min) |
| 394 | 21:45 | 22:46 | 22:52 | 22:52 (clean) | 23:01 | 15 | 15 | 391 | all green | 1.1 | 61 | 0 | 6 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 18 | 85 | 22 | 51457668204 (7 min) |

Landings: 10 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 15.0 min, longest 74, within 45 minutes 9 of 10
- from the latest readiness to landing: median 12.2 min, longest 29, within 45 minutes 10 of 10
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 12.2 min, longest 29, within 45 minutes 10 of 10
- overtakes: 1, most of one change 1
- PR 391: blocked 21:38 by PR 392
- PR 391: blocked 21:54 by a conflict with main
- PR 391: blocked 22:00 by a conflict in CHECKS.md
- PR 391: unblocked 22:51
- PR 391: registered 21:22 to land after 392
- PR 391: 392 was closed 21:54
- PR 394: overtaken by 391: it is built and on its last review; the other would start its build again
- PR 394: blocked 22:46 by review findings
- PR 394: unblocked 22:50
- last gate to landing: median 1.1 min, slowest 13.3; the last gate was all green 9 times, review 1 times
- before readiness: median 19.5 min, slowest 102
- waiting for the front: median 0.0 min, slowest 23
- idle before the refresh: median 0.0 min, slowest 1
- refresh run: median 6.1 min, slowest 14
- a gate other than the build: median 0.0 min, slowest 13
- idle after the last gate: median 0.9 min, slowest 2
- ready queue: at most 3; busy 1.4 h; landings per busy hour 7.13
- runner minutes per landing (the jobs' durations): on the landing head, median 22; on superseded heads, median 54, slowest 99; of these on heads that no review and no check refers to, 178 in all
- PR 387: refreshed (clean) at 20:28, before its selection at 20:33
- PR 389: refreshed (clean) at 20:40, before its selection at 20:48
- PR 388: refreshed (clean) at 20:58, before its selection at 21:20
- PR 386: refreshed (clean) at 21:22, before its selection at 21:23
- PR 395: refreshed (clean) at 22:08, before its selection at 22:08
- PR 391: refreshed (clean) at 22:29, before its selection at 22:50

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 392 | 386 | yes | used | 8 / - / 15 / 17 | 140 / 0 / 0 | 3.1 | 7 | 10 | verified, 21 | 88 | 544, 415 | +7.6 |

Early builds: 1 with a run to serve, 1 without one. Predicted exactly: 1 of 1. There when wanted: 1 of 1. Used: 1 of 1.
Saved, signed, by estimate: +7.6 min in all, for 18 runner minutes of early builds, 8 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (1 pairs): from +5.4 to +7.6 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 1 so far, no red and no late and no unused one; replays aren't counted.

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 385 | 20:14 | 20:27 | 13 | 1 | alone |
| 387 | 20:23 | 20:39 | 16 | 6 | - |
| 390 | 20:32 | 20:40 | 7 | 6 | not in the series |
| 389 | 20:32 | 20:57 | 25 | 9 | alone |
| 388 | 20:28 | 21:21 | 53 | 1 | alone |
| 386 | 20:16 | 21:45 | 89 | 41 | - |
| 392 | 21:17 | 21:54 | 37 | 25 | - |
| 393 | 21:26 | 22:00 | 34 | 29 | - |
| 395 | 21:45 | 22:23 | 38 | 15 | - |
| 396 | 22:09 | 22:24 | 15 | 13 | not in the series |
| 391 | 21:08 | 22:52 | 104 | 74 | conflict |
| 394 | 21:45 | 23:01 | 76 | 15 | - |

- Every landing (12), from opening to landing: median 35.2 min, longest 104
- Every landing (12), from the first readiness to landing: median 13.8 min, longest 74, within 45 minutes 11 of 12
- The series (10), from opening to landing: median 37.4 min, longest 104
- The series (10), from the first readiness to landing: median 15.0 min, longest 74, within 45 minutes 9 of 10

Compiling, beside waiting (section 12 of `PLAN.md` asks for the two apart). The build job on the head that landed, in seconds:

| 385 | 387 | 389 | 388 | 386 | 392 | 393 | 395 | 391 | 394 |
|---|---|---|---|---|---|---|---|---|---|
| 457 | 355 | 679 | 725 | 278 | 184 | no Lean build | 579 | 827 | 138 |

Reading it:

- **Nine of ten landed within 45 minutes of being ready,** with a median of 15. The slowest is I20 (391), 74 minutes from its first readiness.
- **Waiting for the front was small:** 0 at the median, 23 minutes at the longest (393), against 40 in the round before. Only 392, 393 and 394 waited behind another change at all.
- **Compiling was the larger part.** The build job took 457 seconds at the median of the nine changes with Lean code, and 827 at the longest. The four longest (391, 388, 389, 395) rebuilt 470 to 680 modules each.
- **What made I20 slow was a planned wait and two conflicts, not the queue.** It was first ready at 21:38, and was registered to land after G16, which landed at 21:54. It then conflicted with `main`, and at 22:00 again in `doc/CHECKS.md`. The merged head needed a full run, with the longest build of the round. The last three minutes went to a review finding that was mistaken: it was answered without an edit, and the queue rightly wants a clean review of the head, so the review was asked for once more.
- **One overtake, recorded:** I20 went before 394, because it was already built on the current `main`. It cost 394 six minutes.
- **I21 part 1 (386) waited 13 minutes for one gate,** the comparison of the audit with and without its memo, which a change to those files needs. Its build job took under 5 minutes.
- **One change used an early build** (392): predicted exactly, there when wanted, 140 modules, 5.4 to 7.6 minutes saved. The queue was started again while 392 waited, and built its tree a second time; that build served no run. The question of L9 was judged in 3.12; this pair agrees with it.
- **An Agda landing doesn't disturb the Lean store.** The first Lean run after an Agda-only landing (PR 373, after CA1) rebuilt no module. In this round CA4A (393) landed in 6 minutes from its selection, with no Lean job.

### 3.15 The rounds of PRs 404 and 418 (24 December, night), from the API

`scripts/merge-log.py 405 410 406 412 411 415 409 413 408 418 407 417 424 420 419 421 422 427`. 405 is the last part of step I21; 406 V27; 412 M11; 411, 417 and 424 I22; 409 A12; 413 I17E; 408 and 419 C6; 407 and 421 G17; 420 V28; 422 I23; 410, 415 and 427 the Agda and compilation streams (CA5, CA6, CU0); 418 the second design round. Before them, on 23 December, PR 402 landed at 23:48 and the first design round, PR 404, at 23:49. 414, 416 and 423 are reviews and plans that Tim merged. M12 (426), CA7 (425) and the audit rule of step I23 (428) came after these figures were taken.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 405 | 00:08 | 00:19 | 00:19 | 23:53 (clean) | 00:21 | 2 | 2 | - | all green | 2.5 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 26 | 230 | 230 | 51470119730 (11 min) |
| 410 | 00:30 | 00:38 | 00:38 | 00:30 (clean) | 00:40 | 2 | 2 | - | all green | 2.3 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 8 | 0 | 0 | 51473585020 (8 min) |
| 406 | 00:20 | 00:43 | 00:43 | 00:45 (clean) | 00:52 | 9 | 9 | - | all green | 1.0 | 23 | 0 | 0 | 0 | 2 | 0 | 0 | 6 | 0 | 1 | 0 | 16 | 45 | 0 | 51475954408 (6 min) |
| 412 | 00:40 | 00:53 | 00:53 | 00:55 (clean) | 01:05 | 13 | 13 | - | all green | 0.9 | 12 | 0 | 0 | 0 | 2 | 0 | 0 | 10 | 0 | 1 | 0 | 21 | 21 | 0 | 51477542831 (10 min) |
| 411 | 00:32 | 00:54 | 01:05 | 01:07 (clean) | 01:26 | 32 | 32 | - | all green | 0.6 | 22 | 0 | 11 | 0 | 1 | 0 | 0 | 19 | 0 | 1 | 0 | 26 | 53 | 0 | 51479864028 (15 min) |
| 415 | 01:08 | 01:09 | 01:26 | - (none) | 01:28 | 18 | 18 | - | review | 18.4 | 1 | 0 | 17 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 1 | 0 | 0 | 51479631862 (1 min) |
| 409 | 00:28 | 00:50 | 01:28 | 01:30 (clean) | 01:54 | 65 | 65 | 415 | all green | 0.8 | 21 | 37 | 1 | 0 | 2 | 0 | 0 | 24 | 0 | 1 | 0 | 32 | 64 | 0 | 51483220777 (22 min) |
| 413 | 00:43 | 01:27 | 01:54 | 01:55 (clean) | 02:03 | 37 | 37 | - | all green | 0.7 | 44 | 0 | 28 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 17 | 33 | 0 | 51486793241 (7 min) |
| 408 | 00:26 | 00:46 | 02:03 | 02:04 (clean) | 02:22 | 96 | 96 | 413 | all green | 0.6 | 20 | 74 | 4 | 0 | 1 | 0 | 0 | 17 | 0 | 1 | 0 | 25 | 30 | 0 | 51488136196 (17 min) |
| 418 | 02:12 | 02:15 | 02:22 | - (none) | 02:24 | 10 | 9 | - | review | 8.8 | 3 | 4 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 1 | 1 | 0 | 51489590123 (1 min) |
| 407 | 00:25 | 00:48 | 02:24 | 02:24 (clean) | 02:46 | 119 | 119 | 418 | all green | 0.6 | 23 | 94 | 2 | 0 | 1 | 0 | 0 | 21 | 0 | 1 | 0 | 31 | 86 | 0 | 51491207362 (21 min) |
| 417 | 01:32 | 02:21 | 02:47 | 02:47 (clean) | 03:02 | 41 | 41 | - | all green | 0.8 | 49 | 26 | 0 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 23 | 60 | 32 | 51494626732 (14 min) |
| 424 | 03:14 | 03:14 | 03:14 | - (none) | 03:17 | 3 | 3 | - | review | 2.6 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 1 | 0 | 0 | 51498518173 (1 min) |
| 420 | 02:39 | 02:55 | 03:17 | 03:18 (clean) | 03:27 | 32 | 32 | 424 | all green | 0.7 | 15 | 0 | 22 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 18 | 66 | 0 | 51499155448 (8 min) |
| 419 | 02:32 | 03:00 | 03:27 | 03:28 (clean) | 03:36 | 36 | 36 | 424 | all green | 0.5 | 29 | 0 | 26 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 18 | 63 | 0 | 51500619494 (8 min) |
| 421 | 02:47 | 03:00 | 03:37 | 03:38 (clean) | 03:46 | 47 | 47 | - | all green | 0.9 | 13 | 37 | 0 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 18 | 23 | 0 | 51502082386 (8 min) |
| 422 | 02:52 | 03:31 | 03:46 | 03:47 (clean) | 04:06 | 34 | 34 | - | all green | 7.8 | 39 | 0 | 15 | 0 | 1 | 0 | 0 | 11 | 0 | 8 | 0 | 30 | 59 | 28 | 51503457360 (11 min) |
| 427 | 03:54 | 03:55 | 04:06 | - (none) | 04:08 | 13 | 13 | - | review | 13.0 | 1 | 7 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 1 | 0 | 0 | 51504444903 (1 min) |

Landings: 18 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 31.9 min, longest 119, within 45 minutes 14 of 18
- from the latest readiness to landing: median 31.9 min, longest 119, within 45 minutes 14 of 18
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 16.8 min, longest 37, within 45 minutes 18 of 18
- overtakes: 5, most of one change 1
- PR 409: overtaken by 415: documentation, lands in a minute without a run
- PR 409: blocked 00:50 by PR 411
- PR 409: unblocked 01:27
- PR 409: registered 00:39 to land after 411
- PR 409: 411 was closed 01:26
- PR 413: blocked 01:28 by its thread repairs it after a review
- PR 413: unblocked 01:29
- PR 408: overtaken by 413: it is built, and lands in five minutes
- PR 408: blocked 00:47 by PR 409
- PR 408: unblocked 02:00
- PR 408: registered 00:39 to land after 409
- PR 408: 409 was closed 01:54
- PR 418: blocked 02:18 by PR 408
- PR 418: unblocked 02:22
- PR 418: registered 02:18 to land after 408
- PR 418: 408 was closed 02:22
- PR 407: overtaken by 418: documentation, lands in a minute without a run
- PR 407: blocked 00:49 by PR 408
- PR 407: unblocked 02:22
- PR 407: registered 00:39 to land after 408
- PR 407: 408 was closed 02:22
- PR 417: blocked 02:22 by PR 407
- PR 417: unblocked 02:47
- PR 417: registered 02:00 to land after 407
- PR 417: 407 was closed 02:46
- PR 420: overtaken by 424: documentation, lands in a minute without a run
- PR 419: overtaken by 424: documentation, lands in a minute without a run
- PR 421: blocked 03:02 by PR 419
- PR 421: unblocked 03:37
- PR 421: registered 02:59 to land after 419
- PR 421: 419 was closed 03:36
- PR 422: blocked 03:32 by its thread splits it
- PR 422: unblocked 03:37
- PR 427: blocked 03:59 by PR 422
- PR 427: unblocked 04:06
- PR 427: registered 03:59 to land after 422
- PR 427: 422 was closed 04:06
- last gate to landing: median 0.9 min, slowest 18.4; the last gate was all green 14 times, review 4 times
- before readiness: median 17.7 min, slowest 49
- waiting for a prerequisite: median 0.0 min, slowest 94
- waiting for the front: median 2.4 min, slowest 28
- idle before the refresh: median 0.9 min, slowest 2
- refresh run: median 8.1 min, slowest 24
- idle after the last gate: median 0.9 min, slowest 8
- ready queue: at most 5; busy 3.5 h; landings per busy hour 5.14
- runner minutes per landing (the jobs' durations): on the landing head, median 18; on superseded heads, median 39, slowest 230; of these on heads that no review and no check refers to, 291 in all
- PR 405: refreshed (clean) at 23:53, before its selection at 00:19
- PR 410: refreshed (clean) at 00:30, before its selection at 00:38
- PR 411: 2 refreshes after selection (main moved during integration)
- PR 409: 2 refreshes after selection (main moved during integration)

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 411 | 412 | yes | used | 6 / 247 / 17 / 8 | 265 / 131 / 0 | 6.4 | 10 | 10 | verified, 31 | 297 | 515 | +2.5 |
| 409 | 411 | no | unused: none for this tree | 1 / - / - / - | 488 / 694 / 0 | 19.0 | 23 | 18 | verified, 30 | 1090 | - | -0.0 |
| 408 | 413 | yes | used | 5 / 621 / 6 / 7 | 588 / 569 / 0 | 12.1 | 17 | 13 | verified, 33 | 668 | 694, 1067 | -0.8 |
| 407 | 408 | no | unused: none for this tree | 1 / - / - / - | 566 / 612 / 0 | 16.0 | 21 | 14 | verified, 27 | 914 | - | -0.0 |
| 417 | 407 | yes | used | 3 / 396 / 6 / 10 | 604 / 326 / 0 | 8.9 | 14 | 12 | verified, 28 | 482 | 692 | +3.5 |
| 419 | 420 | yes | used | 3 / - / 10 / 19 | 34 / 0 / 0 | 2.5 | 8 | 4 | verified, 18 | 73 | 177, 193 | +1.8 |
| 421 | 419 | yes | used | 3 / 34 / 5 / 17 | 153 / 0 / 0 | 2.5 | 8 | 7 | verified, 27 | 87 | 376, 611 | +4.9 |
| 422 | 421 | yes | used | 3 / - / 10 / 6 | 56 / 0 / 0 | 2.7 | 11 | 4 | verified, 29 | 77 | 209 | +2.2 |

Early builds: 8 with a run to serve, 2 without one. Predicted exactly: 6 of 8. There when wanted: 6 of 6. Used: 6 of 6.
Saved, signed, by estimate: +14.1 min in all, for 105 runner minutes of early builds, 23 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (6 pairs): from +16.3 to +26.7 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 6 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 409 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 405 | 646 | 19 | 98 | 487 | 1 | 32 | 1 | - | - |
| 410 | 474 | - | - | - | - | - | - | - | - |
| 406 | 378 | 17 | 58 | 251 | 0 | 0 | 0 | - | - |
| 412 | 574 | 17 | 218 | 267 | 59 | 430 | 59 | - | - |
| 411 | 923 | 46 | 532 | 280 | 273 | 1593 | 273 | 0.79 | 2014 |
| 415 | 41 | - | - | - | - | - | - | - | - |
| 409 | 1326 | 18 | 998 | 242 | 694 | 3184 | 694 | 1.00 | 3184 |
| 413 | 440 | 34 | 65 | 245 | 0 | 0 | 0 | - | - |
| 408 | 1004 | 27 | 668 | 250 | 569 | 2049 | 569 | 0.74 | 2776 |
| 418 | 59 | - | - | - | - | - | - | - | - |
| 407 | 1283 | 33 | 914 | 289 | 612 | 2962 | 596 | 0.96 | 3096 |
| 417 | 822 | 17 | 482 | 269 | 326 | 1210 | 324 | 1.17 | 1032 |
| 424 | 40 | - | - | - | - | - | - | - | - |
| 420 | 497 | 20 | 86 | 328 | 0 | 0 | 0 | - | - |
| 419 | 498 | 19 | 72 | 329 | 0 | 0 | 0 | - | - |
| 421 | 470 | 18 | 87 | 303 | 0 | 0 | 0 | - | - |
| 422 | 636 | 19 | 77 | 456 | 0 | 0 | 0 | - | - |
| 427 | 51 | - | - | - | - | - | - | - | - |

The speed factor is the ratio of the seconds that the modules in common with 409 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 405 | 00:08 | 00:21 | 13 | 2 | alone |
| 410 | 00:30 | 00:40 | 10 | 2 | alone |
| 406 | 00:20 | 00:52 | 32 | 9 | - |
| 412 | 00:40 | 01:05 | 25 | 13 | - |
| 414 | 01:08 | 01:09 | 1 | 0 | not in the series |
| 411 | 00:32 | 01:26 | 54 | 32 | - |
| 415 | 01:08 | 01:28 | 19 | 18 | - |
| 416 | 01:29 | 01:31 | 1 | 0 | not in the series |
| 409 | 00:28 | 01:54 | 86 | 65 | - |
| 413 | 00:43 | 02:03 | 81 | 37 | - |
| 408 | 00:26 | 02:22 | 116 | 96 | - |
| 418 | 02:12 | 02:24 | 12 | 10 | - |
| 407 | 00:25 | 02:46 | 141 | 119 | - |
| 417 | 01:32 | 03:02 | 90 | 41 | - |
| 423 | 03:12 | 03:14 | 1 | 0 | not in the series |
| 424 | 03:14 | 03:17 | 3 | 3 | - |
| 420 | 02:39 | 03:27 | 47 | 32 | - |
| 419 | 02:32 | 03:36 | 65 | 36 | - |
| 421 | 02:47 | 03:46 | 59 | 47 | - |
| 422 | 02:52 | 04:06 | 74 | 34 | - |
| 427 | 03:54 | 04:08 | 14 | 13 | - |

- Every landing (21), from opening to landing: median 32.2 min, longest 141
- Every landing (21), from the first readiness to landing: median 18.4 min, longest 119, within 45 minutes 17 of 21
- The series (18), from opening to landing: median 50.6 min, longest 141
- The series (18), from the first readiness to landing: median 31.9 min, longest 119, within 45 minutes 14 of 18

The build job on the head that landed, in seconds:

| 405 | 406 | 412 | 411 | 409 | 413 | 408 | 407 | 417 | 420 | 419 | 421 | 422 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 140 | 110 | 290 | 597 | 1066 | 161 | 727 | 961 | 536 | 149 | 150 | 149 | 161 |

Reading it:

- **Four of eighteen missed the 45 minutes, all of them held on purpose behind another change:** G17 part 1 (407) took 119 minutes, C6 part 1 (408) 96, A12 (409) 65 and G17 part 2 (421) 47. The plan let the changes near the root land one after another, and the first four (411, 409, 408, 407) were ready within ten minutes of each other. With the planned waits left out, all eighteen are within 37 minutes. So the order costs what it was expected to cost, and only fewer or shorter rebuilds near the root make it cheaper.
- **Compiling, not the queue.** Waiting for the front was 2.4 minutes at the median. The five changes near the root (411, 409, 408, 407, 417) have 536 to 1,066 seconds of build each, together 65 minutes of a busy time of 3.5 hours. The other eight took 110 to 290.
- **The slow builds are work, not slow machines.** By the table of step I23, A12 and G17 part 1 did 3,184 and 2,962 seconds of work on machines of about the same speed. C6 part 1 looks cheaper by the clock than it is: its machine was a quarter faster.
- **Eight changes had an early build; six used it,** each with its tree predicted exactly, for 14.1 minutes saved by the cautious estimate, and 16 to 27 by one clock.
- **Documentation spoiled the other two, the two longest builds.** An early build counts only for the very tree that it was made of. Between A12's early build and its run landed 415 and 416, and between G17 part 1's and its run 418: documents only. Each compiled again what had been compiled (694 modules, of which 488 early; 612, of which 566). 415 and 418 were the integrator's doing: they were put between two changes, which is right for the change being tested and wrong for the early build behind it.
- **A document that lands while a change is being tested costs a second run.** 411 lost eight minutes to 414: the run that was made obsolete had used its early build and was green at 01:17, and the one that landed compiled 273 modules again (corrected; `doc/integration/EARLY-DOCS.md`). 409 lost less than one to 416. V28 (420) was about to land when 423 did, and began again: 12 minutes.
- **One hold didn't end.** The queue was told that 408 waits for "PR 409", and read this as a remark, not as the number of a change. After 409 had landed it passed 408 over and took 413 (I17E). That cost 408 nine minutes and its early build. Repaired with this log: a change is recognised however its number is written, a hold on a change ends when it closes, and a self-test has this case.
- **PR 402 was used:** the queue was started again several times, and no early build was made twice for one tree. The two that served no run are those of the point above.

Proposed for the next design round, since it touches a safeguard that Tim set (CB3): let an early build count also when the tree under test differs from it in documentation only, by the one policy in `scripts/change_routes.py`. No Lean module reads a document, and `main`'s own run compiles every landed module again. It would have served 409 and 407. The same argument could spare a tested change its second run after a document lands; there the next change's store must be thought through first, since it is found by the landed tree.

### 3.16 The round of PRs 436 and 437 (24 December, early morning), from the API

`scripts/merge-log.py 434 438 439 441 440 442 449 444 443 445 447 446 448`. 434 is REP1, 443 REP2, 446 REP3, 447 M13 and 445 V29 (the Lean stream); 441, 440, 442 and 444 are CA9B, CA8, CA9A and CA9C, and 448 is CAF1 (the Cubical Agda stream); 438 and 439 are the integrator's measurement and rule for early builds, and 449 its division of the Agda check. 436 and 437 are the plans, which Tim merged.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 434 | 05:31 | 05:41 | 05:41 | 05:19 (clean) | 05:42 | 1 | 1 | - | all green | 1.5 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 20 | 0 | 0 | 51518445219 (9 min) |
| 438 | 06:22 | 06:28 | 06:28 | 06:21 (clean) | 06:29 | 0 | 0 | - | all green | 0.5 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 | 0 | 0 | 51525911579 (7 min) |
| 439 | 06:29 | 06:41 | 06:41 | - (none) | 06:42 | 1 | 1 | - | all green | 1.2 | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 29 | 0 | 0 | 51527045021 (12 min) |
| 441 | 06:35 | 06:51 | 06:51 | 06:54 (clean) | 07:04 | 13 | 13 | - | all green | 1.8 | 16 | 0 | 0 | 0 | 3 | 0 | 0 | 9 | 0 | 2 | 0 | 9 | 19 | 11 | 51530787337 (9 min) |
| 440 | 06:29 | 06:43 | 07:04 | 07:05 (clean) | 07:21 | 38 | 38 | 441 | all green | 0.5 | 13 | 0 | 21 | 0 | 1 | 0 | 0 | 16 | 0 | 0 | 0 | 16 | 23 | 11 | 51532588309 (16 min) |
| 442 | 06:40 | 06:51 | 07:21 | 07:23 (clean) | 07:39 | 48 | 48 | - | all green | 0.9 | 11 | 0 | 30 | 0 | 1 | 0 | 0 | 16 | 0 | 1 | 0 | 16 | 11 | 0 | 51535336453 (16 min) |
| 449 | 07:30 | 07:38 | 07:39 | 07:41 (clean) | 07:48 | 11 | 11 | - | all green | 0.6 | 8 | 0 | 2 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 35 | 35 | 0 | 51538198092 (7 min) |
| 444 | 06:45 | 06:57 | 07:48 | 07:49 (clean) | 07:57 | 60 | 60 | 449 | all green | 0.7 | 11 | 0 | 52 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 11 | 0 | 51539477067 (7 min) |
| 443 | 06:41 | 06:58 | 07:57 | 07:58 (clean) | 08:08 | 70 | 70 | 449 | all green | 0.6 | 17 | 0 | 59 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 21 | 44 | 20 | 51540745175 (10 min) |
| 445 | 06:46 | 07:05 | 08:08 | 08:09 (clean) | 08:22 | 78 | 78 | 449 | all green | 1.0 | 19 | 0 | 63 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 22 | 29 | 0 | 51542582902 (12 min) |
| 447 | 07:24 | 07:33 | 08:22 | 08:23 (clean) | 08:32 | 59 | 59 | 449 | all green | 0.8 | 9 | 0 | 50 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 17 | 20 | 0 | 51544921893 (8 min) |
| 446 | 06:53 | 08:17 | 08:32 | 08:33 (clean) | 08:41 | 100 | 23 | - | all green | 0.8 | 84 | 1 | 14 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 17 | 37 | 0 | 51546483973 (7 min) |
| 448 | 07:25 | 08:23 | 08:41 | 08:42 (clean) | 08:49 | 51 | 26 | - | all green | 0.5 | 58 | 0 | 17 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 19 | 51 | 0 | 51547935325 (7 min) |

Landings: 13 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 47.9 min, longest 100, within 45 minutes 6 of 13
- from the latest readiness to landing: median 26.0 min, longest 78, within 45 minutes 8 of 13
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 26.0 min, longest 78, within 45 minutes 8 of 13
- overtakes: 5, most of one change 1
- PR 440: overtaken by 441: its check is almost done
- PR 440: blocked 06:52 by its thread hasn't said it is ready
- PR 440: unblocked 07:01
- PR 442: blocked 06:52 by its thread hasn't said it is ready
- PR 442: unblocked 06:53
- PR 444: overtaken by 449: it halves the Agda check that 444 waits for
- PR 443: overtaken by 449: it halves the Agda check that 444 waits for
- PR 445: overtaken by 449: it halves the Agda check that 444 waits for
- PR 447: overtaken by 449: it halves the Agda check that 444 waits for
- PR 446: blocked 07:40 by PR 443
- PR 446: unblocked 08:18
- PR 446: registered 07:40 to land after 443
- PR 446: 443 was closed 08:08
- PR 448: blocked 07:59 by its thread hasn't said that it is ready
- PR 448: unblocked 08:24
- last gate to landing: median 0.8 min, slowest 1.8; the last gate was all green 13 times
- before readiness: median 11.7 min, slowest 84
- waiting for a prerequisite: median 0.0 min, slowest 1
- waiting for the front: median 17.5 min, slowest 63
- idle before the refresh: median 1.0 min, slowest 3
- refresh run: median 7.2 min, slowest 16
- idle after the last gate: median 0.8 min, slowest 2
- ready queue: at most 6; busy 2.2 h; landings per busy hour 6.03
- runner minutes per landing (the jobs' durations): on the landing head, median 19; on superseded heads, median 20, slowest 51; of these on heads that no review and no check refers to, 43 in all
- PR 434: refreshed (clean) at 05:19, before its selection at 05:41
- PR 438: refreshed (clean) at 06:21, before its selection at 06:28

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 447 | 445 | yes | used | 4 / - / 15 / 5 | 19 / 0 / 0 | 2.8 | 8 | 4 | verified, 30 | 96 | 190 | +1.6 |
| 446 | 447 | yes | used | 3 / - / 23 / 6 | 24 / 0 / 0 | 2.5 | 7 | 4 | verified, 20 | 94 | 171 | +1.3 |

Early builds: 2 with a run to serve, 0 without one. Predicted exactly: 2 of 2, and but for documents 0. There when wanted: 2 of 2. Used: 2 of 2.
Saved, signed, by estimate: +2.9 min in all, for 8 runner minutes of early builds, 0 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (2 pairs): from +2.9 to +2.9 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 2 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 445 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 434 | 553 | 20 | 179 | 296 | 34 | 222 | 24 | - | - |
| 438 | 394 | 18 | 72 | 260 | 0 | 0 | 0 | - | - |
| 439 | 701 | 17 | 73 | 555 | 0 | 0 | 0 | - | - |
| 441 | 524 | - | - | - | - | - | - | - | - |
| 440 | 934 | - | - | - | - | - | - | - | - |
| 442 | 937 | - | - | - | - | - | - | - | - |
| 449 | 401 | 17 | 54 | 279 | 0 | 0 | 0 | - | - |
| 444 | 395 | - | - | - | - | - | - | - | - |
| 443 | 575 | 27 | 120 | 370 | 17 | 140 | 17 | - | - |
| 445 | 746 | 19 | 305 | 338 | 94 | 789 | 94 | - | - |
| 447 | 452 | 20 | 97 | 267 | 0 | 0 | 0 | - | - |
| 446 | 426 | 18 | 93 | 257 | 0 | 0 | 0 | - | - |
| 448 | 430 | - | - | - | - | - | - | - | - |

The speed factor is the ratio of the seconds that the modules in common with 445 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 434 | 05:31 | 05:42 | 11 | 1 | alone |
| 436 | 06:14 | 06:15 | 1 | 0 | alone, not in the series |
| 438 | 06:22 | 06:29 | 7 | 0 | alone |
| 439 | 06:29 | 06:42 | 13 | 1 | alone |
| 441 | 06:35 | 07:04 | 30 | 13 | - |
| 440 | 06:29 | 07:21 | 52 | 38 | - |
| 442 | 06:40 | 07:39 | 59 | 48 | - |
| 449 | 07:30 | 07:48 | 18 | 11 | - |
| 444 | 06:45 | 07:57 | 71 | 60 | - |
| 443 | 06:41 | 08:08 | 87 | 70 | - |
| 445 | 06:46 | 08:22 | 97 | 78 | - |
| 447 | 07:24 | 08:32 | 68 | 59 | - |
| 446 | 06:53 | 08:41 | 108 | 100 | - |
| 448 | 07:25 | 08:49 | 84 | 51 | - |

- Every landing (14), from opening to landing: median 55.6 min, longest 108
- Every landing (14), from the first readiness to landing: median 43.2 min, longest 100, within 45 minutes 7 of 14
- The series (13), from opening to landing: median 59.2 min, longest 108
- The series (13), from the first readiness to landing: median 47.9 min, longest 100, within 45 minutes 6 of 13

Reading it:

- **Seven of thirteen missed the 45 minutes, and the cause was the queue itself.** Seven changes became ready between 06:43 and 07:05. They are tested one after another, each on the `main` that holds the one before, so the last had to wait for all the others. Waiting for the front was 17.5 minutes at the median and 63 at most; in the round before it was 2.4. Compiling was not the cause: no landing but V29 (445) compiled more than 34 modules in its last run.
- **The Agda check had become the slowest test in the queue.** It took 7 minutes at 04:51, 8 at 06:54, 11 at 07:05 and 15 on the heads of CA8 and CA9A that landed. Those two held the front for 35 minutes. Each new step added modules or clients to one script, which ran most of its parts on one machine. PR 449 gives each of the five parts a machine of its own: 6 minutes for the same commands, on CA9C and CAF1. From then on six changes landed in 61 minutes.
- **449 overtook four ready changes on purpose** and held each back by 9 minutes. It took about 9 minutes off each of the two Agda changes behind it, so the four Lean and Agda changes that waited gained little; the gain is for later rounds.
- **REP3 shows 100 minutes from its first readiness and 23 from its last.** It conflicted with REP2 in four lists that both extend. The integrator joined them, as `doc/STREAMS.md` provides, while REP2 was being tested, and Codex reviewed the joined head.
- **A merge without a conflict can still be wrong in a generated list.** In that merge git put REP3's lines before REP2's in `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean`, and reported nothing, as `.gitattributes` asks it to for these two files (the lines of both sides, in any order); the lists are sorted, so the tool must write them again. `lake exe inventory --write` repaired both. It takes seconds, so it was then run ahead of time on the merges with V29 and M13 also, which were right.
- **Early builds: 2 of 2 used, predicted exactly.** None served a run "but for documents" (PR 439), since no document landed between a change and its early build. The rule waits for its first live use.
- **One Agda change was tested again though `main` had changed in Lean only** (448, 7 minutes; the other four followed an Agda landing or a change to the check itself).

For the next design round, as a question and not a proposal: could an Agda change whose check passed on the same `agda/`, the same workflow and the same policy land without a second run? It would have saved 7 minutes here. It uses an old verdict for a new tree, which no rule allows today, so it is Tim's to decide. A second question is the queue's own limit. With seven changes ready at once and 9 to 10 minutes for each, the last waits an hour, whatever the build costs; testing two at a time (pairs, `doc/CHECKS.md` CQ1) was refused here, since the Lean changes extend the same generated lists and touch audit code, and a Lean and an Agda change share no build.

### 3.17 The round of PRs 452 and 453 (24 December, morning), from the API

`scripts/merge-log.py 451 454 456 458 455 457 460 463 461 462 471 467 459 468 469 464 470 472 465 466`. The Lean stream: 464, 465, 457 and 466 are REP4 to REP7, 469, 462 and 460 M14 to M16, 459 V30 and 472 I24. The Cubical Agda stream: 456, 467, 470, 455, 461, 463 and 458 are CA10A to CA10G, and 468 is CAF2. 451 and 454 are documents, and 471 is the integrator's change to the Agda check. 452 and 453 are the plans, which Tim merged.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 451 | 08:59 | 09:00 | 09:00 | - (none) | 09:01 | 1 | 1 | - | review | 0.8 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 51550804339 (1 min) |
| 454 | 09:24 | 09:25 | 09:25 | - (none) | 09:26 | 0 | 0 | - | review | 0.4 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 51555089492 (1 min) |
| 456 | 09:51 | 09:58 | 09:58 | - (none) | 10:00 | 2 | 2 | - | all green | 1.7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 19 | 0 | 0 | 51559558397 (7 min) |
| 458 | 09:53 | 10:00 | 10:00 | 10:02 (clean) | 10:09 | 8 | 8 | - | all green | 0.4 | 8 | 0 | 0 | 0 | 2 | 0 | 0 | 6 | 0 | 0 | 0 | 19 | 20 | 0 | 51561322946 (6 min) |
| 455 | 09:49 | 10:01 | 10:09 | 10:10 (clean) | 10:20 | 19 | 19 | - | all green | 2.0 | 12 | 0 | 8 | 0 | 1 | 0 | 0 | 8 | 0 | 2 | 0 | 22 | 38 | 0 | 51562695610 (8 min) |
| 457 | 09:51 | 10:04 | 10:20 | 10:21 (clean) | 10:30 | 26 | 26 | - | all green | 1.0 | 13 | 0 | 16 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 18 | 23 | 0 | 51564651551 (8 min) |
| 460 | 09:57 | 10:06 | 10:30 | 10:32 (clean) | 10:46 | 40 | 40 | - | all green | 4.2 | 9 | 0 | 24 | 0 | 2 | 0 | 0 | 9 | 0 | 4 | 0 | 20 | 20 | 0 | 51566415152 (9 min) |
| 463 | 10:00 | 10:06 | 10:46 | 10:47 (clean) | 10:55 | 49 | 49 | - | all green | 0.7 | 6 | 0 | 39 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 18 | 19 | 0 | 51568884329 (7 min) |
| 461 | 09:59 | 10:07 | 10:55 | 10:57 (clean) | 11:07 | 60 | 60 | - | all green | 0.7 | 7 | 0 | 49 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 23 | 21 | 0 | 51570414257 (9 min) |
| 462 | 10:00 | 10:09 | 11:07 | 11:09 (regenerated) | 11:18 | 69 | 69 | - | all green | 0.5 | 9 | 0 | 58 | 0 | 2 | 0 | 0 | 9 | 0 | 0 | 0 | 19 | 18 | 0 | 51572337158 (9 min) |
| 471 | 11:04 | 11:10 | 11:18 | 11:19 (clean) | 11:27 | 17 | 17 | - | all green | 0.4 | 6 | 0 | 8 | 0 | 2 | 0 | 0 | 7 | 0 | 0 | 0 | 22 | 18 | 0 | 51574096427 (7 min) |
| 467 | 10:06 | 10:13 | 11:27 | 11:28 (clean) | 11:37 | 84 | 84 | 471 | all green | 0.5 | 7 | 0 | 74 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 21 | 21 | 0 | 51575455589 (8 min) |
| 459 | 09:55 | 10:13 | 11:37 | 11:38 (clean) | 11:48 | 94 | 94 | 471 | all green | 0.7 | 19 | 0 | 84 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 19 | 43 | 0 | 51577090113 (9 min) |
| 468 | 10:13 | 10:26 | 11:48 | 11:49 (clean) | 11:57 | 91 | 91 | 471 | all green | 0.7 | 13 | 0 | 82 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 41 | 0 | 51578818381 (7 min) |
| 469 | 10:30 | 10:40 | 11:57 | 11:58 (regenerated) | 12:08 | 89 | 89 | 471 | all green | 0.7 | 9 | 0 | 77 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 20 | 19 | 0 | 51580179950 (10 min) |
| 464 | 10:01 | 10:40 | 12:08 | 12:15 (clean) | 12:23 | 134 | 103 | 471 | all green | 0.5 | 39 | 0 | 88 | 0 | 7 | 0 | 0 | 7 | 0 | 0 | 0 | 18 | 38 | 0 | 51583029223 (7 min) |
| 470 | 10:52 | 10:58 | 12:23 | 12:24 (clean) | 12:33 | 94 | 94 | 471 | all green | 0.8 | 6 | 0 | 85 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 20 | 0 | 51584446988 (8 min) |
| 472 | 11:05 | 11:14 | 12:33 | 12:34 (clean) | 12:45 | 91 | 91 | - | all green | 0.6 | 9 | 0 | 79 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 20 | 18 | 0 | 51586046113 (10 min) |
| 465 | 10:05 | 12:33 | 12:45 | 12:46 (clean) | 12:54 | 160 | 21 | - | all green | 0.5 | 148 | 0 | 11 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 19 | 39 | 0 | 51587920924 (8 min) |
| 466 | 10:06 | 12:55 | 12:55 | 12:56 (clean) | 13:07 | 169 | 12 | - | all green | 0.7 | 169 | 0 | 0 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 20 | 45 | 0 | 51589572671 (10 min) |

Landings: 20 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 64.3 min, longest 169, within 45 minutes 8 of 20
- from the latest readiness to landing: median 44.4 min, longest 103, within 45 minutes 10 of 20
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 44.4 min, longest 103, within 45 minutes 10 of 20
- overtakes: 6, most of one change 1
- PR 455: blocked 10:01 by its thread hasn't said that it is ready
- PR 455: unblocked 10:02
- PR 457: blocked 10:06 by its thread hasn't said that it is ready
- PR 457: unblocked 10:08
- PR 471: blocked 11:12 by not ready yet: its thread's word, or lists that the integrator joins first
- PR 471: unblocked 11:18
- PR 467: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 459: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 459: blocked 10:15 by its thread hasn't said that it is ready
- PR 459: unblocked 10:16
- PR 468: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 468: blocked 10:26 by its thread hasn't said that it is ready
- PR 468: unblocked 10:31
- PR 469: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 469: blocked 10:42 by not ready yet: its thread's word, or lists that the integrator joins first
- PR 469: unblocked 10:43
- PR 464: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 464: blocked 10:41 by its thread hasn't said that it is ready
- PR 464: unblocked 10:43
- PR 470: overtaken by 471: it shortens the Agda check that 467, 468 and 470 wait for
- PR 472: blocked 11:18 by not ready yet: its thread's word, or lists that the integrator joins first
- PR 472: unblocked 12:24
- PR 465: blocked 10:31 by its thread hasn't said that it is ready
- PR 465: blocked 10:42 by not ready yet: its thread's word, or lists that the integrator joins first
- PR 465: unblocked 12:35
- PR 466: blocked 10:20 by its thread hasn't said that it is ready
- PR 466: blocked 10:31 by a conflict with main
- PR 466: blocked 10:31 by its thread hasn't said that it is ready
- PR 466: blocked 10:42 by not ready yet: its thread's word, or lists that the integrator joins first
- PR 466: unblocked 10:22
- PR 466: unblocked 12:55
- last gate to landing: median 0.7 min, slowest 4.2; the last gate was all green 18 times, review 2 times
- before readiness: median 8.9 min, slowest 169
- waiting for the front: median 31.8 min, slowest 88
- idle before the refresh: median 1.3 min, slowest 7
- refresh run: median 8.0 min, slowest 10
- idle after the last gate: median 0.6 min, slowest 4
- ready queue: at most 9; busy 3.1 h; landings per busy hour 6.36
- runner minutes per landing (the jobs' durations): on the landing head, median 19; on superseded heads, median 20, slowest 45; of these on heads that no review and no check refers to, 0 in all

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 460 | 457 | yes | used | 3 / - / 36 / 3 | 17 / 0 / 0 | 3.8 | 9 | 3 | verified, 20 | 100 | 145 | +0.8 |
| 464 | 469 | yes | used | 3 / - / 11 / 10 | 17 / 0 / 0 | 2.3 | 7 | 4 | verified, 20 | 61 | 140 | +1.3 |
| 465 | 472 | yes | used | 5 / - / 6 / 18 | 21 / 0 / 0 | 2.4 | 8 | 4 | verified, 18 | 77 | 174 | +1.6 |

Early builds: 3 with a run to serve, 0 without one. Predicted exactly: 3 of 3, and but for documents 0. There when wanted: 3 of 3. Used: 3 of 3.
Saved, signed, by estimate: +3.7 min in all, for 11 runner minutes of early builds, 0 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (3 pairs): from +3.7 to +3.7 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 3 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 472 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 451 | 46 | - | - | - | - | - | - | - | - |
| 454 | 48 | - | - | - | - | - | - | - | - |
| 456 | 419 | - | - | - | - | - | - | - | - |
| 458 | 387 | - | - | - | - | - | - | - | - |
| 455 | 506 | - | - | - | - | - | - | - | - |
| 457 | 470 | 23 | 68 | 320 | 0 | 0 | 0 | - | - |
| 460 | 557 | 28 | 100 | 301 | 0 | 0 | 0 | - | - |
| 463 | 443 | - | - | - | - | - | - | - | - |
| 461 | 534 | - | - | - | - | - | - | - | - |
| 462 | 513 | 27 | 176 | 250 | 17 | 199 | 17 | - | - |
| 471 | 411 | - | - | - | - | - | - | - | - |
| 467 | 506 | - | - | - | - | - | - | - | - |
| 459 | 539 | 34 | 144 | 292 | 18 | 176 | 17 | - | - |
| 468 | 413 | - | - | - | - | - | - | - | - |
| 469 | 582 | 33 | 147 | 336 | 17 | 171 | 17 | - | - |
| 464 | 438 | 15 | 61 | 284 | 0 | 0 | 0 | - | - |
| 470 | 462 | - | - | - | - | - | - | - | - |
| 472 | 602 | 20 | 183 | 336 | 21 | 224 | 21 | - | - |
| 465 | 485 | 30 | 77 | 310 | 0 | 0 | 0 | - | - |
| 466 | 599 | 18 | 184 | 341 | 21 | 230 | 21 | - | - |

The speed factor is the ratio of the seconds that the modules in common with 472 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 451 | 08:59 | 09:01 | 2 | 1 | alone |
| 453 | 09:20 | 09:23 | 3 | 0 | conflict, alone, not in the series |
| 454 | 09:24 | 09:26 | 2 | 0 | alone |
| 456 | 09:51 | 10:00 | 9 | 2 | alone |
| 458 | 09:53 | 10:09 | 16 | 8 | - |
| 455 | 09:49 | 10:20 | 32 | 19 | - |
| 457 | 09:51 | 10:30 | 39 | 26 | - |
| 460 | 09:57 | 10:46 | 49 | 40 | - |
| 463 | 10:00 | 10:55 | 56 | 49 | - |
| 461 | 09:59 | 11:07 | 67 | 60 | - |
| 462 | 10:00 | 11:18 | 78 | 69 | - |
| 471 | 11:04 | 11:27 | 23 | 17 | - |
| 467 | 10:06 | 11:37 | 91 | 84 | - |
| 459 | 09:55 | 11:48 | 113 | 94 | - |
| 468 | 10:13 | 11:57 | 104 | 91 | - |
| 469 | 10:30 | 12:08 | 98 | 89 | - |
| 464 | 10:01 | 12:23 | 142 | 134 | conflict |
| 470 | 10:52 | 12:33 | 100 | 94 | - |
| 472 | 11:05 | 12:45 | 99 | 91 | - |
| 465 | 10:05 | 12:54 | 169 | 160 | conflict |
| 466 | 10:06 | 13:07 | 181 | 169 | alone |

- Every landing (21), from opening to landing: median 67.2 min, longest 181
- Every landing (21), from the first readiness to landing: median 59.8 min, longest 169, within 45 minutes 9 of 21
- The series (20), from opening to landing: median 72.6 min, longest 181
- The series (20), from the first readiness to landing: median 64.3 min, longest 169, within 45 minutes 8 of 20

Reading it:

- **All seventeen packages landed within 3 h 45 min of the plans, and twelve of twenty landings missed the 45 minutes, for the reason 3.16 gives: the queue.** The packages could all be written at once, and sixteen were first ready between 09:58 and 10:58. The queue tests one change at a time. It was busy for three hours at 9 to 10 minutes a landing, of which the checks took 8. Waiting for the front was 32 minutes at the median and 88 at most. Compiling was not the cause: no landing's last run compiled more than 21 modules.
- **REP5 and REP7 show 160 and 169 minutes from the first readiness, 21 and 12 from the last.** Each of the four REP packages adds a client to the same lists (`Audit/Library.lean`, `CleapTests.lean`, `Cleap/Bridge/E3CompanyV5.lean`, `E3CompanyV7.lean`), so the integrator joined them one after another. REP5 waited for REP4 to land. REP7 was joined with REP5's branch while REP5 was being tested, so that its checks and its review ran meanwhile; that saved the wait of one more round. I24 was held back for a join too, and a trial merge showed at 12:24 that it needed none; the trial takes seconds and belongs at readiness.
- **The Agda check's first part grows with every study.** On the landing heads `modules` took 356 to 500 seconds before PR 471, which made it run its groups of clients at the same time, 382 on PR 471, and 387 to 460 on the three after it, which add studies of their own; `routes`, the next, took 236 to 367. What is left is the sources, which one machine checks one after another. An Agda run now takes 7.5 minutes at the median of the eight, so the queue's estimate for one (`AGDA_MIN` in `scripts/integrate.py`, 2 minutes since 23 December) is corrected with this section.
- **An old verdict would have saved one run of seventeen.** The files before and after each refresh were compared. For every Agda change `agda/` had moved since its last test, and for every Lean change but one the Lean files had, so these needed their second run. Only REP6 (457) was tested again on the same Lean files: its head `aa1d6e84f3` passed, then `main` moved in `agda/` and documents only, and run 51564651551 took 8 minutes for head `815bb5de81` with no module compiled (Lean 4.36.0, the same workflow, the same policy). With PR 448 in 3.16 these are the two examples so far. Landing on an older verdict remains declined.
- **Early builds: 3 of 3 used, predicted exactly.** None served a run "but for documents" (PR 439).
- **Two slips of the integrator.** The queue was once restarted without the change at its front (460), which cost it about 3 minutes. Later it was asked to let CA10C pass REP4 a second time, which its rule refuses; it stopped, and about 7 minutes went by before it was started again (464's idle time).

For the next design round, as a question: **may the queue test one Lean and one Agda change together?** The two streams were nine and eight changes here, and apart from documents they touch separate files, and they need separate suites on separate machines. A test of the tree that holds both would take as long as the slower suite, about as long as one change takes now. If it is green, both land on exactly the tree that was tested, so no verdict is used for another tree; if it is red, they are tested apart. At the best it would halve the wait for the front in a round like this one. The pairs that the queue can judge today are two Lean changes (B1 and B2 of `scripts/integrate.py`), so this needs a rule of its own and Tim's word.

### 3.18 The rounds of PRs 475 to 527 (24 December, afternoon and night), from the API

`scripts/merge-log.py 474 479 483 482 480 485 486 488 487 484 504 491 489 490 493 495 496 492 498 499 500 497 503 524 505 506 508 509 511 510 516 515 518 519 520 517 507 521 523 494 513 514 528 522 529 531 512 530 534 533 535 536 537 540 538 541 542 545 544 548 549 547 552 525 532 550 539 543 546`. 61 packages and eight other changes. The plans were 475 to 478, 501 and 502, and 526 and 527, which Tim merged, as he did 481, 554 to 556, 559, 562 and 564. The integrator's own changes are 479, 504, 530 and 541. 474 is the joint Agda step of the round before, 524 a repair of the checker that Tim asked for, 528 and 550 are the first shared Agda changes of CA11J. The script's lines on when a change was held and released are left out here, and overtakes with one reason are put in one line.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 474 | 13:17 | 13:25 | 13:25 | 13:27 (clean) | 13:34 | 8 | 8 | - | all green | 0.5 | 8 | 0 | 0 | 0 | 1 | 0 | 0 | 6 | 0 | 0 | 0 | 19 | 21 | 0 | 51594631013 (6 min) |
| 479 | 14:59 | 15:07 | 15:07 | - (none) | 15:08 | 1 | 1 | - | all green | 1.1 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 49 | 0 | 0 | 51609991733 (8 min) |
| 483 | 15:16 | 15:24 | 15:24 | 15:26 (clean) | 15:35 | 11 | 11 | - | all green | 0.9 | 9 | 0 | 0 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 18 | 19 | 0 | 51614560316 (9 min) |
| 482 | 15:15 | 15:25 | 15:35 | 15:37 (clean) | 15:47 | 22 | 22 | - | all green | 0.8 | 10 | 0 | 10 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 19 | 21 | 0 | 51616447609 (9 min) |
| 480 | 15:06 | 15:25 | 15:47 | 15:49 (clean) | 15:57 | 32 | 32 | - | all green | 0.8 | 20 | 0 | 22 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 30 | 47 | 18 | 51618448639 (7 min) |
| 485 | 15:22 | 15:28 | 15:57 | 16:00 (clean) | 16:08 | 40 | 40 | - | all green | 1.1 | 6 | 0 | 29 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 29 | 31 | 0 | 51620133526 (7 min) |
| 486 | 15:27 | 15:34 | 16:08 | 16:10 (clean) | 16:18 | 44 | 44 | - | all green | 0.6 | 7 | 0 | 34 | 0 | 3 | 0 | 0 | 7 | 0 | 1 | 0 | 31 | 31 | 0 | 51621964735 (7 min) |
| 488 | 15:28 | 15:35 | 16:18 | 16:20 (clean) | 16:28 | 53 | 53 | - | all green | 1.0 | 7 | 0 | 43 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 32 | 62 | 30 | 51623616575 (7 min) |
| 487 | 15:27 | 15:37 | 16:28 | 16:30 (clean) | 16:48 | 70 | 70 | - | all green | 1.1 | 10 | 0 | 50 | 0 | 2 | 0 | 0 | 17 | 0 | 1 | 0 | 16 | 58 | 0 | 51626838144 (7 min) |
| 484 | 15:21 | 15:42 | 16:48 | 16:50 (clean) | 16:59 | 78 | 78 | - | all green | 1.1 | 20 | 0 | 66 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 18 | 53 | 0 | 51628525475 (8 min) |
| 504 | 16:43 | 16:50 | 16:59 | 17:01 (clean) | 17:08 | 18 | 18 | - | all green | 0.8 | 7 | 0 | 9 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 48 | 50 | 0 | 51630213126 (7 min) |
| 491 | 15:36 | 15:42 | 17:08 | 17:11 (clean) | 17:19 | 97 | 97 | 504 | all green | 0.8 | 6 | 0 | 86 | 0 | 3 | 0 | 0 | 7 | 0 | 1 | 0 | 31 | 28 | 0 | 51631871850 (7 min) |
| 489 | 15:33 | 15:43 | 17:19 | 17:21 (regenerated) | 17:30 | 107 | 107 | - | all green | 0.9 | 10 | 0 | 96 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 20 | 0 | 51633473325 (8 min) |
| 490 | 15:35 | 15:48 | 17:30 | 17:32 (clean) | 17:39 | 111 | 111 | - | all green | 0.6 | 13 | 0 | 102 | 0 | 2 | 0 | 0 | 6 | 0 | 1 | 0 | 18 | 24 | 0 | 51635187885 (6 min) |
| 493 | 15:42 | 15:49 | 17:39 | 17:41 (clean) | 17:49 | 120 | 120 | - | all green | 0.8 | 7 | 0 | 110 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 31 | 31 | 0 | 51636626818 (7 min) |
| 495 | 15:45 | 15:52 | 17:49 | 17:51 (clean) | 17:57 | 125 | 125 | - | all green | 0.6 | 7 | 0 | 117 | 0 | 2 | 0 | 0 | 6 | 0 | 1 | 0 | 31 | 32 | 0 | 51638131919 (6 min) |
| 496 | 15:49 | 15:55 | 17:57 | 17:59 (clean) | 18:07 | 132 | 132 | - | all green | 1.0 | 6 | 0 | 122 | 0 | 2 | 0 | 0 | 6 | 0 | 1 | 0 | 30 | 28 | 0 | 51639427457 (6 min) |
| 492 | 15:39 | 16:07 | 18:07 | 18:09 (clean) | 18:19 | 132 | 132 | - | all green | 1.2 | 28 | 92 | 28 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 20 | 43 | 18 | 51640922489 (9 min) |
| 498 | 16:03 | 16:14 | 18:19 | 18:21 (clean) | 18:28 | 134 | 134 | - | all green | 0.7 | 11 | 0 | 125 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 30 | 59 | 30 | 51642828541 (7 min) |
| 499 | 16:22 | 16:31 | 18:28 | 18:30 (clean) | 18:38 | 127 | 127 | - | all green | 0.6 | 9 | 0 | 117 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 19 | 0 | 51644259746 (7 min) |
| 500 | 16:25 | 16:32 | 18:38 | 18:40 (clean) | 18:49 | 137 | 137 | - | all green | 0.9 | 6 | 0 | 126 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 31 | 30 | 0 | 51645828215 (7 min) |
| 497 | 16:01 | 16:41 | 18:49 | 18:51 (clean) | 19:11 | 149 | 149 | - | all green | 1.2 | 41 | 0 | 127 | 0 | 2 | 0 | 0 | 19 | 0 | 1 | 0 | 19 | 108 | 24 | 51649217638 (7 min) |
| 503 | 16:37 | 16:44 | 19:11 | 19:13 (clean) | 19:21 | 157 | 157 | - | all green | 0.9 | 7 | 0 | 147 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 32 | 29 | 0 | 51650722320 (7 min) |
| 524 | 17:51 | 18:09 | 19:21 | 19:23 (clean) | 19:36 | 87 | 87 | - | all green | 0.8 | 18 | 72 | 0 | 0 | 2 | 0 | 0 | 12 | 0 | 1 | 0 | 24 | 29 | 0 | 51652208968 (12 min) |
| 505 | 16:52 | 16:59 | 19:36 | 19:38 (clean) | 19:46 | 167 | 167 | 524 | all green | 0.5 | 7 | 0 | 157 | 0 | 2 | 0 | 0 | 8 | 0 | 0 | 0 | 31 | 33 | 0 | 51654365768 (8 min) |
| 506 | 16:57 | 17:07 | 19:46 | 19:47 (clean) | 20:05 | 178 | 178 | 524 | all green | 0.5 | 10 | 0 | 159 | 0 | 2 | 0 | 0 | 17 | 0 | 0 | 0 | 28 | 20 | 0 | 51655786824 (17 min) |
| 508 | 17:04 | 17:10 | 20:05 | 20:07 (clean) | 20:16 | 186 | 186 | 524 | all green | 0.9 | 6 | 0 | 175 | 0 | 3 | 0 | 0 | 8 | 0 | 1 | 0 | 31 | 30 | 0 | 51658672742 (8 min) |
| 509 | 17:06 | 17:12 | 20:16 | 20:18 (clean) | 20:26 | 195 | 195 | 524 | all green | 0.5 | 6 | 0 | 184 | 0 | 2 | 0 | 0 | 8 | 0 | 0 | 0 | 34 | 27 | 0 | 51660257318 (8 min) |
| 511 | 17:07 | 17:14 | 20:26 | 20:29 (clean) | 20:37 | 202 | 202 | 524 | all green | 0.4 | 7 | 0 | 192 | 0 | 3 | 0 | 0 | 7 | 0 | 0 | 0 | 32 | 31 | 0 | 51661814493 (7 min) |
| 510 | 17:07 | 17:15 | 20:37 | 20:39 (clean) | 20:52 | 218 | 218 | 524 | all green | 2.3 | 8 | 0 | 202 | 0 | 2 | 0 | 8 | 3 | 0 | 2 | 0 | 20 | 18 | 0 | 51663254257 (3 min) |
| 516 | 17:17 | 17:24 | 20:52 | 20:56 (clean) | 21:04 | 220 | 220 | 524 | all green | 0.8 | 6 | 0 | 209 | 0 | 4 | 0 | 0 | 6 | 0 | 1 | 0 | 31 | 28 | 0 | 51665651822 (6 min) |
| 515 | 17:17 | 17:25 | 21:04 | 21:07 (clean) | 21:16 | 231 | 231 | 524 | all green | 1.2 | 8 | 0 | 219 | 0 | 4 | 0 | 0 | 7 | 0 | 1 | 0 | 31 | 31 | 0 | 51667200019 (7 min) |
| 518 | 17:22 | 17:31 | 21:16 | 21:19 (regenerated) | 21:29 | 238 | 238 | 524 | all green | 1.1 | 9 | 0 | 225 | 0 | 4 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 20 | 0 | 51668934174 (8 min) |
| 519 | 17:24 | 17:32 | 21:29 | 21:30 (clean) | 21:38 | 246 | 246 | 524 | all green | 0.5 | 7 | 0 | 237 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 32 | 33 | 0 | 51670449953 (7 min) |
| 520 | 17:28 | 17:36 | 21:38 | 21:39 (clean) | 21:48 | 252 | 252 | 524 | all green | 0.5 | 8 | 0 | 242 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 32 | 34 | 0 | 51671717034 (8 min) |
| 517 | 17:18 | 17:36 | 21:48 | 21:50 (regenerated) | 21:59 | 263 | 263 | 524 | all green | 1.1 | 18 | 0 | 252 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 21 | 42 | 0 | 51673125049 (8 min) |
| 507 | 17:00 | 17:40 | 21:59 | 22:00 (clean) | 22:08 | 268 | 268 | 524 | all green | 0.6 | 40 | 0 | 259 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 96 | 0 | 51674574618 (7 min) |
| 521 | 17:28 | 17:48 | 22:08 | 22:10 (regenerated) | 22:18 | 271 | 271 | 524 | all green | 1.1 | 20 | 0 | 260 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 42 | 0 | 51675890276 (8 min) |
| 523 | 17:44 | 17:51 | 22:18 | 22:20 (clean) | 22:29 | 278 | 278 | 524 | all green | 1.1 | 7 | 0 | 268 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 31 | 29 | 0 | 51677293824 (8 min) |
| 494 | 15:43 | 18:21 | 22:29 | 22:30 (regenerated) | 22:40 | 406 | 259 | - | all green | 0.8 | 159 | 0 | 248 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 43 | 0 | 51678729250 (9 min) |
| 513 | 17:14 | 18:58 | 22:41 | 22:42 (regenerated) | 22:52 | 330 | 234 | - | all green | 0.6 | 104 | 223 | 0 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 42 | 0 | 51680267872 (9 min) |
| 514 | 17:15 | 18:59 | 22:53 | 22:53 (clean) | 23:02 | 338 | 242 | - | all green | 1.1 | 104 | 234 | 0 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 41 | 0 | 51681807513 (7 min) |
| 528 | 19:25 | 23:02 | 23:02 | 23:04 (clean) | 23:14 | 221 | 12 | - | all green | 1.3 | 217 | 0 | 0 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 35 | 61 | 0 | 51683198124 (8 min) |
| 522 | 17:35 | 18:59 | 23:14 | 23:15 (clean) | 23:26 | 342 | 267 | 528 | all green | 0.8 | 84 | 243 | 11 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 42 | 0 | 51684742164 (9 min) |
| 529 | 19:37 | 19:44 | 23:26 | 23:27 (clean) | 23:41 | 237 | 237 | 528 | all green | 0.6 | 8 | 0 | 221 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 29 | 93 | 0 | 51687206073 (6 min) |
| 531 | 19:48 | 19:55 | 23:41 | 23:42 (clean) | 23:55 | 239 | 239 | 528 | all green | 0.7 | 7 | 0 | 226 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 33 | 66 | 0 | 51688783810 (7 min) |
| 512 | 17:10 | 19:55 | 23:55 | 23:56 (clean) | 00:06 | 405 | 250 | 528 | all green | 1.1 | 165 | 0 | 239 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 40 | 0 | 51689915736 (9 min) |
| 530 | 19:48 | 19:55 | 00:06 | 00:07 (clean) | 00:17 | 262 | 262 | 528 | all green | 0.7 | 7 | 0 | 250 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 58 | 50 | 0 | 51691393387 (9 min) |
| 534 | 19:51 | 19:57 | 00:17 | 00:18 (clean) | 00:26 | 269 | 269 | 528 | all green | 0.8 | 6 | 0 | 260 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 33 | 29 | 0 | 51692854098 (7 min) |
| 533 | 19:51 | 19:58 | 00:26 | 00:27 (clean) | 00:36 | 277 | 277 | 528 | all green | 0.5 | 8 | 0 | 268 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 31 | 33 | 0 | 51693949792 (8 min) |
| 535 | 19:52 | 20:00 | 00:36 | 00:37 (regenerated) | 00:47 | 287 | 287 | 528 | all green | 1.1 | 8 | 0 | 276 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 20 | 20 | 0 | 51695245348 (9 min) |
| 536 | 19:54 | 20:02 | 00:47 | 00:48 (clean) | 00:57 | 295 | 295 | 528 | all green | 0.8 | 8 | 0 | 285 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 32 | 31 | 0 | 51696660403 (8 min) |
| 537 | 19:57 | 20:04 | 00:57 | 00:58 (clean) | 01:06 | 302 | 302 | 528 | all green | 0.8 | 7 | 0 | 293 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 33 | 32 | 0 | 51697935242 (8 min) |
| 540 | 19:57 | 20:05 | 01:06 | 01:07 (regenerated) | 01:16 | 311 | 311 | 528 | all green | 1.0 | 8 | 0 | 301 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 19 | 21 | 0 | 51699167880 (8 min) |
| 538 | 19:57 | 20:06 | 01:16 | 01:17 (regenerated) | 01:26 | 320 | 320 | 528 | all green | 0.6 | 9 | 0 | 309 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 40 | 20 | 51700448041 (9 min) |
| 541 | 20:02 | 20:09 | 01:26 | 01:27 (clean) | 01:35 | 326 | 326 | 528 | all green | 0.5 | 7 | 0 | 317 | 0 | 1 | 0 | 0 | 8 | 0 | 0 | 0 | 51 | 51 | 0 | 51701770120 (8 min) |
| 542 | 20:18 | 20:26 | 01:35 | 01:36 (clean) | 01:46 | 320 | 320 | 528 | all green | 1.4 | 8 | 0 | 310 | 0 | 1 | 0 | 7 | 1 | 0 | 1 | 0 | 31 | 33 | 0 | 51702944378 (1 min) |
| 545 | 20:32 | 20:38 | 01:46 | 01:47 (clean) | 01:54 | 317 | 317 | 528 | all green | 0.6 | 6 | 0 | 308 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 19 | 0 | 51704252435 (7 min) |
| 544 | 20:31 | 20:40 | 01:54 | 01:55 (regenerated) | 02:05 | 325 | 325 | 528 | all green | 0.7 | 9 | 0 | 314 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 22 | 0 | 51705331041 (9 min) |
| 548 | 20:34 | 20:42 | 02:05 | 02:06 (clean) | 02:15 | 333 | 333 | 528 | all green | 1.1 | 7 | 0 | 323 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 32 | 33 | 0 | 51706684463 (8 min) |
| 549 | 20:38 | 20:49 | 02:15 | 02:16 (clean) | 02:25 | 336 | 336 | 528 | all green | 0.8 | 10 | 0 | 326 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 34 | 63 | 0 | 51707952826 (8 min) |
| 547 | 20:33 | 20:55 | 02:25 | 02:25 (clean) | 02:34 | 338 | 338 | 528 | all green | 0.7 | 22 | 0 | 329 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 35 | 64 | 0 | 51709202436 (8 min) |
| 552 | 20:47 | 21:06 | 02:34 | 02:34 (regenerated) | 02:44 | 337 | 337 | 528 | all green | 0.9 | 20 | 0 | 327 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 22 | 0 | 51710373171 (8 min) |
| 525 | 18:42 | 22:15 | 02:44 | 02:44 (clean) | 02:52 | 477 | 277 | - | all green | 1.0 | 213 | 71 | 197 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 63 | 0 | 51711587244 (7 min) |
| 532 | 19:50 | 20:25 | 02:52 | 02:57 (clean) | 03:05 | 426 | 399 | - | all green | 0.6 | 36 | 386 | 0 | 0 | 5 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 43 | 0 | 51713154313 (7 min) |
| 550 | 20:43 | 23:26 | 03:05 | 03:05 (clean) | 03:26 | 396 | 240 | - | all green | 1.2 | 163 | 0 | 219 | 0 | 1 | 0 | 0 | 20 | 0 | 1 | 0 | 34 | 164 | 0 | 51715631062 (9 min) |
| 539 | 19:57 | 20:26 | 03:26 | 03:27 (clean) | 03:36 | 450 | 429 | - | all green | 1.1 | 29 | 402 | 18 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 63 | 0 | 51717054740 (7 min) |
| 543 | 20:19 | 20:50 | 03:36 | 03:37 (clean) | 03:44 | 428 | 415 | - | all green | 0.6 | 31 | 406 | 0 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 101 | 0 | 51718269869 (7 min) |
| 546 | 20:33 | 22:51 | 03:45 | 03:45 (clean) | 03:54 | 303 | 303 | - | all green | 1.0 | 138 | 290 | 3 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 63 | 20 | 51719347815 (8 min) |

Landings: 69 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 238.0 min, longest 477, within 45 minutes 8 of 69
- from the latest readiness to landing: median 236.7 min, longest 429, within 45 minutes 9 of 69
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 185.8 min, longest 338, within 45 minutes 18 of 69
- overtakes: 36, most of one change 1
- overtaken by 504 (491): it takes two minutes off every later Lean landing
- overtaken by 524 (505, 506, 508, 509, 511, 510, 516, 515, 518, 519, 520, 517, 507, 521, 523): it repairs a gap in a refusal of the checker, which Tim asked for today
- overtaken by 528 (522, 529, 531, 512, 530, 534, 533, 535, 536, 537, 540, 538, 541, 542, 545, 544, 548, 549, 547, 552): four more shared Agda changes build on it, and later Agda changes are better tested on it
- last gate to landing: median 0.8 min, slowest 2.3; the last gate was all green 69 times
- before readiness: median 8.5 min, slowest 217
- waiting for a prerequisite: median 0.0 min, slowest 406
- waiting for the front: median 174.6 min, slowest 329
- idle before the refresh: median 1.6 min, slowest 5
- refresh run queued: median 0.0 min, slowest 8
- refresh run: median 7.6 min, slowest 20
- idle after the last gate: median 0.8 min, slowest 2
- ready queue: at most 34; busy 12.6 h; landings per busy hour 5.46
- runner minutes per landing (the jobs' durations): on the landing head, median 29; on superseded heads, median 33, slowest 164; of these on heads that no review and no check refers to, 161 in all
- PR 487: 3 refreshes after selection (main moved during integration)
- PR 497: 3 refreshes after selection (main moved during integration)
- PR 529: 3 refreshes after selection (main moved during integration)
- PR 531: 2 refreshes after selection (main moved during integration)
- PR 550: 3 refreshes after selection (main moved during integration)

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 482 | 483 | yes | used | 5 / - / 12 / 19 | 17 / 0 / 0 | 3.0 | 9 | 4 | verified, 19 | 89 | 197 | +1.8 |
| 484 | 487 | yes | used | 6 / - / 8 / 16 | 0 / 0 / 0 | 2.3 | 8 | 2 | verified, 18 | 75 | - | +0.1 |
| 504 | 484 | yes | used | 5 / - / 11 / 16 | 0 / 0 / 0 | 2.1 | 7 | 3 | verified, 46 | 64 | - | +0.8 |
| 490 | 489 | yes | used | 4 / - / 16 / 16 | 22 / 0 / 0 | 2.4 | 6 | 5 | verified, 24 | 69 | 198 | +2.2 |
| 507 | 517 | yes | used | 5 / - / 26 / 16 | 0 / 0 / 0 | 2.8 | 7 | 3 | verified, 20 | 83 | - | +0.6 |
| 514 | 513 | yes | used | 4 / - / 6 / 21 | 25 / 0 / 0 | 2.8 | 7 | 5 | verified, 20 | 102 | 217 | +1.9 |
| 522 | 514 | no | red: none admissible (run 51682276396: it concluded failure) | 1 / - / - / - | 0 / 31 / 0 | 4.7 | 9 | 1 | verified, 22 | 222 | - | -0.0 |
| 530 | 512 | yes | used | 5 / - / 11 / 5 | 0 / 0 / 0 | 2.6 | 9 | 3 | verified, 54 | 108 | - | +0.1 |
| 541 | 538 | yes | used | 6 / - / 8 / 13 | 0 / 0 / 0 | 2.3 | 8 | 3 | verified, 52 | 79 | - | +0.8 |
| 525 | 552 | yes | used | 4 / - / 8 / 21 | 21 / 0 / 0 | 2.6 | 7 | 5 | verified, 20 | 84 | 221, 174 | +2.3 |

Early builds: 10 with a run to serve, 2 without one. Predicted exactly: 9 of 10, and but for documents 0. There when wanted: 9 of 9. Used: 9 of 9.
Saved, signed, by estimate: +10.7 min in all, for 40 runner minutes of early builds, 7 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (4 pairs): from +7.4 to +8.2 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 9 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 506 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 474 | 374 | - | - | - | - | - | - | - | - |
| 479 | 475 | 16 | 68 | 348 | 0 | 0 | 0 | - | - |
| 483 | 515 | 22 | 80 | 353 | 0 | 0 | 0 | - | - |
| 482 | 553 | 19 | 89 | 352 | 0 | 0 | 0 | - | - |
| 480 | 441 | - | - | - | - | - | - | - | - |
| 485 | 436 | - | - | - | - | - | - | - | - |
| 486 | 423 | - | - | - | - | - | - | - | - |
| 488 | 400 | - | - | - | - | - | - | - | - |
| 487 | 424 | 19 | 101 | 249 | 0 | 0 | 0 | - | - |
| 484 | 464 | 20 | 75 | 307 | 0 | 0 | 0 | - | - |
| 504 | 406 | 16 | 65 | 261 | 0 | 0 | 0 | - | - |
| 491 | 425 | - | - | - | - | - | - | - | - |
| 489 | 496 | 18 | 176 | 244 | 19 | 212 | 18 | - | - |
| 490 | 385 | 19 | 69 | 224 | 0 | 0 | 0 | - | - |
| 493 | 429 | - | - | - | - | - | - | - | - |
| 495 | 372 | - | - | - | - | - | - | - | - |
| 496 | 385 | - | - | - | - | - | - | - | - |
| 492 | 543 | 18 | 232 | 247 | 34 | 327 | 24 | - | - |
| 498 | 408 | - | - | - | - | - | - | - | - |
| 499 | 444 | 17 | 153 | 225 | 24 | 195 | 21 | - | - |
| 500 | 445 | - | - | - | - | - | - | - | - |
| 497 | 399 | 20 | 77 | 241 | 0 | 0 | 0 | - | - |
| 503 | 414 | - | - | - | - | - | - | - | - |
| 524 | 714 | 18 | 395 | 242 | 101 | 1061 | 101 | 1.08 | 982 |
| 505 | 459 | - | - | - | - | - | - | - | - |
| 506 | 1001 | 20 | 689 | 230 | 296 | 2213 | 296 | 1.00 | 2213 |
| 508 | 451 | - | - | - | - | - | - | - | - |
| 509 | 451 | - | - | - | - | - | - | - | - |
| 511 | 441 | - | - | - | - | - | - | - | - |
| 510 | 191 | -450 | 166 | 423 | 20 | 201 | 17 | - | - |
| 516 | 388 | - | - | - | - | - | - | - | - |
| 515 | 441 | - | - | - | - | - | - | - | - |
| 518 | 495 | 17 | 180 | 246 | 20 | 209 | 17 | - | - |
| 519 | 418 | - | - | - | - | - | - | - | - |
| 520 | 480 | - | - | - | - | - | - | - | - |
| 517 | 493 | 32 | 155 | 246 | 19 | 175 | 17 | - | - |
| 507 | 426 | 18 | 83 | 240 | 0 | 0 | 0 | - | - |
| 521 | 460 | 17 | 160 | 227 | 20 | 189 | 17 | - | - |
| 523 | 482 | - | - | - | - | - | - | - | - |
| 494 | 558 | 19 | 233 | 236 | 33 | 294 | 24 | - | - |
| 513 | 560 | 19 | 216 | 272 | 31 | 280 | 24 | - | - |
| 514 | 423 | 19 | 102 | 234 | 0 | 0 | 0 | - | - |
| 528 | 507 | - | - | - | - | - | - | - | - |
| 522 | 567 | 22 | 222 | 264 | 31 | 290 | 24 | - | - |
| 529 | 388 | - | - | - | - | - | - | - | - |
| 531 | 445 | - | - | - | - | - | - | - | - |
| 512 | 538 | 28 | 216 | 246 | 22 | 270 | 17 | - | - |
| 530 | 548 | 33 | 108 | 360 | 0 | 0 | 0 | - | - |
| 534 | 411 | - | - | - | - | - | - | - | - |
| 533 | 498 | - | - | - | - | - | - | - | - |
| 535 | 538 | 19 | 223 | 237 | 20 | 272 | 17 | - | - |
| 536 | 504 | - | - | - | - | - | - | - | - |
| 537 | 457 | - | - | - | - | - | - | - | - |
| 540 | 462 | 15 | 182 | 205 | 19 | 204 | 17 | - | - |
| 538 | 523 | 17 | 206 | 237 | 20 | 225 | 17 | - | - |
| 541 | 475 | 31 | 80 | 307 | 0 | 0 | 0 | - | - |
| 542 | 45 | - | - | - | - | - | - | - | - |
| 545 | 423 | 18 | 84 | 248 | 0 | 0 | 0 | - | - |
| 544 | 546 | 19 | 210 | 252 | 24 | 245 | 21 | - | - |
| 548 | 478 | - | - | - | - | - | - | - | - |
| 549 | 494 | - | - | - | - | - | - | - | - |
| 547 | 452 | - | - | - | - | - | - | - | - |
| 552 | 488 | 18 | 200 | 209 | 23 | 274 | 17 | - | - |
| 525 | 398 | 17 | 85 | 225 | 0 | 0 | 0 | - | - |
| 532 | 441 | 26 | 85 | 249 | 0 | 0 | 0 | - | - |
| 550 | 552 | - | - | - | - | - | - | - | - |
| 539 | 433 | 20 | 99 | 243 | 0 | 0 | 0 | - | - |
| 543 | 416 | 19 | 89 | 243 | 0 | 0 | 0 | - | - |
| 546 | 454 | 18 | 101 | 275 | 0 | 0 | 0 | - | - |

The speed factor is the ratio of the seconds that the modules in common with 506 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

Reading it:

- **All 61 packages landed within 13 hours of the first plans, and most of that was waiting.** The plans came in three lots, at about 15:00, 16:40 and 19:30, and the threads wrote faster than one queue can test: at most 34 changes were ready at once. A change waited 175 minutes for the front at the median and 329 at most. The refresh run took 7.6 minutes at the median, and 5.5 changes landed in a busy hour. Fewer minutes for each landing help, but they don't remove the queue. Three things can: fewer changes at a time (the paced round since 23:35 does this, since work is released only when the queue is clear), packages that share a pull request, or batches.
- **Choosing the next change cost more than an hour of the queue's time, until it was repaired.** From a landing to the next choice took 87 seconds at the median over 46 landings, longer as more changes waited, and 86 minutes in all (the 17 minutes after 479, when nothing was ready, included). Since PR 530, which asks only about the changes that the choice rests on, and PR 558, which lists the generated files once for each `main`, it has taken 25 seconds at the median over 22 landings, 48 at most. The queue ran 558 from its branch from 00:22 on, before it landed. Step I34 measured the same from outside.
- **A Lean change after an Agda landing had no store to start from.** The store is published by Lean runs, for their tree, and the run after an Agda landing looked for one of a tree that no Lean run had built. PR 506's build took about 12 minutes for that reason. PR 541 takes the store of the last Lean landing instead. PR 545, the first to need it, built in 84 seconds.
- **Plans merged by hand start the front's check again.** 487, 497, 531 and 550 were refreshed two or three times because a document landed while they were tested, for about 10 minutes each time that a run was well under way. The changes were documents only. The queue could land a plan between two changes, where it costs nothing; Tim has the offer.
- **Four stops, none from a package's own fault in its own files.** 510: a download of Lean answered 503 in one job. 528: it merged without a conflict, and didn't compile with 516; the check on the refreshed head found it, which is what that check is for. 542: the self-test of `scripts/early_build.py` met a real race of its own, between two notes that belong together (repaired in PR 558). 532: see the next point.
- **GitHub called a clean merge a conflict.** 532 held 525's older head, and 525 landed after a refresh, so the two sides had three common ancestors. Git merges those into one first, and GitHub doesn't. The queue stopped, for five minutes. The integrator made git's own merge, which keeps the review, and gave 539, 543 and 546 the new head of the one before. **Branches that are joined ahead must be joined again when the one before was refreshed.** The queue could do so by itself where git's merge is clean.
- **Joining ahead worked.** 525, 532, 539, 543 and 546 extend the same lists, and landed one after another without a new review or a further conflict in the lists.
- **Early builds: 9 of 10 predicted exactly, and all 9 used.** The tenth had been built with a front that failed, and was refused for it, as it should be. None served "but for documents". One pair is missing until the judgement after ten.
- **Batches.** I27 found little gain in testing one Lean and one Agda change together (54 minutes became 48), and Tim declined it. I35 found much more in batches of up to eight for a round like this one (147 became 45), if hardly any change fails, and left open whether GitHub keeps a stale batch out. Tim had that rehearsed in a repository of its own on 25 December (REPORT-I35-REHEARSAL). In CLeaP changes still land one at a time.

### 3.19 The rounds of PRs 554 to 588, and the first four live batches (25 December), from the API

`scripts/merge-log.py 551 553 567 558 557 561 560 563 565 566 568 569 570 571 572 573 575 574 576 577 579 578 580 581 583 589 591 582 586 587 585 590 593 594 595 596 592 598 601 597 599 602 603 607 608 600 605 612 609 610 611 613 614 615 616 618 619 621`. 58 changes; the last 28 were landed by the pilot of batches (`scripts/batch_pilot.py`, PR 587), which Tim approved for at most ten batches of four that never mix Lean and Agda. The plans 559, 562, 564, 584 and 588 were merged by Tim. The integrator's own changes are 557, 558, 567, 570 and 587. A member of a batch has the batch's landing as its own. The script's lines on when a change was held and released are left out here, and overtakes with one reason are put in one line.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 551 | 20:43 | 23:25 | 03:26 | 03:55 (clean) | 04:06 | 436 | 281 | - | all green | 0.6 | 162 | 241 | 0 | 0 | 28 | 0 | 0 | 11 | 0 | 1 | 0 | 36 | 96 | 34 | 51720452228 (11 min) |
| 553 | 23:14 | 23:25 | 04:06 | 04:07 (clean) | 04:18 | 292 | 292 | - | all green | 1.1 | 11 | 263 | 17 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 36 | 70 | 0 | 51721932216 (10 min) |
| 567 | 04:13 | 04:14 | 04:18 | - (none) | 04:24 | 10 | 10 | - | review | 9.7 | 1 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 0 | 1 | 0 | 0 | 51722760033 (1 min) |
| 558 | 00:19 | 01:48 | 04:24 | 04:25 (clean) | 04:36 | 250 | 168 | 567 | all green | 1.1 | 89 | 0 | 156 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 57 | 101 | 0 | 51724170820 (10 min) |
| 557 | 00:18 | 00:37 | 04:36 | 04:36 (clean) | 04:44 | 248 | 248 | - | all green | 0.9 | 19 | 0 | 239 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 21 | 58 | 0 | 51725654533 (7 min) |
| 561 | 03:07 | 03:14 | 04:44 | 04:45 (clean) | 04:54 | 100 | 100 | 567 | all green | 1.2 | 7 | 0 | 91 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 20 | 0 | 51726736983 (8 min) |
| 560 | 03:07 | 03:14 | 04:54 | 04:55 (clean) | 05:03 | 108 | 108 | 567 | all green | 1.0 | 7 | 0 | 100 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 20 | 0 | 51727890493 (7 min) |
| 563 | 03:12 | 03:21 | 05:03 | 05:03 (clean) | 05:11 | 110 | 110 | 567 | all green | 0.4 | 9 | 0 | 101 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 20 | 22 | 0 | 51728937305 (7 min) |
| 565 | 03:27 | 03:38 | 05:11 | 05:12 (clean) | 05:23 | 105 | 105 | 567 | all green | 0.9 | 11 | 32 | 61 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 35 | 77 | 0 | 51730013523 (10 min) |
| 566 | 04:06 | 04:17 | 05:23 | 05:24 (clean) | 05:32 | 75 | 75 | - | all green | 0.6 | 10 | 64 | 2 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 34 | 104 | 33 | 51731522026 (8 min) |
| 568 | 04:18 | 04:30 | 05:32 | 05:33 (clean) | 05:44 | 74 | 74 | - | all green | 1.0 | 12 | 62 | 0 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 64 | 119 | 59 | 51732696638 (10 min) |
| 569 | 04:43 | 04:53 | 05:44 | 05:45 (clean) | 05:53 | 60 | 60 | - | all green | 0.5 | 9 | 8 | 44 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 19 | 21 | 0 | 51734182251 (7 min) |
| 570 | 04:46 | 05:04 | 05:53 | 05:53 (clean) | 06:05 | 61 | 61 | - | all green | 0.8 | 18 | 0 | 49 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 68 | 109 | 54 | 51735204511 (11 min) |
| 571 | 05:24 | 05:32 | 06:05 | 06:05 (clean) | 06:13 | 41 | 41 | - | all green | 0.7 | 8 | 0 | 33 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 21 | 0 | 51736729715 (7 min) |
| 572 | 05:24 | 05:33 | 06:13 | 06:14 (clean) | 06:22 | 49 | 49 | - | all green | 0.8 | 8 | 0 | 40 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 20 | 0 | 51737832797 (8 min) |
| 573 | 05:29 | 05:38 | 06:22 | 06:23 (clean) | 06:33 | 54 | 54 | - | all green | 0.9 | 9 | 0 | 44 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 44 | 37 | 0 | 51739018455 (9 min) |
| 575 | 05:39 | 05:47 | 06:33 | 06:33 (clean) | 06:44 | 57 | 57 | - | all green | 1.0 | 8 | 0 | 45 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 24 | 21 | 0 | 51740391364 (10 min) |
| 574 | 05:35 | 05:48 | 06:44 | 06:45 (clean) | 06:55 | 67 | 67 | - | all green | 1.1 | 13 | 0 | 56 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 44 | 0 | 51741956066 (8 min) |
| 576 | 06:14 | 06:21 | 06:55 | 06:55 (clean) | 07:03 | 42 | 42 | - | all green | 0.7 | 7 | 0 | 34 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 19 | 0 | 51743268424 (7 min) |
| 577 | 06:15 | 06:22 | 07:03 | 07:04 (clean) | 07:13 | 51 | 51 | - | all green | 0.8 | 8 | 0 | 41 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 21 | 0 | 51744375309 (8 min) |
| 579 | 06:25 | 06:32 | 07:13 | 07:14 (clean) | 07:23 | 51 | 51 | - | all green | 1.0 | 7 | 0 | 42 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 21 | 21 | 0 | 51745672316 (8 min) |
| 578 | 06:20 | 06:43 | 07:23 | 07:23 (clean) | 07:39 | 70 | 56 | - | all green | 2.0 | 23 | 2 | 38 | 0 | 1 | 0 | 0 | 14 | 0 | 2 | 0 | 21 | 81 | 0 | 51747762890 (7 min) |
| 580 | 06:44 | 06:55 | 07:39 | 07:40 (clean) | 07:52 | 58 | 58 | - | all green | 1.0 | 11 | 0 | 44 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 48 | 45 | 0 | 51749115493 (11 min) |
| 581 | 07:04 | 07:12 | 07:52 | 07:53 (clean) | 08:03 | 51 | 51 | - | all green | 0.5 | 9 | 0 | 40 | 0 | 1 | 0 | 0 | 10 | 0 | 0 | 0 | 24 | 21 | 0 | 51750744795 (10 min) |
| 583 | 07:15 | 07:24 | 08:03 | 08:04 (clean) | 08:12 | 48 | 48 | - | all green | 1.0 | 9 | 0 | 39 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 43 | 0 | 51752215888 (7 min) |
| 589 | 07:31 | 07:41 | 08:12 | 08:13 (clean) | 08:25 | 44 | 44 | - | all green | 1.4 | 10 | 0 | 32 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 45 | 44 | 0 | 51753396156 (10 min) |
| 591 | 07:35 | 07:45 | 08:25 | 08:26 (regenerated) | 08:35 | 50 | 50 | - | all green | 0.4 | 10 | 0 | 40 | 0 | 1 | 0 | 0 | 9 | 0 | 0 | 0 | 22 | 23 | 0 | 51755049523 (9 min) |
| 582 | 07:11 | 07:50 | 08:35 | 08:36 (clean) | 08:47 | 86 | 57 | - | all green | 0.5 | 38 | 0 | 45 | 0 | 1 | 0 | 0 | 11 | 0 | 0 | 0 | 49 | 88 | 0 | 51756345165 (11 min) |
| 586 | 07:26 | 07:51 | 08:47 | 08:48 (clean) | 09:00 | 81 | 68 | - | all green | 1.1 | 25 | 56 | 0 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 46 | 91 | 0 | 51757868410 (11 min) |
| 587 | 07:27 | 08:57 | 09:00 | 09:01 (clean) | 09:12 | 15 | 15 | - | all green | 0.8 | 90 | 0 | 2 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 65 | 525 | 0 | 51759493042 (11 min) |
| 585 | 07:26 | 07:59 | 09:12 | 09:14 (clean) | 09:22 | 107 | 83 | - | all green | 0.8 | 33 | 0 | 73 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 45 | 0 | 51761205185 (7 min) |
| 590 | 07:33 | 08:00 | 09:22 | 09:23 (clean) | 09:31 | 109 | 91 | - | all green | 0.7 | 27 | 0 | 82 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 45 | 0 | 51762433568 (7 min) |
| 593 | 08:26 | 08:36 | 09:31 | 08:26 (clean) | 09:42 | 66 | 66 | - | all green | 65.8 | 11 | 0 | 55 | 0 | 0 | 0 | 0 | 0 | 0 | 11 | 0 | 48 | 0 | 0 | 51755054173 (11 min) |
| 594 | 08:28 | 08:36 | 09:42 | - (none) | 09:42 | 66 | 66 | - | all green | 65.7 | 9 | 0 | 66 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 42 | 0 | 0 | 51755294205 (9 min) |
| 595 | 08:28 | 08:37 | 09:42 | - (none) | 09:42 | 65 | 65 | - | all green | 65.3 | 9 | 0 | 65 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 | 0 | 0 | 51755304423 (9 min) |
| 596 | 08:28 | 08:41 | 09:42 | - (none) | 09:42 | 62 | 62 | - | all green | 61.6 | 13 | 0 | 62 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 0 | 0 | 51755314731 (13 min) |
| 592 | 08:18 | 08:40 | 09:42 | 09:44 (clean) | 09:52 | 85 | 72 | 593 | all green | 0.9 | 23 | 0 | 62 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 20 | 46 | 0 | 51765025974 (8 min) |
| 598 | 09:15 | 09:25 | 09:52 | 09:15 (clean) | 10:03 | 38 | 38 | - | all green | 38.0 | 10 | 0 | 28 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 0 | 21 | 19 | 0 | 51761684323 (7 min) |
| 601 | 09:20 | 09:28 | 10:03 | 09:14 (clean) | 10:03 | 34 | 34 | - | all green | 34.3 | 8 | 0 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 | 0 | 0 | 51762040951 (8 min) |
| 597 | 09:14 | 09:25 | 10:03 | 10:04 (clean) | 10:15 | 50 | 50 | 598 | all green | 1.0 | 12 | 0 | 37 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 46 | 47 | 0 | 51767514323 (10 min) |
| 599 | 09:18 | 09:30 | 10:15 | 10:16 (regenerated) | 10:26 | 57 | 57 | - | all green | 1.0 | 11 | 0 | 45 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 23 | 23 | 0 | 51769112698 (9 min) |
| 602 | 09:20 | 09:32 | 10:26 | 10:28 (clean) | 10:39 | 68 | 68 | - | all green | 0.9 | 11 | 0 | 55 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 44 | 51 | 0 | 51770505381 (11 min) |
| 603 | 09:25 | 09:35 | 10:39 | 10:40 (clean) | 10:53 | 78 | 78 | - | all green | 0.9 | 10 | 0 | 65 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 48 | 45 | 0 | 51772084697 (12 min) |
| 607 | 10:08 | 10:18 | 10:53 | 10:54 (regenerated) | 11:06 | 49 | 49 | - | all green | 1.0 | 9 | 0 | 36 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 25 | 22 | 0 | 51773756907 (11 min) |
| 608 | 10:14 | 10:23 | 11:06 | 11:07 (clean) | 11:19 | 56 | 56 | - | all green | 1.1 | 9 | 0 | 44 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 48 | 41 | 0 | 51775323574 (11 min) |
| 600 | 09:20 | 10:36 | 11:19 | 11:20 (clean) | 11:30 | 122 | 54 | - | all green | 0.5 | 76 | 0 | 42 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 25 | 43 | 0 | 51776890377 (10 min) |
| 605 | 09:37 | 10:00 | 11:31 | 11:32 (clean) | 11:39 | 113 | 99 | - | all green | 0.5 | 24 | 52 | 38 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 20 | 46 | 0 | 51778333189 (7 min) |
| 612 | 11:31 | 11:49 | 11:49 | - (none) | 12:10 | 21 | 21 | - | all green | 21.2 | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 | 0 | 54 | 49 | 0 | 51778651122 (15 min) |
| 609 | 10:36 | 10:45 | 12:10 | 11:40 (clean) | 12:10 | 85 | 85 | - | all green | 18.5 | 9 | 0 | 85 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 49 | 44 | 0 | 51779348319 (11 min) |
| 610 | 10:47 | 10:59 | 12:10 | 10:47 (clean) | 12:10 | 71 | 71 | - | all green | 71.2 | 12 | 0 | 71 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 53 | 0 | 0 | 51772907768 (12 min) |
| 611 | 11:13 | 11:29 | 12:10 | 11:13 (clean) | 12:10 | 41 | 41 | - | all green | 41.0 | 16 | 0 | 41 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 50 | 0 | 0 | 51776073997 (16 min) |
| 613 | 11:38 | 11:50 | 12:10 | - (none) | 12:23 | 33 | 33 | - | all green | 33.4 | 12 | 0 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 13 | 0 | 51 | 0 | 0 | 51779076900 (12 min) |
| 614 | 11:44 | 11:53 | 12:23 | 11:33 (clean) | 12:23 | 30 | 30 | - | all green | 30.4 | 9 | 0 | 30 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 46 | 0 | 0 | 51779786715 (9 min) |
| 615 | 11:47 | 12:00 | 12:23 | 11:47 (clean) | 12:23 | 23 | 23 | - | all green | 23.4 | 13 | 0 | 23 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 47 | 0 | 0 | 51780133866 (13 min) |
| 616 | 11:49 | 12:00 | 12:23 | - (none) | 12:23 | 24 | 24 | - | all green | 23.6 | 10 | 0 | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 41 | 0 | 0 | 51780454075 (10 min) |
| 618 | 11:53 | 12:04 | 12:23 | 12:24 (clean) | 12:37 | 33 | 33 | - | all green | 1.1 | 11 | 0 | 19 | 0 | 1 | 0 | 0 | 11 | 0 | 1 | 0 | 47 | 46 | 0 | 51784659203 (11 min) |
| 619 | 11:54 | 12:04 | 12:37 | 12:38 (clean) | 12:51 | 47 | 47 | - | all green | 0.8 | 11 | 0 | 32 | 0 | 1 | 0 | 0 | 13 | 0 | 1 | 0 | 50 | 44 | 0 | 51786311323 (13 min) |
| 621 | 11:55 | 12:08 | 12:51 | 12:52 (clean) | 13:06 | 57 | 57 | - | all green | 0.7 | 13 | 0 | 43 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 51 | 46 | 0 | 51788056732 (12 min) |

Landings: 58 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 58.7 min, longest 436, within 45 minutes 14 of 58
- from the latest readiness to landing: median 57.3 min, longest 292, within 45 minutes 14 of 58
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 51.6 min, longest 248, within 45 minutes 19 of 58
- overtakes: 7, most of one change 1
- overtaken by 567 (558, 561, 560, 563, 565): documents only, landed while 557 needed a new run anyway
- overtaken by 593 (592) and by 598 (597): a batch that it doesn't fit
- last gate to landing: median 1.0 min, slowest 71.2; the last gate was all green 57 times, review 1 times
- before readiness: median 10.7 min, slowest 162
- waiting for a prerequisite: median 0.0 min, slowest 263
- waiting for the front: median 41.2 min, slowest 239
- idle before the refresh: median 0.7 min, slowest 28
- refresh run: median 7.9 min, slowest 14
- idle after the last gate: median 0.9 min, slowest 21
- ready queue: at most 11; busy 13.7 h; landings per busy hour 4.24
- runner minutes per landing (the jobs' durations): on the landing head, median 36; on superseded heads, median 42, slowest 525; of these on heads that no review and no check refers to, 180 in all
- PR 578: 3 refreshes after selection (main moved during integration)
- PR 593: refreshed (clean) at 08:26, before its selection at 09:31
- PR 598: refreshed (clean) at 09:15, before its selection at 09:52
- PR 601: refreshed (clean) at 09:14, before its selection at 10:03
- PR 609: refreshed (clean) at 11:40, before its selection at 12:10
- PR 610: refreshed (clean) at 10:47, before its selection at 12:10
- PR 611: refreshed (clean) at 11:13, before its selection at 12:10
- PR 614: refreshed (clean) at 11:33, before its selection at 12:23
- PR 615: refreshed (clean) at 11:47, before its selection at 12:23

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 557 | 558 | yes | used | 3 / - / 10 / 5 | 0 / 0 / 0 | 2.9 | 7 | 2 | verified, 19 | 114 | - | -0.2 |
| 561 | 557 | yes | used | 4 / - / 17 / 7 | 0 / 0 / 0 | 3.0 | 8 | 3 | verified, 19 | 109 | - | -0.3 |
| 563 | 560 | yes | used | 3 / - / 13 / 4 | 17 / 0 / 0 | 2.9 | 7 | 4 | verified, 22 | 102 | 218 | +1.9 |
| 569 | 568 | yes | used | 5 / - / 22 / 11 | 15 / 0 / 0 | 2.7 | 7 | 4 | verified, 22 | 72 | 186 | +1.9 |
| 570 | 569 | yes | used | 3 / - / 16 / 14 | 0 / 0 / 0 | 2.3 | 11 | 2 | verified, 60 | 71 | - | +0.3 |
| 571 | 570 | yes | used | 3 / - / 10 / 19 | 0 / 0 / 0 | 2.6 | 7 | 3 | verified, 20 | 88 | - | +0.6 |
| 572 | 571 | yes | used | 4 / - / 16 / 4 | 15 / 0 / 0 | 3.5 | 8 | 5 | verified, 21 | 131 | 188 | +1.0 |
| 574 | 575 | yes | used | 6 / - / 20 / 7 | 17 / 0 / 0 | 3.5 | 8 | 5 | verified, 23 | 127 | 221 | +1.6 |
| 576 | 574 | yes | used | 4 / - / 6 / 8 | 0 / 0 / 0 | 2.6 | 7 | 3 | verified, 21 | 102 | - | +0.3 |
| 577 | 576 | yes | used | 5 / - / 59 / 15 | 0 / 0 / 0 | 3.1 | 8 | 2 | verified, 21 | 86 | - | +0.0 |
| 579 | 577 | yes | used | 5 / - / 34 / 3 | 0 / 0 / 0 | 2.9 | 8 | 3 | verified, 21 | 80 | - | +0.6 |
| 578 | 579 | yes | used | 4 / - / 21 / 17 | 17 / 0 / 0 | 2.7 | 7 | 5 | verified, 20 | 87 | 215 | +2.2 |
| 583 | 581 | yes | used | 4 / - / 7 / 23 | 17 / 0 / 0 | 2.6 | 7 | 5 | verified, 22 | 78 | 210 | +2.2 |
| 585 | 587 | yes | used | 3 / - / 23 / 5 | 17 / 0 / 0 | 3.0 | 7 | 4 | verified, 23 | 107 | 190 | +1.4 |
| 590 | 585 | yes | used | 3 / - / 6 / 8 | 17 / 0 / 0 | 2.9 | 7 | 5 | verified, 22 | 116 | 210 | +1.6 |
| 605 | 600 | yes | used | 4 / - / 17 / 20 | 17 / 0 / 0 | 3.0 | 7 | 4 | verified, 22 | 91 | 173 | +1.4 |

Early builds: 16 with a run to serve, 2 without one. Predicted exactly: 16 of 16, and but for documents 0. There when wanted: 16 of 16. Used: 16 of 16.
Saved, signed, by estimate: +16.5 min in all, for 66 runner minutes of early builds, 6 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (9 pairs): from +15.0 to +15.0 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 16 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 601 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 551 | 639 | - | - | - | - | - | - | - | - |
| 553 | 602 | - | - | - | - | - | - | - | - |
| 567 | 46 | - | - | - | - | - | - | - | - |
| 558 | 606 | 37 | 77 | 406 | 0 | 0 | 0 | - | - |
| 557 | 427 | 18 | 115 | 237 | 0 | 0 | 0 | - | - |
| 561 | 458 | 21 | 109 | 260 | 0 | 0 | 0 | - | - |
| 560 | 410 | 31 | 76 | 244 | 0 | 0 | 0 | - | - |
| 563 | 439 | 18 | 102 | 246 | 0 | 0 | 0 | - | - |
| 565 | 606 | - | - | - | - | - | - | - | - |
| 566 | 472 | - | - | - | - | - | - | - | - |
| 568 | 603 | 31 | 109 | 418 | 0 | 0 | 0 | - | - |
| 569 | 434 | 36 | 72 | 238 | 0 | 0 | 0 | - | - |
| 570 | 642 | 28 | 71 | 478 | 0 | 0 | 0 | - | - |
| 571 | 425 | 19 | 88 | 250 | 0 | 0 | 0 | - | - |
| 572 | 456 | 20 | 131 | 224 | 0 | 0 | 0 | - | - |
| 573 | 529 | - | - | - | - | - | - | - | - |
| 575 | 613 | 31 | 208 | 293 | 17 | 217 | 17 | - | - |
| 574 | 509 | 30 | 127 | 267 | 0 | 0 | 0 | - | - |
| 576 | 430 | 20 | 103 | 255 | 0 | 0 | 0 | - | - |
| 577 | 498 | 42 | 86 | 272 | 0 | 0 | 0 | - | - |
| 579 | 472 | 29 | 80 | 269 | 0 | 0 | 0 | - | - |
| 578 | 432 | 22 | 91 | 240 | 0 | 0 | 0 | - | - |
| 580 | 659 | - | - | - | - | - | - | - | - |
| 581 | 601 | 18 | 218 | 268 | 17 | 239 | 17 | - | - |
| 583 | 424 | 18 | 77 | 251 | 0 | 0 | 0 | - | - |
| 589 | 628 | - | - | - | - | - | - | - | - |
| 591 | 529 | 21 | 213 | 228 | 17 | 239 | 17 | - | - |
| 582 | 651 | - | - | - | - | - | - | - | - |
| 586 | 650 | - | - | - | - | - | - | - | - |
| 587 | 651 | 18 | 74 | 492 | 0 | 0 | 0 | - | - |
| 585 | 448 | 20 | 108 | 245 | 0 | 0 | 0 | - | - |
| 590 | 437 | 19 | 116 | 245 | 0 | 0 | 0 | - | - |
| 593 | 633 | - | - | - | - | - | - | - | - |
| 594 | 525 | - | - | - | - | - | - | - | - |
| 595 | 544 | - | - | - | - | - | - | - | - |
| 596 | 762 | - | - | - | - | - | - | - | - |
| 592 | 466 | 19 | 147 | 231 | 17 | 156 | 17 | - | - |
| 598 | 435 | 20 | 103 | 247 | 0 | 0 | 0 | - | - |
| 601 | 491 | 29 | 179 | 232 | 19 | 191 | 19 | - | - |
| 597 | 606 | - | - | - | - | - | - | - | - |
| 599 | 543 | 18 | 211 | 232 | 17 | 225 | 17 | - | - |
| 602 | 660 | - | - | - | - | - | - | - | - |
| 603 | 714 | - | - | - | - | - | - | - | - |
| 607 | 643 | 17 | 200 | 290 | 17 | 216 | 17 | - | - |
| 608 | 632 | - | - | - | - | - | - | - | - |
| 600 | 617 | 20 | 218 | 296 | 17 | 231 | 17 | - | - |
| 605 | 426 | 17 | 91 | 228 | 0 | 0 | 0 | - | - |
| 612 | 881 | - | - | - | - | - | - | - | - |
| 609 | 689 | - | - | - | - | - | - | - | - |
| 610 | 696 | - | - | - | - | - | - | - | - |
| 611 | 968 | - | - | - | - | - | - | - | - |
| 613 | 730 | - | - | - | - | - | - | - | - |
| 614 | 548 | - | - | - | - | - | - | - | - |
| 615 | 794 | - | - | - | - | - | - | - | - |
| 616 | 615 | - | - | - | - | - | - | - | - |
| 618 | 687 | - | - | - | - | - | - | - | - |
| 619 | 770 | - | - | - | - | - | - | - | - |
| 621 | 749 | - | - | - | - | - | - | - | - |

The speed factor is the ratio of the seconds that the modules in common with 601 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 551 | 20:43 | 04:06 | 443 | 436 | - |
| 553 | 23:14 | 04:18 | 304 | 292 | - |
| 567 | 04:13 | 04:24 | 11 | 10 | - |
| 558 | 00:19 | 04:36 | 257 | 250 | - |
| 557 | 00:18 | 04:44 | 267 | 248 | - |
| 561 | 03:07 | 04:54 | 107 | 100 | - |
| 560 | 03:07 | 05:03 | 116 | 108 | - |
| 563 | 03:12 | 05:11 | 119 | 110 | conflict |
| 565 | 03:27 | 05:23 | 116 | 105 | - |
| 566 | 04:06 | 05:32 | 86 | 75 | - |
| 568 | 04:18 | 05:44 | 86 | 74 | - |
| 569 | 04:43 | 05:53 | 69 | 60 | - |
| 570 | 04:46 | 06:05 | 79 | 61 | - |
| 571 | 05:24 | 06:13 | 49 | 41 | - |
| 572 | 05:24 | 06:22 | 58 | 49 | conflict |
| 573 | 05:29 | 06:33 | 64 | 54 | - |
| 575 | 05:39 | 06:44 | 65 | 57 | conflict |
| 574 | 05:35 | 06:55 | 79 | 67 | - |
| 576 | 06:14 | 07:03 | 49 | 42 | - |
| 577 | 06:15 | 07:13 | 58 | 51 | - |
| 579 | 06:25 | 07:23 | 58 | 51 | - |
| 584 | 07:25 | 07:26 | 1 | 0 | not in the series |
| 578 | 06:20 | 07:39 | 79 | 70 | conflict |
| 580 | 06:44 | 07:52 | 69 | 58 | - |
| 581 | 07:04 | 08:03 | 60 | 51 | conflict |
| 583 | 07:15 | 08:12 | 57 | 48 | conflict |
| 589 | 07:31 | 08:25 | 54 | 44 | - |
| 591 | 07:35 | 08:35 | 60 | 50 | conflict |
| 582 | 07:11 | 08:47 | 96 | 86 | - |
| 586 | 07:26 | 09:00 | 93 | 81 | - |
| 587 | 07:27 | 09:12 | 105 | 15 | - |
| 585 | 07:26 | 09:22 | 116 | 107 | conflict |
| 590 | 07:33 | 09:31 | 118 | 109 | conflict |
| 593 | 08:26 | 09:42 | 76 | 66 | - |
| 594 | 08:28 | 09:42 | 74 | 66 | - |
| 595 | 08:28 | 09:42 | 74 | 65 | - |
| 596 | 08:28 | 09:42 | 74 | 62 | - |
| 592 | 08:18 | 09:52 | 95 | 85 | conflict |
| 598 | 09:15 | 10:03 | 48 | 38 | - |
| 601 | 09:20 | 10:03 | 43 | 34 | - |
| 597 | 09:14 | 10:15 | 61 | 50 | - |
| 599 | 09:18 | 10:26 | 68 | 57 | - |
| 602 | 09:20 | 10:39 | 79 | 68 | - |
| 603 | 09:25 | 10:53 | 88 | 78 | - |
| 607 | 10:08 | 11:06 | 58 | 49 | conflict |
| 608 | 10:14 | 11:19 | 65 | 56 | - |
| 600 | 09:20 | 11:30 | 130 | 122 | conflict |
| 605 | 09:37 | 11:39 | 122 | 113 | conflict |
| 609 | 10:36 | 12:10 | 94 | 85 | - |
| 610 | 10:47 | 12:10 | 83 | 71 | - |
| 611 | 11:13 | 12:10 | 57 | 41 | - |
| 612 | 11:31 | 12:10 | 39 | 21 | - |
| 613 | 11:38 | 12:23 | 46 | 33 | - |
| 614 | 11:44 | 12:23 | 40 | 30 | - |
| 616 | 11:49 | 12:23 | 34 | 24 | - |
| 615 | 11:47 | 12:23 | 37 | 23 | - |
| 618 | 11:53 | 12:37 | 44 | 33 | - |
| 619 | 11:54 | 12:51 | 58 | 47 | conflict |
| 621 | 11:55 | 13:06 | 70 | 57 | - |

- Every landing (59), from opening to landing: median 70.1 min, longest 443
- Every landing (59), from the first readiness to landing: median 57.5 min, longest 436, within 45 minutes 15 of 59
- The series (58), from opening to landing: median 72.2 min, longest 443
- The series (58), from the first readiness to landing: median 58.7 min, longest 436, within 45 minutes 14 of 58

The pilot's own figures (`scripts/batch_pilot.py --report`). The four batches landed as #604, #606, #620 and #622:

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #593, #594, #595, #596 | 25 Dec 09:31 | 11 | 27 | -1 | 1 | 11, 47 | -1 |
| #598, #601 | 25 Dec 09:52 | 10 | 13 | 1 | 1 | 10, 18 | -33 |
| #609, #610, #611, #612 | 25 Dec 11:54 | 16 | 35 | 3 | 1 | 16, 60 | 3 |
| #613, #614, #616, #615 | 25 Dec 12:10 | 13 | 30 | -1 | 1 | 13, 50 | 4 |

"One at a time" adds up what each member's own green run and its landing would have taken, one after another. It is an estimate, and the batch's own times are measured.

Reading it:

- **Four batches took 51 minutes of the queue for 14 changes, instead of about 175.** All four were green at the first run. A further member made a batch's run no longer: -33 to +4 seconds each. The oldest member landed at most 3 minutes later than it would have alone. Three batches were of four Agda changes, and one of two Lean changes.
- **The whole queue went faster by less.** From 09:12 to 13:06 UTC, 28 changes landed, 7.2 in an hour, against 5.7 in an hour from 04:06 to 09:12. The median wait from readiness to landing stayed the same (57 minutes, against 57.5 for the 24 changes from 560 to 587), because half of the changes still went alone. The 14 in batches waited 39.5 minutes at the median and the 14 others 62.5. The two groups differ in kind and in the time of day, so that isn't the effect of batching alone.
- **Lean changes hardly ever fit together.** Each one that adds a module edits the same two generated lists, `Audit/InventoryExamples.lean` and `AuditAllImports.lean`. Git can merge such edits out of order without a conflict, so the rule sends these changes alone. Only 598 and 601 shared a landing. One file for each step, or lists that CI makes and nobody commits, would remove the cause. Nobody has studied that yet.
- **"Four that are ready now, and nobody waits" leaves some batches unformed.** 597, 602, 603 and 608 went alone although others were a few minutes from ready. 609 would have too: it was already selected when `main`'s own run failed, and by the time that was repaired, three more were ready. That is the rule Tim approved, and it costs the oldest change nothing. With at most four Agda studies under way at a time, as CA18 asks, batches of two or three will be more usual than four.
- **Three stops, all from outside the changes.** GitHub refused the download of Lean's installer (503) in one job of `main`'s run after 570 and in two of its run after 605. The queue rightly waits for a red `main`, and stood still for about two and eight minutes until the integrator ran the jobs again. 557 lost a run in the same way. PR 617 makes CI try again. Its own run then met a machine that was refused for 31 seconds while its neighbours were served, so it tries for two minutes.
- **A pull request without any CI.** 600 was pushed while GitHub saw a conflict with `main`. GitHub starts no run then, and says nothing. It waited 56 minutes until someone looked. Merging `main` in started its CI. A thread whose checks don't appear should look for a conflict first.
- **Both of Tim's settings on `main` hold** (up to date, and no bypassing) since 04:41. Every landing since 561 went through them, the batches too.
- **Plans merged by hand still start the front's check again.** 578 was refreshed three times, two of them for 584 and 588.
- **Early builds: 16 of 16 predicted exactly and used**, for 16.5 minutes saved by estimate against 66 runner minutes. No red, late or unused one has come yet, so the judgement that L9 asks for is still open.
- **State of the trial.** Six batches are left. The trial pauses here, since the queue is empty until the packages of PRs 625 and 626 arrive. In the pause, CI changes in two ways: 617, and the comparison of live sets (PR 627, about a second for each Lean build). Batches from the fifth on are measured with both.

### 3.20 The round of PRs 625 and 626, and the fifth live batch (25 December, afternoon), from the API

`scripts/merge-log.py 624 623 629 628 617 627 631 630 632 634 635 636 637 633 639 641 640 643 645 644 646 648 647 642 649 650 651`. 27 changes. 20 are the packages of PRs 625 and 626 and the steps that go with them; 624, 623, 627 and 628 belong to I39, I40, I38 and CA11J; 617, 629 and 648 are the integrator's own. The pilot (`scripts/batch_pilot.py`) landed all of them. The plans 625 and 626 were merged by Tim. The script's lines on when a change was held and released are left out here.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 624 | 13:07 | 13:14 | 13:14 | 13:17 (clean) | 13:27 | 12 | 12 | - | all green | 1.0 | 7 | 0 | 0 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 19 | 39 | 0 | 51791296656 (7 min) |
| 623 | 13:07 | 13:14 | 13:27 | 13:28 (clean) | 13:37 | 22 | 22 | - | all green | 0.6 | 7 | 0 | 12 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 21 | 21 | 0 | 51792360302 (9 min) |
| 629 | 13:28 | 13:30 | 13:37 | 13:38 (clean) | 13:40 | 10 | 10 | - | all green | 1.1 | 1 | 0 | 7 | 0 | 1 | 0 | 0 | 1 | 0 | 1 | 0 | 1 | 1 | 0 | 51793597764 (1 min) |
| 628 | 13:26 | 13:39 | 13:40 | 13:42 (clean) | 13:55 | 16 | 16 | - | all green | 0.7 | 13 | 0 | 1 | 0 | 2 | 0 | 0 | 12 | 0 | 1 | 0 | 54 | 50 | 0 | 51794061957 (12 min) |
| 617 | 11:53 | 13:40 | 13:55 | 13:56 (clean) | 14:06 | 93 | 26 | - | all green | 0.5 | 107 | 0 | 15 | 0 | 1 | 0 | 0 | 10 | 0 | 0 | 0 | 66 | 410 | 142 | 51795761659 (10 min) |
| 627 | 13:22 | 13:43 | 14:07 | 14:09 (clean) | 14:21 | 38 | 38 | - | all green | 0.7 | 21 | 24 | 0 | 0 | 2 | 0 | 0 | 11 | 0 | 1 | 0 | 71 | 141 | 72 | 51797442955 (11 min) |
| 631 | 13:34 | 13:45 | 14:21 | 13:34 (clean) | 14:37 | 52 | 52 | - | all green | 52.0 | 11 | 0 | 36 | 0 | 0 | 0 | 0 | 0 | 0 | 16 | 0 | 46 | 0 | 0 | 51793108878 (11 min) |
| 630 | 13:30 | 13:43 | 14:37 | - (none) | 14:37 | 53 | 53 | - | all green | 53.4 | 13 | 0 | 53 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 54 | 0 | 0 | 51792716226 (13 min) |
| 632 | 13:39 | 13:47 | 14:37 | 14:40 (clean) | 14:48 | 61 | 61 | - | all green | 0.5 | 8 | 0 | 50 | 0 | 3 | 0 | 0 | 7 | 0 | 0 | 0 | 20 | 22 | 0 | 51801248890 (7 min) |
| 634 | 13:48 | 14:06 | 14:48 | 14:49 (regenerated) | 14:59 | 53 | 53 | - | all green | 1.1 | 17 | 0 | 42 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 21 | 23 | 0 | 51802345843 (8 min) |
| 635 | 13:56 | 14:06 | 14:59 | 15:00 (clean) | 15:08 | 61 | 61 | - | all green | 1.0 | 11 | 0 | 52 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 23 | 0 | 51803584208 (7 min) |
| 636 | 14:02 | 14:11 | 15:08 | 15:09 (regenerated) | 15:19 | 67 | 67 | - | all green | 1.0 | 10 | 0 | 56 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 23 | 24 | 0 | 51804769489 (9 min) |
| 637 | 14:07 | 14:19 | 15:19 | 15:20 (clean) | 15:34 | 75 | 75 | - | all green | 0.9 | 12 | 0 | 59 | 0 | 1 | 0 | 0 | 13 | 0 | 1 | 0 | 51 | 50 | 0 | 51806188919 (13 min) |
| 633 | 13:47 | 14:25 | 15:34 | 15:36 (clean) | 15:46 | 81 | 81 | - | all green | 0.9 | 38 | 0 | 69 | 0 | 2 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 21 | 0 | 51808160655 (9 min) |
| 639 | 14:29 | 14:38 | 15:46 | 15:47 (regenerated) | 15:58 | 80 | 80 | - | all green | 1.0 | 8 | 0 | 68 | 0 | 1 | 0 | 0 | 10 | 0 | 1 | 0 | 23 | 21 | 0 | 51809549295 (10 min) |
| 641 | 15:17 | 15:29 | 15:58 | 15:59 (clean) | 16:12 | 43 | 43 | - | all green | 1.0 | 12 | 0 | 29 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 52 | 50 | 0 | 51810948222 (12 min) |
| 640 | 14:59 | 15:37 | 16:12 | 16:14 (clean) | 16:23 | 62 | 45 | - | all green | 0.8 | 38 | 9 | 26 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 68 | 0 | 51812797044 (8 min) |
| 643 | 16:07 | 16:21 | 16:23 | 16:24 (clean) | 16:39 | 18 | 18 | - | all green | 1.9 | 14 | 0 | 2 | 0 | 2 | 0 | 0 | 12 | 0 | 2 | 0 | 53 | 51 | 0 | 51814128916 (12 min) |
| 645 | 16:22 | 16:36 | 16:39 | 16:40 (clean) | 16:53 | 17 | 17 | - | all green | 1.1 | 14 | 0 | 2 | 0 | 1 | 0 | 0 | 12 | 0 | 1 | 0 | 55 | 55 | 0 | 51816024188 (12 min) |
| 644 | 16:22 | 16:50 | 16:53 | 16:54 (clean) | 17:09 | 35 | 19 | - | all green | 0.6 | 28 | 0 | 3 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 59 | 105 | 0 | 51817790937 (14 min) |
| 646 | 16:56 | 17:09 | 17:09 | 17:11 (clean) | 17:26 | 17 | 17 | - | all green | 0.5 | 14 | 0 | 0 | 0 | 2 | 0 | 0 | 14 | 0 | 0 | 0 | 53 | 50 | 0 | 51819924578 (14 min) |
| 648 | 17:25 | 17:32 | 17:32 | 17:33 (clean) | 17:42 | 11 | 11 | - | all green | 2.4 | 7 | 0 | 0 | 0 | 1 | 0 | 0 | 7 | 0 | 2 | 0 | 21 | 20 | 0 | 51822587644 (7 min) |
| 647 | 17:17 | 17:31 | 17:42 | 17:47 (clean) | 18:02 | 31 | 31 | - | all green | 1.0 | 15 | 0 | 11 | 0 | 4 | 0 | 0 | 14 | 0 | 1 | 0 | 53 | 105 | 0 | 51824239837 (14 min) |
| 642 | 15:30 | 17:39 | 18:02 | 18:03 (clean) | 18:11 | 32 | 32 | - | all green | 0.5 | 129 | 0 | 23 | 0 | 1 | 0 | 0 | 7 | 0 | 0 | 0 | 21 | 65 | 0 | 51826257679 (7 min) |
| 649 | 17:26 | 17:41 | 18:11 | 18:12 (clean) | 18:26 | 45 | 45 | - | all green | 1.0 | 15 | 0 | 30 | 0 | 1 | 0 | 0 | 13 | 0 | 1 | 0 | 53 | 60 | 0 | 51827318846 (13 min) |
| 650 | 17:40 | 17:50 | 18:26 | 18:27 (clean) | 18:42 | 51 | 51 | - | all green | 0.7 | 10 | 0 | 36 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 58 | 49 | 0 | 51829148871 (14 min) |
| 651 | 18:24 | 18:39 | 18:42 | 18:43 (clean) | 18:58 | 19 | 19 | - | all green | 1.0 | 14 | 0 | 3 | 0 | 1 | 0 | 0 | 14 | 0 | 1 | 0 | 57 | 56 | 0 | 51831061689 (14 min) |

Landings: 27 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 43.0 min, longest 93, within 45 minutes 14 of 27
- from the latest readiness to landing: median 38.0 min, longest 81, within 45 minutes 15 of 27
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 32.5 min, longest 81, within 45 minutes 16 of 27
- overtakes: 0, most of one change 0
- last gate to landing: median 1.0 min, slowest 53.4; the last gate was all green 27 times
- before readiness: median 13.0 min, slowest 129
- waiting for a prerequisite: median 0.0 min, slowest 24
- waiting for the front: median 23.4 min, slowest 69
- idle before the refresh: median 1.3 min, slowest 4
- refresh run: median 9.8 min, slowest 14
- idle after the last gate: median 0.9 min, slowest 16
- ready queue: at most 8; busy 5.6 h; landings per busy hour 4.79
- runner minutes per landing (the jobs' durations): on the landing head, median 51; on superseded heads, median 50, slowest 410; of these on heads that no review and no check refers to, 214 in all
- PR 624: 2 refreshes after selection (main moved during integration)
- PR 631: refreshed (clean) at 13:34, before its selection at 14:21

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 623 | 624 | yes | used | 3 / - / 10 / 6 | 0 / 0 / 0 | 2.9 | 9 | 3 | verified, 21 | 119 | - | +0.1 |
| 627 | 617 | yes | used | 3 / - / 5 / 8 | 0 / 0 / 0 | 3.0 | 11 | 3 | verified, 69 | 124 | - | +0.1 |
| 635 | 634 | yes | used | 3 / - / 8 / 23 | 17 / 0 / 0 | 2.6 | 7 | 5 | verified, 24 | 77 | 231 | +2.6 |

Early builds: 3 with a run to serve, 0 without one. Predicted exactly: 3 of 3, and but for documents 0. There when wanted: 3 of 3. Used: 3 of 3.
Saved, signed, by estimate: +2.8 min in all, for 11 runner minutes of early builds, 0 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (1 pairs): from +2.6 to +2.6 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 3 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 633 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 624 | 399 | 18 | 89 | 234 | 0 | 0 | 0 | - | - |
| 623 | 520 | 28 | 118 | 320 | 0 | 0 | 0 | - | - |
| 629 | 66 | - | - | - | - | - | - | - | - |
| 628 | 746 | - | - | - | - | - | - | - | - |
| 617 | 598 | 29 | 82 | 410 | 0 | 0 | 0 | - | - |
| 627 | 654 | 22 | 124 | 454 | 0 | 0 | 0 | - | - |
| 631 | 667 | - | - | - | - | - | - | - | - |
| 630 | 772 | - | - | - | - | - | - | - | - |
| 632 | 435 | 21 | 110 | 230 | 0 | 0 | 0 | - | - |
| 634 | 488 | 15 | 185 | 214 | 17 | 205 | 17 | - | - |
| 635 | 414 | 18 | 77 | 237 | 0 | 0 | 0 | - | - |
| 636 | 525 | 18 | 195 | 238 | 17 | 210 | 17 | - | - |
| 637 | 804 | - | - | - | - | - | - | - | - |
| 633 | 532 | 20 | 233 | 224 | 31 | 278 | 31 | - | - |
| 639 | 587 | 19 | 220 | 259 | 17 | 231 | 17 | - | - |
| 641 | 719 | - | - | - | - | - | - | - | - |
| 640 | 501 | 17 | 157 | 246 | 17 | 163 | 17 | - | - |
| 643 | 747 | - | - | - | - | - | - | - | - |
| 645 | 741 | - | - | - | - | - | - | - | - |
| 644 | 861 | - | - | - | - | - | - | - | - |
| 646 | 862 | - | - | - | - | - | - | - | - |
| 648 | 411 | 18 | 96 | 241 | 0 | 0 | 0 | - | - |
| 647 | 870 | - | - | - | - | - | - | - | - |
| 642 | 441 | 19 | 117 | 241 | 0 | 0 | 0 | - | - |
| 649 | 774 | - | - | - | - | - | - | - | - |
| 650 | 839 | - | - | - | - | - | - | - | - |
| 651 | 859 | - | - | - | - | - | - | - | - |

The speed factor is the ratio of the seconds that the modules in common with 633 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 624 | 13:07 | 13:27 | 19 | 12 | - |
| 623 | 13:07 | 13:37 | 30 | 22 | - |
| 629 | 13:28 | 13:40 | 12 | 10 | - |
| 628 | 13:26 | 13:55 | 29 | 16 | - |
| 617 | 11:53 | 14:06 | 133 | 93 | - |
| 627 | 13:22 | 14:21 | 59 | 38 | - |
| 630 | 13:30 | 14:37 | 66 | 53 | - |
| 631 | 13:34 | 14:37 | 63 | 52 | - |
| 632 | 13:39 | 14:48 | 69 | 61 | - |
| 634 | 13:48 | 14:59 | 70 | 53 | - |
| 635 | 13:56 | 15:08 | 72 | 61 | - |
| 636 | 14:02 | 15:19 | 77 | 67 | - |
| 637 | 14:07 | 15:34 | 87 | 75 | - |
| 633 | 13:47 | 15:46 | 119 | 81 | - |
| 639 | 14:29 | 15:58 | 88 | 80 | - |
| 641 | 15:17 | 16:12 | 55 | 43 | - |
| 640 | 14:59 | 16:23 | 83 | 62 | - |
| 643 | 16:07 | 16:39 | 32 | 18 | - |
| 645 | 16:22 | 16:53 | 31 | 17 | - |
| 644 | 16:22 | 17:09 | 47 | 35 | - |
| 646 | 16:56 | 17:26 | 31 | 17 | alone |
| 648 | 17:25 | 17:42 | 17 | 11 | - |
| 647 | 17:17 | 18:02 | 46 | 31 | - |
| 642 | 15:30 | 18:11 | 161 | 32 | - |
| 649 | 17:26 | 18:26 | 60 | 45 | - |
| 650 | 17:40 | 18:42 | 62 | 51 | - |
| 651 | 18:24 | 18:58 | 33 | 19 | - |

- Every landing (27), from opening to landing: median 60.1 min, longest 161
- Every landing (27), from the first readiness to landing: median 43.0 min, longest 93, within 45 minutes 14 of 27
- The series (27), from opening to landing: median 60.1 min, longest 161
- The series (27), from the first readiness to landing: median 43.0 min, longest 93, within 45 minutes 14 of 27

The pilot's own figures (`scripts/batch_pilot.py --report`). The fifth batch landed as #638:

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #630, #631 | 25 Dec 14:21 | 15 | 21 | 1 | 1 | 15, 27 | -25 |

Reading it:

- **One batch in this round, the fifth of ten.** 630 and 631, both Agda, took 15 minutes of the queue, against about 27 one after the other. The run was green at the first try. All five batches together: 16 changes, no red one, 66 minutes of the queue against about 202.
- **The wait went down.** The median from the first readiness to landing is 43 minutes, against 58.7 in 3.19. That is mostly the lighter load: the longest queue was 8, against 11. A batch of two among 27 changes can't have done it.
- **The rule "four ready" kept some batches from forming.** A batch is made only when four ready changes needn't be tested alone (`ENOUGH` in the pilot, from REPORT-I35). The pilot's log shows three moments since 09:12 at which changes that fit together were ready at the same time and still went one by one, only because they were fewer than four: 597, 602 and 603 at 10:03, 618 and 621 at 12:24, and 649 and 650 at 18:12. That is four landings of 12 to 16 minutes, so nearly an hour of the queue. Section 3.19 says of 597, 602 and 603 that others were a few minutes from ready. That is wrong: the three were ready together.
- **A threshold of two is a question for Tim.** It would keep every other rule: at most four, no common file, never Lean with Agda, ten batches, the stop rules. Nobody would wait for company. A red batch of two costs at most two further runs. With at most four Agda studies under way at a time, four ready ones at once will be rare, and the last five batches may never form.
- **Lean changes still go one at a time.** 632, 634, 636 and 639 each edit `Audit/InventoryExamples.lean`, so none could share a landing. Three of them conflicted with `main` in the generated lists after the one before, and the queue regenerated the lists. 633, 635 and 640 change what the audit reads and go alone by rule. REPORT-I36 estimates what sharing those lists would give: a backlog of Lean changes alone would wait 148 minutes at the median instead of 222.
- **A download that hangs isn't covered by 617.** After 635, one job of `main`'s own run waited 30 minutes for the build store (600 MB) without a byte arriving, until the job's limit stopped it. 617 repeats a download that is refused. This one was accepted and then stood still, inside GitHub's own download action. Nothing waited for that run, because later runs of `main` were green. It was noticed two and a half hours later, from the queue's line "no verdict"; the job run again was green.
- **Two runs were lost to a refused download** (503), of 633 and of 634, both before 617 was in their base. None has been refused since.
- **A self-test failed at random.** `scripts/early_build.py` read its clock after deleting a build tree, so a slow deletion counted as building time. 647 lost a run to it. 648 repairs it, with a test in which the deletion takes a second.
- **A restart of the pilot forgets which change it was testing.** To add 647 to its list the integrator restarted it while 648's last run was under way. It then chose 647, whose checks were green, and refreshed it for nothing. 648 landed first after a second restart, and 647 was refreshed again. That cost 647 about ten minutes, and the chance to share a landing with 649. The integrator now adds a change only between two landings.
- **Early builds: 3 of 3 predicted exactly and used**, 19 of 19 with 3.19. No red, late or unused one has come yet, so the judgement that L9 asks for is still open.
- **State of the trial.** Five batches are left. The queue is empty, and no further packages are planned.

### 3.21 The round of PRs 653 and 654, and the end of the trial of batches (25 and 26 December), from the API

`scripts/merge-log.py 652 656 657 659 658 661 663 662 664 670 669 665 666 660 667 668 671 674 676 678 673 677 683 684 680 682 675 686 687 688 690`. 31 changes. The packages of PRs 653 and 654 but for REP33 (#693), which came later, and #686, the limit on downloads from I42; 652, 669, 673 and 690 are the integrator's own. `scripts/batch_pilot.py` landed all of them. Tim merged the plans 653, 654, 692 and 691. The script's lines on when a change was held and released are left out here.

| PR | opened | ready | selected | refresh | landed | first ready to landing | ready to landing | overtaken by | last gate | last gate to landing | before readiness | waiting for a prerequisite | waiting for the front | waiting for main's run | idle before the refresh | conflict resolution | refresh run queued | refresh run | a gate other than the build | idle after the last gate | held | runner min | superseded runs min | of them unused | landing run |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 652 | 19:09 | 19:11 | 19:11 | - (none) | 19:12 | 1 | 1 | - | all green | 1.1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 51834282558 (1 min) |
| 656 | 20:23 | 20:37 | 20:37 | - (none) | 20:39 | 2 | 2 | - | all green | 2.3 | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 54 | 0 | 0 | 51843004361 (14 min) |
| 657 | 20:26 | 20:35 | 20:39 | 20:41 (clean) | 20:49 | 14 | 14 | 656 | all green | 0.8 | 9 | 0 | 4 | 0 | 2 | 0 | 0 | 7 | 0 | 1 | 0 | 19 | 22 | 0 | 51845140493 (7 min) |
| 659 | 20:35 | 20:44 | 20:49 | 20:51 (clean) | 21:02 | 18 | 18 | - | all green | 0.8 | 9 | 0 | 5 | 0 | 2 | 0 | 0 | 10 | 0 | 1 | 0 | 23 | 22 | 0 | 51846319356 (10 min) |
| 658 | 20:32 | 20:46 | 21:02 | 21:04 (clean) | 21:17 | 31 | 31 | - | all green | 1.1 | 15 | 0 | 16 | 0 | 2 | 0 | 0 | 12 | 0 | 1 | 0 | 51 | 61 | 0 | 51847751524 (12 min) |
| 661 | 20:39 | 20:48 | 21:17 | - (none) | 21:32 | 44 | 44 | - | all green | 44.1 | 10 | 0 | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 15 | 0 | 22 | 0 | 0 | 51844841646 (10 min) |
| 663 | 20:56 | 21:04 | 21:32 | 20:56 (clean) | 21:32 | 29 | 29 | - | all green | 28.9 | 8 | 0 | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 51846864435 (7 min) |
| 662 | 20:42 | 20:51 | 21:32 | 21:38 (regenerated) | 21:48 | 57 | 57 | 661 | all green | 0.8 | 9 | 0 | 41 | 0 | 6 | 0 | 0 | 9 | 0 | 1 | 0 | 23 | 23 | 0 | 51851789170 (9 min) |
| 664 | 20:58 | 21:08 | 21:48 | - (none) | 21:59 | 52 | 52 | - | all green | 51.9 | 9 | 0 | 41 | 0 | 0 | 0 | 0 | 0 | 0 | 11 | 0 | 22 | 0 | 0 | 51847095976 (9 min) |
| 670 | 21:20 | 21:28 | 21:59 | - (none) | 21:59 | 32 | 32 | - | all green | 31.5 | 7 | 0 | 32 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 22 | 0 | 0 | 51849735003 (7 min) |
| 669 | 21:20 | 21:27 | 21:59 | 22:02 (clean) | 22:10 | 43 | 43 | 664 | all green | 0.6 | 6 | 0 | 33 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 21 | 58 | 0 | 51854482709 (8 min) |
| 665 | 21:00 | 21:11 | 22:11 | 21:00 (clean) | 22:26 | 75 | 75 | 664 | all green | 74.8 | 12 | 11 | 50 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 0 | 52 | 0 | 0 | 51847239653 (12 min) |
| 666 | 21:01 | 21:14 | 22:26 | 21:01 (clean) | 22:26 | 72 | 72 | 664 | all green | 72.0 | 13 | 11 | 61 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 52 | 0 | 0 | 51847463522 (13 min) |
| 660 | 20:36 | 21:21 | 22:26 | 22:28 (clean) | 22:38 | 113 | 77 | 664 | all green | 0.5 | 45 | 11 | 55 | 0 | 2 | 0 | 0 | 9 | 0 | 0 | 0 | 24 | 46 | 0 | 51857548879 (9 min) |
| 667 | 21:07 | 21:22 | 22:38 | 22:40 (clean) | 22:56 | 94 | 94 | 664 | all green | 1.1 | 15 | 11 | 66 | 0 | 2 | 0 | 0 | 15 | 0 | 1 | 0 | 56 | 56 | 0 | 51858881522 (15 min) |
| 668 | 21:09 | 21:27 | 22:56 | 22:57 (regenerated) | 23:07 | 100 | 100 | 664 | all green | 1.0 | 18 | 11 | 78 | 0 | 1 | 0 | 0 | 9 | 0 | 1 | 0 | 22 | 42 | 0 | 51860789495 (9 min) |
| 671 | 21:20 | 21:34 | 23:07 | - (none) | 23:23 | 109 | 109 | - | all green | 109.3 | 14 | 11 | 82 | 0 | 0 | 0 | 0 | 0 | 0 | 17 | 0 | 56 | 0 | 0 | 51849739949 (14 min) |
| 674 | 21:28 | 21:40 | 23:23 | - (none) | 23:23 | 104 | 104 | - | all green | 103.8 | 11 | 11 | 93 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 50 | 0 | 0 | 51850663446 (11 min) |
| 676 | 21:32 | 21:46 | 23:23 | - (none) | 23:23 | 98 | 98 | - | all green | 97.8 | 14 | 11 | 87 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 57 | 0 | 0 | 51851035444 (14 min) |
| 678 | 21:48 | 22:03 | 23:23 | 21:48 (clean) | 23:23 | 81 | 81 | - | all green | 80.8 | 15 | 0 | 81 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 58 | 0 | 0 | 51852927270 (15 min) |
| 673 | 21:23 | 21:38 | 23:23 | 23:26 (clean) | 23:42 | 124 | 124 | 671 | all green | 1.2 | 15 | 0 | 105 | 0 | 2 | 0 | 0 | 15 | 0 | 1 | 0 | 76 | 75 | 0 | 51864059719 (15 min) |
| 677 | 21:33 | 21:41 | 23:42 | 23:44 (regenerated) | 23:54 | 132 | 132 | 671 | all green | 1.0 | 8 | 11 | 110 | 0 | 2 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 21 | 0 | 51866090682 (8 min) |
| 683 | 22:24 | 22:38 | 23:54 | - (none) | 00:08 | 90 | 90 | - | all green | 90.1 | 13 | 0 | 76 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 0 | 53 | 0 | 0 | 51857115836 (13 min) |
| 684 | 22:47 | 23:02 | 00:08 | - (none) | 00:08 | 65 | 65 | - | all green | 65.1 | 15 | 0 | 65 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 58 | 0 | 0 | 51859696337 (15 min) |
| 680 | 22:01 | 22:25 | 00:08 | - (none) | 00:08 | 103 | 103 | - | all green | 103.0 | 24 | 0 | 103 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 57 | 55 | 0 | 51855459872 (15 min) |
| 682 | 22:16 | 22:29 | 00:08 | - (none) | 00:08 | 99 | 99 | - | all green | 98.8 | 12 | 0 | 99 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 54 | 0 | 0 | 51856211114 (12 min) |
| 675 | 21:31 | 22:31 | 00:08 | 00:10 (clean) | 00:20 | 109 | 109 | 680 | all green | 0.7 | 60 | 0 | 97 | 0 | 2 | 0 | 0 | 10 | 0 | 1 | 0 | 22 | 48 | 0 | 51868882724 (10 min) |
| 686 | 23:11 | 23:32 | 00:20 | 00:21 (clean) | 00:37 | 65 | 65 | - | all green | 0.6 | 21 | 0 | 48 | 0 | 1 | 0 | 0 | 15 | 0 | 1 | 0 | 78 | 152 | 0 | 51870118429 (15 min) |
| 687 | 23:21 | 23:33 | 00:37 | 00:38 (clean) | 00:54 | 80 | 80 | - | all green | 3.8 | 12 | 0 | 63 | 0 | 2 | 0 | 0 | 12 | 0 | 4 | 0 | 20 | 44 | 0 | 51872541786 (7 min) |
| 688 | 23:52 | 00:00 | 00:54 | 00:55 (clean) | 01:04 | 63 | 63 | - | all green | 0.9 | 8 | 0 | 54 | 0 | 1 | 0 | 0 | 8 | 0 | 1 | 0 | 22 | 21 | 0 | 51873930005 (8 min) |
| 690 | 00:23 | 00:37 | 01:04 | 01:05 (clean) | 01:13 | 36 | 36 | - | all green | 1.1 | 14 | 0 | 26 | 0 | 1 | 0 | 0 | 7 | 0 | 1 | 0 | 20 | 77 | 0 | 51875010855 (7 min) |

Landings: 31 (targets N3: median 15, nine in ten within 45).
- from the first readiness to landing: median 72.0 min, longest 132, within 45 minutes 10 of 31
- from the latest readiness to landing: median 72.0 min, longest 132, within 45 minutes 10 of 31
- from the latest readiness (the wait for a planned prerequisite left out) to landing: median 64.7 min, longest 124, within 45 minutes 10 of 31
- overtakes: 11, most of one change 1
- PR 657: overtaken by 656: UNEXPLAINED
- PR 662: overtaken by 661: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 669: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 665: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 666: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 660: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 667: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 668: overtaken by 664: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 673: overtaken by 671: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 677: overtaken by 671: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- PR 675: overtaken by 680: a batch that it doesn't fit: it waits for one landing, as it would for the oldest member alone
- last gate to landing: median 2.3 min, slowest 109.3; the last gate was all green 31 times
- before readiness: median 12.6 min, slowest 60
- waiting for a prerequisite: median 0.0 min, slowest 11
- waiting for the front: median 54.6 min, slowest 110
- idle before the refresh: median 0.0 min, slowest 6
- refresh run: median 0.0 min, slowest 15
- idle after the last gate: median 0.8 min, slowest 17
- ready queue: at most 14; busy 4.6 h; landings per busy hour 6.67
- runner minutes per landing (the jobs' durations): on the landing head, median 24; on superseded heads, median 21, slowest 152; of these on heads that no review and no check refers to, 0 in all
- PR 663: refreshed (clean) at 20:56, before its selection at 21:32
- PR 665: refreshed (clean) at 21:00, before its selection at 22:11
- PR 666: refreshed (clean) at 21:01, before its selection at 22:26
- PR 678: refreshed (clean) at 21:48, before its selection at 23:23
- PR 687: 2 refreshes after selection (main moved during integration)

| change | front | tree as predicted | the early build | look-up / wait / fetch / unpack, s | modules compiled: early / ordinary / after it | the run's build, min | to its verdict, min | early build's runner min | main's own run, runner min | start of the race to its verdict, s | ordinary builds of the same tree, s | saved by estimate, min |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 686 | 675 | yes | used | 4 / - / 17 / 4 | 0 / 0 / 0 | 3.0 | 15 | 3 | verified, 76 | 122 | - | -0.2 |
| 687 | 686 | yes | used | 3 / - / 6 / 9 | 17 / 0 / 0 | 3.1 | 7 | 5 | verified, 22 | 122 | 253 | +2.2 |
| 688 | 687 | yes | used | 4 / - / 27 / 17 | 17 / 0 / 0 | 3.1 | 8 | 5 | verified, 21 | 96 | 200 | +1.8 |
| 690 | 688 | yes | used | 4 / - / 7 / 21 | 0 / 0 / 0 | 2.6 | 7 | 4 | pending, 7 | 91 | - | +0.6 |

Early builds: 4 with a run to serve, 1 without one. Predicted exactly: 4 of 4, and but for documents 0. There when wanted: 4 of 4. Used: 4 of 4.
Saved, signed, by estimate: +4.4 min in all, for 22 runner minutes of early builds, 5 of them for no run.
By one clock, against ordinary builds of the same tree on other machines (2 pairs): from +3.9 to +3.9 min.
To be judged after 10 pairs with the tree as predicted, a red, a late and an unused one among them (L9): 4 so far, no red and no late and no unused one; replays aren't counted.

| work of the landing's build | run's start to the last required check, s | before the build job, s | `Build` step, s | after the build job, s | modules compiled | seconds of work | modules in common with 661 | speed factor | work at that machine's speed, s |
|---|---|---|---|---|---|---|---|---|---|
| 652 | 84 | - | - | - | - | - | - | - | - |
| 656 | 840 | - | - | - | - | - | - | - | - |
| 657 | 434 | 22 | 118 | 220 | 0 | 0 | 0 | - | - |
| 659 | 589 | 37 | 221 | 262 | 17 | 234 | 17 | - | - |
| 658 | 744 | - | - | - | - | - | - | - | - |
| 661 | 582 | 32 | 235 | 260 | 20 | 261 | 20 | - | - |
| 663 | 448 | 20 | 88 | 273 | 0 | 0 | 0 | - | - |
| 662 | 555 | 20 | 230 | 225 | 17 | 247 | 17 | - | - |
| 664 | 558 | 20 | 223 | 251 | 19 | 237 | 17 | - | - |
| 670 | 444 | 31 | 87 | 242 | 0 | 0 | 0 | - | - |
| 669 | 459 | 22 | 115 | 252 | 0 | 0 | 0 | - | - |
| 665 | 689 | - | - | - | - | - | - | - | - |
| 666 | 753 | - | - | - | - | - | - | - | - |
| 660 | 551 | 18 | 224 | 229 | 17 | 234 | 17 | - | - |
| 667 | 884 | - | - | - | - | - | - | - | - |
| 668 | 512 | 18 | 179 | 243 | 17 | 197 | 17 | - | - |
| 671 | 819 | - | - | - | - | - | - | - | - |
| 674 | 667 | - | - | - | - | - | - | - | - |
| 676 | 844 | - | - | - | - | - | - | - | - |
| 678 | 879 | - | - | - | - | - | - | - | - |
| 673 | 894 | 32 | 89 | 720 | 0 | 0 | 0 | - | - |
| 677 | 509 | 30 | 182 | 231 | 17 | 191 | 17 | - | - |
| 683 | 786 | - | - | - | - | - | - | - | - |
| 684 | 916 | - | - | - | - | - | - | - | - |
| 680 | 874 | - | - | - | - | - | - | - | - |
| 682 | 737 | - | - | - | - | - | - | - | - |
| 675 | 570 | 32 | 231 | 242 | 17 | 243 | 17 | - | - |
| 686 | 910 | 22 | 122 | 706 | 0 | 0 | 0 | - | - |
| 687 | 443 | 17 | 93 | 252 | 0 | 0 | 0 | - | - |
| 688 | 462 | 21 | 95 | 253 | 0 | 0 | 0 | - | - |
| 690 | 446 | 28 | 91 | 261 | 0 | 0 | 0 | - | - |

The speed factor is the ratio of the seconds that the modules in common with 661 took, above 1 for a slower machine; none is given for fewer than 100. Whether people wait less is read from the clock at the last required check; whether a change is to blame, from the seconds of work (I23 Y5, Y6).

| every landing | opened | landed | opening to landing | first ready to landing | |
|---|---|---|---|---|---|
| 652 | 19:09 | 19:12 | 3 | 1 | alone |
| 653 | 20:02 | 20:06 | 4 | 0 | conflict, alone, not in the series |
| 656 | 20:23 | 20:39 | 16 | 2 | - |
| 657 | 20:26 | 20:49 | 23 | 14 | - |
| 659 | 20:35 | 21:02 | 27 | 18 | - |
| 658 | 20:32 | 21:17 | 46 | 31 | - |
| 661 | 20:39 | 21:32 | 54 | 44 | - |
| 663 | 20:56 | 21:32 | 36 | 29 | - |
| 662 | 20:42 | 21:48 | 66 | 57 | - |
| 664 | 20:58 | 21:59 | 61 | 52 | - |
| 670 | 21:20 | 21:59 | 39 | 32 | - |
| 669 | 21:20 | 22:10 | 50 | 43 | - |
| 665 | 21:00 | 22:26 | 86 | 75 | - |
| 666 | 21:01 | 22:26 | 85 | 72 | - |
| 660 | 20:36 | 22:38 | 122 | 113 | conflict |
| 667 | 21:07 | 22:56 | 109 | 94 | - |
| 668 | 21:09 | 23:07 | 118 | 100 | - |
| 671 | 21:20 | 23:23 | 123 | 109 | - |
| 674 | 21:28 | 23:23 | 115 | 104 | - |
| 676 | 21:32 | 23:23 | 112 | 98 | - |
| 678 | 21:48 | 23:23 | 95 | 81 | - |
| 673 | 21:23 | 23:42 | 139 | 124 | - |
| 677 | 21:33 | 23:54 | 140 | 132 | - |
| 680 | 22:01 | 00:08 | 127 | 103 | - |
| 682 | 22:16 | 00:08 | 111 | 99 | - |
| 683 | 22:24 | 00:08 | 103 | 90 | - |
| 684 | 22:47 | 00:08 | 80 | 65 | - |
| 675 | 21:31 | 00:20 | 169 | 109 | conflict |
| 686 | 23:11 | 00:37 | 85 | 65 | - |
| 687 | 23:21 | 00:54 | 93 | 80 | - |
| 688 | 23:52 | 01:04 | 72 | 63 | - |
| 690 | 00:23 | 01:13 | 50 | 36 | - |

- Every landing (32), from opening to landing: median 84.9 min, longest 169
- Every landing (32), from the first readiness to landing: median 68.6 min, longest 132, within 45 minutes 11 of 32
- The series (31), from opening to landing: median 85.3 min, longest 169
- The series (31), from the first readiness to landing: median 72.0 min, longest 132, within 45 minutes 10 of 31

The pilot's own figures for its last five batches (`scripts/batch_pilot.py --report`). They landed as #672, #679, #681, #685 and #689:

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #661, #663 | 25 Dec 21:19 | 13 | 16 | 1 | 1 | 13, 20 | 101 |
| #664, #670 | 25 Dec 21:48 | 11 | 15 | -0 | 1 | 11, 20 | 42 |
| #665, #666 | 25 Dec 22:10 | 15 | 20 | 2 | 1 | 15, 27 | 78 |
| #671, #674, #676, #678 | 25 Dec 23:07 | 16 | 35 | 1 | 1 | 16, 59 | 19 |
| #680, #682, #683, #684 | 25 Dec 23:54 | 14 | 37 | -2 | 1 | 14, 61 | -8 |

Reading it:

- **The trial is over.** Ten batches, 30 changes, no red run: 134 minutes of the queue, against about 389 one after the other. The five batches of this round took 69 of them, against about 187. A further member cost between minus 8 and 101 seconds, under the limit of 180.
- **Tim's decision (26 December, 00:17 UTC): a standing rule without the limit of ten**, with the other rules and the stop rules as they are (#690), and Lean changes may share a landing too, once that is built and tested. Never Lean with Agda.
- **Two that fit are enough since 22:10** (Tim, 25 December, 20:07; #669). Batches 6 and 7 were still made under the rule of four ready changes, of which two fitted.
- **The wait went up, and so did the rate.** 6.7 changes landed per busy hour, against 4.8 in 3.20. But the median from the first readiness to landing is 72 minutes, against 43. Thirteen Agda and thirteen Lean packages came, most of them within an hour and a half, so the longest queue was 14, against 8, and the Lean ones went one at a time.
- **A change may be passed only once, and that costs a batch now and then.** 667 went alone at 22:40 though six Agda changes were ready: a batch would have passed 668 a second time.
- **The tool closed a pull request that wasn't its own.** #655 was closed twice, at 20:19 and 21:17. At its start the tool closes what is left of its own batches, and it took every branch whose name begins with `claude/batch-` for one; #655's was `claude/batch-of-two`. The integrator first told Tim that none of us had closed it, which was wrong. Tim had it reopened, and the same commit landed as #669. Since #673 the tool matches only the names that it makes: `claude/batch-` and sixteen hexadecimal digits.
- **The queue stopped by itself at 00:49, as it should.** The run on `main` after #692 failed because `release.lean-lang.org` couldn't be reached. `elan` makes that download itself, so the repeated tries of #617 don't cover it. The failed job was run again and was green three minutes later.
- **What the Lean changes share.** All 85 Lean landings since 24 December that added an example edited `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean`, both computed from other files. Without these and `Cleap/Bridge/E5Fixtures.lean`, 72% of the pairs at most eight landings apart share no file. Tim, 26 December: "A good principle is to not store derived files in revision control." At 01:18 UTC he chose that the build writes them (step I43, #695).

### 3.22 The rounds of PRs 691 and 692 to 975 and 976, by shared landings (26 and 27 December), from the API

`scripts/merge-log.py`, run once for the 145 changes from #692 to #813 and once for the 94 from #864 to #959, in landing order. 239 changes landed between 26 December 00:41 and 27 December 02:38 UTC, all by `scripts/batch_pilot.py` but for a few documents that were merged by hand. They are the packages of eight rounds of plans (#691 and #692; #724 and #726; #753 and #754; #811 and #813; #866 and #867; #927 and #928; #975 and #976, in part) and the integrator's own changes. The script's table has a line of 26 columns for each change. It isn't copied here, since anyone can compute it again: its input is the numbers in the table of groups below and in the list of changes that landed alone.

| | 3.21 | now |
|---|---:|---:|
| changes | 31 | 239 |
| first ready to landing, median, min | 72 | 191 |
| the same, longest, min | 132 | 626 |
| landed within 45 min of the first readiness | 10 of 31 | 19 of 239 |
| ready changes in the queue, at most | 14 | 45 |
| runner minutes on the landing head, median | 24 | 26 |

The longest waits have causes of their own. #808 (626 minutes) waited for Tim's word, #813 (419) for #811, #847 (477) was joined with `main` and reviewed again, and #884 (413) came back from the red group.

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #699, #700 | 26 Dec 02:12 | 15 | 22 | -0 | 1 | 15, 29 | -7 |
| #701, #704, #705 | 26 Dec 02:52 | 16 | 33 | -0 | 1 | 16, 50 | -9 |
| #706, #707, #717, #721 | 26 Dec 03:49 | 18 | 38 | 5 | 1 | 18, 63 | 27 |
| #709, #711, #710, #712 | 26 Dec 04:08 | 14 | 25 | 4 | 1 | 14, 42 | 41 |
| #714, #713, #716, #719 | 26 Dec 04:22 | 13 | 28 | 2 | 1 | 13, 48 | 20 |
| #720, #723, #722, #727 | 26 Dec 05:14 | 14 | 27 | 2 | 1 | 14, 42 | 48 |
| #725, #729, #731, #736 | 26 Dec 05:29 | 22 | 44 | 3 | 1 | 22, 69 | 56 |
| #730, #734, #735, #742 | 26 Dec 05:52 | 13 | 27 | 2 | 1 | 13, 44 | 50 |
| #741, #718, #744, #743 | 26 Dec 06:06 | 21 | 36 | 5 | 1 | 21, 61 | 51 |
| #740, #737, #749, #747 | 26 Dec 06:51 | 14 | 25 | 4 | 1 | 14, 43 | 54 |
| #748, #745, #738, #751 | 26 Dec 07:05 | 22 | 42 | 8 | 1 | 22, 68 | 42 |
| #755, #733, #750, #759 | 26 Dec 07:34 | 13 | 25 | 3 | 1 | 13, 40 | 46 |
| #752, #757, #758, #762 | 26 Dec 07:48 | 22 | 39 | 3 | 1 | 22, 55 | 48 |
| #760, #761 | 26 Dec 08:11 | 19 | 17 | 8 | 1 | 19, 23 | 435 |
| #768, #767, #765, #772 | 26 Dec 09:22 | 24 | 40 | 10 | 1 | 24, 66 | 37 |
| #771, #773, #770, #778 | 26 Dec 09:46 | 15 | 27 | 3 | 1 | 15, 43 | 47 |
| #779, #774, #786, #788 | 26 Dec 10:02 | 15 | 29 | 4 | 1 | 15, 45 | 55 |
| #777, #776 | 26 Dec 10:18 | 20 | 28 | 1 | 1 | 20, 37 | 129 |
| #780, #782, #784 | 26 Dec 10:53 | 20 | 39 | 0 | 1 | 20, 56 | 64 |
| #791, #789, #794, #796 | 26 Dec 11:39 | 13 | 27 | 2 | 1 | 13, 42 | 36 |
| #792, #793, #799, #800 | 26 Dec 11:52 | 18 | 46 | 1 | 1 | 18, 70 | 50 |
| #797, #804, #816, #817 | 26 Dec 12:12 | 15 | 31 | 3 | 1 | 15, 47 | 59 |
| #801, #803 | 26 Dec 12:27 | 23 | 24 | 8 | 1 | 23, 32 | 83 |
| #812, #815, #822, #826, #828, #834, #829, #836 | 26 Dec 13:42 | 24 | 82 | 5 | 1 | 24, 155 | 7 |
| #818, #819, #820, #823, #825 | 26 Dec 14:06 | 13 | 33 | 2 | 1 | 13, 55 | 15 |
| #827, #831, #833, #832, #835, #837, #840, #851 | 26 Dec 14:39 | 14 | 52 | 2 | 1 | 14, 91 | 16 |
| #839, #838, #842, #843, #844, #845 | 26 Dec 14:54 | 22 | 66 | 5 | 1 | 22, 112 | 17 |
| #852, #853, #854, #859, #860, #862 | 26 Dec 15:50 | 23 | 66 | 6 | 1 | 23, 112 | 6 |
| #856, #857, #850, #848 | 26 Dec 16:14 | 14 | 28 | 3 | 1 | 14, 44 | 50 |
| #864, #865, #869, #875, #874, #877, #881, #885 | 26 Dec 16:34 | 15 | 63 | 3 | 1 | 15, 118 | 33 |
| #872, #876 | 26 Dec 16:56 | 25 | 34 | 0 | 1 | 25, 42 | 68 |
| #873, #879, #878, #880, #883, #887, #886, #889 | 26 Dec 17:46 | 25 | 121 | 3 | 1 | 25, 211 | 19 |
| #882, #884, #888, #893, #894, #895 (red) | 26 Dec 18:12 | 51 | 43 | 6 | 5 | 51, 82 | - |
| #897, #898, #903, #890, #904, #905, #906, #910 | 26 Dec 19:54 | 15 | 49 | 4 | 1 | 15, 90 | 11 |
| #896, #899 | 26 Dec 20:11 | 24 | 31 | 2 | 1 | 24, 40 | 139 |
| #900, #902, #907, #911, #912, #914, #916, #915 | 26 Dec 20:41 | 22 | 106 | -3 | 1 | 22, 192 | 7 |
| #884, #925, #932, #933, #934, #937, #940, #943 | 26 Dec 22:19 | 15 | 51 | 4 | 1 | 15, 92 | 27 |
| #930, #935, #936, #938, #945, #941, #944, #951 | 26 Dec 22:48 | 37 | 81 | 17 | 2 | 37, 172 | - |
| #950, #942, #956, #962, #964, #965, #967, #963 | 27 Dec 00:36 | 20 | 70 | 1 | 1 | 20, 110 | 38 |
| #951, #952, #948, #953, #954, #958, #955, #957 | 27 Dec 00:57 | 24 | 108 | 1 | 1 | 24, 197 | 32 |


#951 stands in two rows: it was a member of the group formed at 22:48, left it, and landed with the group of 00:57. The changes that aren't in the table landed alone: documents, workflows, the queue's own scripts, the audit's policy, changes near the root, and those that shared a file with an older one.

Reading it:

- **Shared landings carried the load.** 40 groups with 193 places, 782 minutes of the queue against about 3,030 one after the other by the pilot's estimate, so about 37 hours less. 186 changes landed by groups that were green, and 53 alone or after the red group was taken apart.
- **People still wait longer than before.** The median from the first readiness to landing went from 72 minutes to 191, and the target (N3: a median of 15) is out of reach at this rate of supply. About nine changes landed an hour, over 26 hours, against five an hour over six hours in 3.21, and up to 45 were ready at once. The wait is nearly all for the front of the queue: a median of 176 minutes. The gates and the refresh add next to nothing (medians of 0).
- **Up to eight changes in a group** (Tim, 26 December, 08:44 UTC; #806, in force from 13:01). Before, a group took four. The first group of eight took 24 minutes for 155 minutes' worth of changes.
- **Lean changes share too, since the build writes the generated lists** (step I43, #695, 02:52 UTC). Before, nearly every Lean change edited the same two computed files, so Lean changes landed one at a time.
- **One red group, of six Lean changes, at 18:20 UTC.** #884 declared names that `main` already had from another package written at the same time, and `AuditAllImports` imports every module. Each change was green by itself. The tool took the group apart as designed: 51 minutes in five runs, against 82 one at a time by its estimate. Since then the integrator compares the declared names of the waiting Lean changes with `main` and with each other before each Lean group. That takes about 20 seconds, and no later group was red. By rule 5 of `doc/CHECKS.md`, a second red group stops the shared landings until Tim decides.
- **A stop rule fired by a false alarm at 08:33 UTC.** A restart of the integrator's machine was counted as time of the group #760 and #761, so a further member seemed to cost 435 seconds. Tim said to go on (09:20), and the counts began again with a new journal.
- **A formed group can't be changed.** The integrator held #951 back while its group was in test, in order to form a better one. That only dropped #951 and began the test again, which cost about nine minutes. Leaving a released change off the pilot's list was a mistake of the same kind: #917 went alone because of #884.
- **Documents go between two tests** (Tim, 26 December, 22:41 UTC; #979). Until then each plan either waited for its turn or passed older changes and used up the one time that each of them may be passed. That forced landings of single changes.
- **The Agda study jobs grow with the groups.** Each new study costs about 20 seconds in them, and their limit is 30 minutes. A third job came with #847. #1006 makes five of them.

### 3.23 The rounds of PRs 1016 and 1017, by shared landings (27 December), from the API

`scripts/merge-log.py`, run once for the 50 changes that landed from #961 to #1012 and once for the 75 from #1019 to #1115, in landing order. 125 changes landed between 02:38 and 10:54 UTC, all by `scripts/batch_pilot.py`: 111 in the 16 groups below, and 14 alone, which are #1032, #979, #1037, #1033, #1041, #1044, #1055, #1006, #1042, #1113, #1114, #1116, #1122 and #1050. The two lists together were compared with the first-parent history of `main`: no landing is missing. As in 3.22, the script's table of 26 columns isn't copied here.

| | 3.22 | now |
|---|---:|---:|
| changes | 239 | 125 |
| landings an hour | 9 | 15 |
| first ready to landing, median, min | 191 | 213 |
| the same, longest, min | 626 | 367 |
| landed within 45 min of the first readiness | 19 of 239 | 9 of 125 |
| ready changes in the queue, at most | 45 | 52 |
| runner minutes on the landing head, median | 26 | 26 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #961, #966, #968, #971, #972, #984, #988, #989 | 27 Dec 02:38 | 30 | 95 | 4 | 1 | 30, 175 | 41 |
| #969, #974, #973, #977, #978 | 27 Dec 03:09 | 19 | 34 | 9 | 1 | 19, 58 | 69 |
| #981, #982, #983, #986, #985, #991, #994, #996 | 27 Dec 04:18 | 15 | 51 | 4 | 1 | 15, 91 | 31 |
| #997, #1000, #1003, #1002, #1001, #1004, #1007, #1013 | 27 Dec 04:47 | 13 | 54 | 1 | 1 | 13, 106 | 28 |
| #990, #992, #993, #987, #995, #999, #1009, #1008 | 27 Dec 05:36 | 23 | 110 | -3 | 1 | 23, 182 | 32 |
| #1011, #1010, #1012, #1014, #1018 | 27 Dec 06:00 | 38 | 83 | 11 | 1 | 38, 133 | 45 |
| #1019, #1022, #1036, #1034, #1035, #1025, #1040, #1023 | 27 Dec 06:38 | 15 | 48 | 1 | 1 | 15, 81 | 29 |
| #1020, #1024, #1028, #1026, #1027, #1029, #1030, #1038 | 27 Dec 06:54 | 27 | 103 | 7 | 1 | 27, 196 | 29 |
| #1039, #1047, #1069, #1070, #1068, #1074, #1073, #1072 | 27 Dec 07:22 | 22 | 97 | -4 | 1 | 22, 212 | 29 |
| #1043, #1046, #1049, #1054 | 27 Dec 07:45 | 21 | 22 | 12 | 1 | 21, 36 | 61 |
| #1053, #1052, #1051, #1045, #1057, #1058, #1059, #1061 | 27 Dec 08:26 | 14 | 50 | 4 | 1 | 14, 84 | 25 |
| #1060, #1062, #1064, #1063, #1065, #1066, #1081, #1082 | 27 Dec 08:42 | 14 | 48 | 3 | 1 | 14, 91 | 22 |
| #1071, #1076, #1077, #1084, #1083, #1087, #1088, #1089 | 27 Dec 08:57 | 24 | 114 | -16 | 1 | 24, 191 | 15 |
| #1079, #1093, #1090, #1096, #1095, #1097, #1104 | 27 Dec 09:36 | 14 | 56 | 4 | 1 | 14, 87 | 12 |
| #1091, #1092, #1098, #1100, #1099, #1102 | 27 Dec 09:56 | 23 | 93 | -8 | 1 | 23, 145 | 3 |
| #1106, #1108, #1110, #1115 | 27 Dec 10:41 | 12 | 28 | 0 | 1 | 12, 44 | 27 |

Reading it:

- **The queue got shorter.** 47 changes were ready at 03:00 UTC, 52 at the most (05:35), 28 at 08:00 and 12 at 10:00. For the 58 changes that landed before 07:00 the median wait was 258 minutes, for the 67 after it 138. The wait is still nearly all for the front of the queue (a median of 196 minutes), and the target (N3: a median of 15) is met only by what arrives at an empty queue.
- **Every group was green at its first run.** 16 groups took 324 minutes of the queue, against about 1,910 one after the other by the pilot's estimate, so about 26 hours less. The names that the waiting Lean changes declare were compared with `main` and with each other before the Lean groups (3.22 says why).
- **Five study jobs for Agda** (#1006, 05:36 UTC). The slowest job of a group had come to 24 minutes, with a limit of 30. Since then it takes 17 to 19. To land first, #1006 had to pass older changes that had been passed once already, so these were held back for it: #987, #990, #992, #993 and #995 have five of the six longest waits of this section (339 to 367 minutes; the sixth is #1050, below).
- **More jobs for each run need more machines.** An Agda run now starts about 14 jobs. With five such runs at once, the group under test at 06:04 waited 17 minutes for machines, and took 38 minutes in all. Since then the threads open their Agda changes one after the other.
- **Documents went between two tests** (#979, in force since 04:08 UTC). Of the eleven documents in this section, eight landed within 40 minutes of their readiness, two within 50, and #1042 waited for its author and for Tim's word (321 minutes). No other change lost its turn by it.
- **One change was red alone: #1050,** at 08:14 UTC. It changes the messages of `#logic_neg_confirm`, and `M116Tests`, which had landed in the meantime, expects the old ones. Its own run had been green on an older `main`. It was mended, and landed at 10:36. Whoever changes a command's messages should look for them in the tests of `main` and of the waiting changes first; the comparison of names doesn't see such a clash.
- **Restarts cost some time.** The integrator's machine was restarted at 03:24 and 04:05, and each time the pilot had to be started again. Its journal let it go on with the group under test.

### 3.24 The rounds of PRs 1033, 1037, 1147 and 1148, by shared landings (27 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1103 to #1196, in landing order. 67 changes landed between 11:19 and 19:10 UTC, all by `scripts/batch_pilot.py`: 58 in the 15 groups below, and 9 alone, which are #1132, #1144, #1147, #1148, #1140, #1153, #1152, #1154 and #1189. The list was compared with the first-parent history of `main`: no landing is missing. As in 3.23, the script's table of 26 columns isn't copied here.

| | 3.23 | now |
|---|---:|---:|
| changes | 125 | 67 |
| landings an hour | 15 | 8 |
| first ready to landing, median, min | 213 | 53 |
| the same, longest, min | 367 | 265 |
| landed within 45 min of the first readiness | 9 of 125 | 28 of 67 |
| ready changes in the queue, at most | 52 | 17 |
| runner minutes on the landing head, median | 26 | 127 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1103, #1107, #1112, #1111, #1118, #1119, #1123, #1120 | 27 Dec 10:53 | 24 | 99 | -2 | 1 | 24, 172 | 5 |
| #1125, #1124, #1127 | 27 Dec 11:19 | 25 | 43 | 5 | 1 | 25, 64 | 27 |
| #1080, #1128 | 27 Dec 11:49 | 11 | 14 | 2 | 1 | 11, 19 | 26 |
| #1130, #1131, #1134 | 27 Dec 12:01 | 20 | 40 | 0 | 1 | 20, 63 | -6 |
| #1136, #1133 | 27 Dec 12:21 | 26 | 32 | 5 | 1 | 26, 44 | -10 |
| #1139, #1141 | 27 Dec 12:48 | 22 | 34 | -1 | 1 | 22, 45 | -6 |
| #1145, #1146 | 27 Dec 13:57 | 25 | 31 | 6 | 1 | 25, 42 | 24 |
| #1155, #1156 | 27 Dec 15:25 | 12 | 15 | 3 | 1 | 12, 21 | 11 |
| #1149, #1151, #1157, #1158 | 27 Dec 16:00 | 24 | 61 | 2 | 1 | 24, 95 | 22 |
| #1161, #1166, #1165, #1163, #1162, #1167, #1168, #1160 | 27 Dec 16:45 | 14 | 52 | 3 | 1 | 14, 94 | 12 |
| #1164, #1170, #1171, #1175, #1176 | 27 Dec 17:00 | 21 | 71 | -0 | 1 | 21, 114 | 21 |
| #1169, #1172, #1174, #1181 | 27 Dec 17:22 | 16 | 33 | 4 | 1 | 16, 53 | 18 |
| #1177, #1178, #1179, #1182, #1184 | 27 Dec 17:39 | 20 | 64 | -0 | 1 | 20, 108 | 10 |
| #1185, #1187, #1188 | 27 Dec 18:00 | 22 | 43 | 1 | 1 | 22, 68 | 28 |
| #1191, #1192, #1194, #1195, #1196 | 27 Dec 18:45 | 25 | 64 | 4 | 1 | 25, 106 | 5 |

Reading it:

- **The queue kept up with the work.** It was empty at 13:11 UTC, and held 17 ready changes at the most (16:23). The median wait fell from 213 minutes to 53, most of it still for the front of the queue (a median of 40 minutes). Landings an hour are fewer than in 3.23 because fewer changes were ready.
- **Every group was green at its first run.** The 15 groups took 307 minutes of the queue, against about 1108 one after the other by the pilot's estimate, so about 13 hours less.
- **Three of the four longest waits were not the queue's.** #1080 (265 minutes) waited for #1050, which had to be mended first. #1140 (136) and #1149 (130) waited for Tim's answers.
- **A sixth study job for Agda** (#1152, 16:00 UTC). In the four Agda groups after it that were read, the six jobs took between 11 and 18 minutes each, with a limit of 30.
- **Agda changes need more of GitHub's machines.** The median of runner minutes rose from 26 to 127, because most changes of this section are Agda's, and each Agda run starts about 15 jobs. Until 16:47 UTC the threads looked for a free moment themselves and overtook each other. Since then the integrator gives them their turns, in the order in which they asked.
- **One group waited for a late member.** The last group started 9 minutes after the landing before it, so that #1196, whose own run was ending, could join. A landing of its own would have cost about 20 minutes more.

### 3.25 The rounds of PRs 1201 and 1202, by shared landings (27 and 28 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1198 to #1255, in landing order. 46 changes landed between 19:21 UTC on 27 December and 01:10 on 28 December, all by `scripts/batch_pilot.py`: 38 in the 10 groups below, and 8 alone, which are #1198, #1199, #1200, #1203 (with the plans #1201 and #1202), #1205, #1207, #1234 and #1255. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.24 | now |
|---|---:|---:|
| changes | 67 | 46 |
| landings an hour | 8 | 8 |
| first ready to landing, median, min | 53 | 38.5 |
| the same, longest, min | 265 | 72 |
| landed within 45 min of the first readiness | 28 of 67 | 28 of 46 |
| ready changes in the queue, at most | 17 | 13 |
| runner minutes on the change's own last run, median | 127 | 29.5 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1204, #1206, #1208 | 27 Dec 21:01 | 24 | 44 | 3 | 1 | 24, 67 | 26 |
| #1209, #1210, #1211, #1213, #1216, #1215, #1217 | 27 Dec 21:26 | 16 | 45 | 5 | 1 | 16, 79 | 19 |
| #1212, #1214, #1219, #1220 | 27 Dec 21:43 | 29 | 58 | 7 | 1 | 29, 93 | 16 |
| #1221, #1225, #1226, #1227, #1230 | 27 Dec 22:13 | 13 | 35 | 1 | 1 | 13, 56 | 11 |
| #1222, #1224, #1228, #1232, #1233 | 27 Dec 22:27 | 25 | 69 | 2 | 1 | 25, 112 | 5 |
| #1235, #1237 | 27 Dec 22:53 | 24 | 36 | -0 | 1 | 24, 48 | 19 |
| #1239, #1242, #1231 | 27 Dec 23:18 | 13 | 21 | 3 | 1 | 13, 33 | 12 |
| #1240, #1241, #1244, #1245 | 27 Dec 23:46 | 24 | 59 | 2 | 1 | 24, 96 | 4 |
| #1246, #1251 | 28 Dec 00:11 | 16 | 22 | -0 | 1 | 16, 28 | -3 |
| #1248, #1249, #1250 | 28 Dec 00:28 | 25 | 47 | 1 | 1 | 25, 72 | -6 |

Reading it:

- **The wait fell again.** The median went from 53 minutes to 38.5, and no change waited longer than 72. Most of it is still the wait for the front of the queue (a median of 35 minutes): Lean and Agda don't share a landing, so a change that is ready early in a test of the other kind waits for that test and then for its own.
- **Every group was green at its first run.** The 10 groups took 209 minutes of the queue, against about 684 one after the other by the pilot's estimate.
- **A correction to 3.24.** Its row "runner minutes on the landing head" counts each change's own last run. A group's own run (about 134 minutes for an Agda group) isn't in it, there or here (found by step CAF17).
- **The line for Agda's test machines held.** The integrator gave each Agda thread its turn, in the order of asking, with two runs at once and three while a Lean landing was in test. The line was empty by 23:45 UTC.
- **Three changes to what every user of the Lean version gets landed alone:** the repair of `#logic_neg_find` (#1205), the warning for missing brackets (#1234) and the lemma for large requested values (#1255).

### 3.26 The rounds of PRs 1258 and 1259, by shared landings (28 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1256 to #1311, in landing order. 46 changes landed between 01:14 and 10:34 UTC on 28 December, all by `scripts/batch_pilot.py`: 35 in the 10 groups below, and 11 alone, which are #1256, #1257, the plans #1258 and #1259, Tim's approval #1260, #1261, #1262, #1281, #1300, #1306 and #1311. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.25 | now |
|---|---:|---:|
| changes | 46 | 46 |
| landings an hour | 8 | 5 (6 from 03:35 UTC, when the round began) |
| first ready to landing, median, min | 38.5 | 40 |
| the same, longest, min | 72 | 123 |
| landed within 45 min of the first readiness | 28 of 46 | 25 of 46 |
| ready changes in the queue, at most | 13 | 12 |
| runner minutes on the change's own last run, median | 29.5 | 38.5 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1263, #1264 | 28 Dec 04:37 | 22 | 39 | -3 | 1 | 22, 52 | 7 |
| #1265, #1266 | 28 Dec 05:00 | 25 | 33 | 4 | 1 | 25, 44 | 4 |
| #1272, #1274, #1275, #1273 | 28 Dec 05:27 | 14 | 36 | -1 | 1 | 14, 58 | 5 |
| #1269, #1270, #1278 | 28 Dec 05:42 | 24 | 45 | 1 | 1 | 24, 70 | 12 |
| #1277, #1279, #1276, #1267, #1286 | 28 Dec 06:06 | 20 | 35 | 8 | 1 | 20, 60 | 14 |
| #1284, #1291, #1290, #1294 | 28 Dec 06:55 | 15 | 35 | -1 | 1 | 15, 53 | 22 |
| #1282, #1285, #1288, #1287, #1292, #1293, #1296 | 28 Dec 07:11 | 28 | 91 | 5 | 1 | 28, 158 | 23 |
| #1295, #1299 | 28 Dec 07:40 | 32 | 30 | 12 | 1 | 32, 41 | 36 |
| #1297, #1303, #1305 | 28 Dec 08:13 | 25 | 47 | 1 | 1 | 25, 71 | 17 |
| #1301, #1308, #1309 | 28 Dec 09:26 | 16 | 17 | 10 | 1 | 16, 30 | 93 |

Reading it:

- **The median wait stayed about the same, but the longest waits grew.** Most of the wait is still for the front of the queue (a median of 28.5 minutes).
- **The longest wait, 123 minutes, was a chain.** #1299, #1300 and #1301 each contain the one before, so they share files and can't be in one group. Each waited for its predecessor, and Agda landings came in between. A chain like this costs one landing for each link.
- **One test was repeated for a reason outside the change.** The first landing test of #1301 stopped when a self-test job took over 4 minutes to download the build store of 889 MB. The author's thread ran the failed job again, and it passed.
- **Some landings came minutes after their last check.** The pilot's process stops when the integrator's session is idle, and goes on from its journal at the next turn. #1300 landed 17 minutes after its checks were green. The 93 seconds for each further member in the last group come from this too, not from its members. The limit that ends shared landings is 180, so the process should run when a test ends.
- **Every group was green at its first run.** The 10 groups took 221 minutes of the queue, against about 637 one after the other by the pilot's estimate.
- **The Agda studies run in seven jobs since #1262.** In the last landings the slowest job took 20 to 23 minutes, and its limit is 30. Which job is the slowest changes from run to run.

### 3.27 The round of PRs 1314 and 1315, by shared landings (28 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1312 to #1367, in landing order. 47 changes landed between 10:38 and 20:35 UTC on 28 December, all by `scripts/batch_pilot.py`: 38 in the 10 groups below, and 9 alone, which are #1312, #1313, the plans #1314 and #1315, #1316, #1318, #1319, #1350 and #1367. The list was compared with the first-parent history of `main`: no landing is missing. The last change of the round, #1369, isn't in it. The script's table of 26 columns isn't copied here.

| | 3.26 | now |
|---|---:|---:|
| changes | 46 | 47 |
| landings an hour | 5 (6 from 03:35 UTC, when the round began) | 5 (8 from 14:51 UTC, when the round began) |
| first ready to landing, median, min | 40 | 47 |
| the same, longest, min | 123 | 233 |
| landed within 45 min of the first readiness | 25 of 46 | 20 of 47 |
| ready changes in the queue, at most | 12 | 16 |
| runner minutes on the change's own last run, median | 38.5 | 33 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1317, #1320 | 28 Dec 15:43 | 26 | 37 | 2 | 1 | 26, 49 | 22 |
| #1323, #1324, #1325, #1329 | 28 Dec 16:09 | 19 | 30 | 8 | 1 | 19, 52 | 15 |
| #1322, #1321, #1328 | 28 Dec 16:29 | 32 | 46 | 10 | 1 | 32, 74 | 36 |
| #1330, #1327, #1331, #1332, #1339, #1337, #1342, #1340 | 28 Dec 17:02 | 16 | 58 | 1 | 1 | 16, 102 | 19 |
| #1336, #1335, #1333, #1344 | 28 Dec 17:19 | 26 | 67 | -0 | 1 | 26, 107 | 28 |
| #1343, #1345, #1349 | 28 Dec 17:45 | 14 | 27 | -1 | 1 | 14, 41 | 21 |
| #1346, #1347, #1353, #1352 | 28 Dec 18:01 | 26 | 70 | 1 | 1 | 26, 108 | 6 |
| #1354, #1357, #1341 | 28 Dec 18:53 | 17 | 24 | 6 | 1 | 17, 35 | 18 |
| #1356, #1358, #1360, #1362, #1361 | 28 Dec 19:10 | 28 | 73 | 2 | 1 | 28, 126 | 6 |
| #1363, #1365 | 28 Dec 19:39 | 39 | 38 | 15 | 1 | 39, 50 | 858 |

Reading it:

- **More changes arrived at a time, so each waited a little longer.** At 17:01 UTC 16 changes were ready, against 12 at most in the round before. The median wait for the front of the queue was 32 minutes.
- **The longest wait, 233 minutes, had nothing to do with the queue.** #1313 was green at about 11:18 UTC, but the integrator's machine slept until 14:41, and with it the pilot's process.
- **A second sleep ended the shared landings.** The last group was green at 20:04 UTC and landed at 20:19, because the process had stopped again. The rule that stops them at 180 seconds for each further member counts that wait: 858 seconds. It isn't the cost of the group, but the rule says what it says: until Tim decides, changes land one at a time.
- **Every group was green at its first run.** The 10 groups took 243 minutes of the queue, against about 744 one after the other by the pilot's estimate.
- **One Agda study job came close to its limit.** In the group of #1322 `studies6` took 1,700 of its 1,800 seconds, on a machine slower than any recorded before (`doc/trace/CAF6.md`). The studies run in eight jobs since #1350.

### 3.28 The round of PRs 1378 and 1379, by shared landings (28 and 29 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1369 to #1432, in landing order. 54 changes landed between 21:10 UTC on 28 December and 06:34 UTC on 29 December, all by `scripts/batch_pilot.py`: 36 in the 9 groups below, and 18 alone. The first eight, #1369 to #1375, end the round before; six of them carry out choices that Tim made on 28 December. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.27 | now |
|---|---:|---:|
| changes | 47 | 54 |
| landings an hour | 5 (8 from 14:51 UTC, when the round began) | 6 (7 from 00:17 UTC, when the round began) |
| first ready to landing, median, min | 47 | 41 |
| the same, longest, min | 233 | 103 |
| landed within 45 min of the first readiness | 20 of 47 | 32 of 54 |
| ready changes in the queue, at most | 16 | 12 |
| runner minutes on the change's own last run, median | 33 | 32 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1383, #1385, #1386, #1387 | 29 Dec 01:33 | 21 | 33 | 9 | 1 | 21, 58 | 23 |
| #1384, #1388 | 29 Dec 01:55 | 21 | 37 | -4 | 1 | 21, 49 | 11 |
| #1393, #1389, #1395, #1396 | 29 Dec 02:16 | 21 | 42 | 3 | 1 | 21, 68 | 16 |
| #1390, #1391, #1398 | 29 Dec 02:38 | 25 | 51 | -0 | 1 | 25, 81 | 17 |
| #1399, #1400, #1405, #1406, #1403 | 29 Dec 03:04 | 22 | 44 | 9 | 1 | 22, 74 | 30 |
| #1394, #1402, #1404, #1408, #1410 | 29 Dec 03:27 | 23 | 81 | -3 | 1 | 23, 131 | 17 |
| #1413, #1414, #1419, #1421 | 29 Dec 04:23 | 25 | 64 | -1 | 1 | 25, 104 | 13 |
| #1415, #1418, #1420, #1417 | 29 Dec 04:49 | 32 | 44 | 18 | 1 | 32, 61 | 18 |
| #1422, #1423, #1424, #1427, #1429 | 29 Dec 05:21 | 26 | 74 | 2 | 1 | 26, 122 | 12 |

Reading it:

- **Every group was green at its first run.** The 9 groups took 216 minutes of the queue, against about 748 one after the other by the pilot's estimate.
- **The stop rule no longer counts a sleeping machine.** Since #1371 (step I44) the pilot notes when its process wasn't running, and leaves that time out of what a further member costs. Tim chose this on 28 December; the shared landings, which the rule had stopped, went on with it.
- **The longest wait, 103 minutes, was in a line of two kinds.** #1415 was green at 03:37 UTC, then waited for the Agda group under test, for #1409 and #1411, which landed alone, for another Agda group, and for its own group, whose large proofs took 32 minutes.
- **A change built on another open change can't share a landing until it is refreshed.** #1417 held a commit of #1409. Once #1409 was in, #1417 had two merge bases with `main`, so the tool saw files of both languages in it and would have tested it alone. A merge of `main` into its branch cured that; #1425 got the same.
- **The Agda studies run in nine jobs since #1380.** In the five Agda groups the longest study job took between 1,143 and 1,380 of its 1,800 seconds.

### 3.29 The round of PRs 1439 and 1440 (29 and 30 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1433 to #1504, in landing order. 64 changes landed between 06:38 UTC on 29 December and 04:07 UTC on 30 December: 41 in the 9 groups below, and 23 alone. #1486 landed with `scripts/integrate.py`, the others with `scripts/batch_pilot.py`. The first five, #1433 to #1437, came before the round; #1435 to #1438 carry out choices that Tim made on 29 December. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.28 | now |
|---|---:|---:|
| changes | 54 | 64 |
| landings an hour, from the start of the round | 7 (from 00:17 UTC) | 6 (from 18:44 UTC) |
| first ready to landing, median, min | 41 | 62 |
| the same, longest, min | 103 | 247 |
| landed within 45 min of the first readiness | 32 of 54 | 22 of 64 |
| ready changes in the queue, at most | 12 | 18 |
| runner minutes on the change's own last run, median | 32 | 33 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1444, #1445 | 29 Dec 19:21 | 14 | 16 | -0 | 1 | 14, 18 | 55 |
| #1442, #1446, #1448 | 29 Dec 19:49 | 27 | 51 | -1 | 1 | 27, 84 | 26 |
| #1449, #1451, #1454, #1456, #1458 | 29 Dec 20:16 | 28 | 42 | 15 | 1 | 28, 67 | 30 |
| #1452, #1453, #1455, #1459, #1462, #1464 | 29 Dec 20:47 | 31 | 87 | 7 | 1 | 31, 154 | 23 |
| #1461, #1463, #1467, #1470, #1471, #1465, #1472, #1460 | 29 Dec 21:19 | 21 | 68 | 9 | 1 | 21, 117 | 27 |
| #1469, #1473, #1476, #1477, #1479 | 29 Dec 21:59 | 31 | 77 | 5 | 1 | 31, 130 | 22 |
| #1475, #1468, #1478, #1483 | 29 Dec 23:40 | 23 | 38 | 11 | 1 | 23, 65 | 42 |
| #1482, #1484 | 30 Dec 00:20 | 27 | 68 | -23 | 1 | 27, 87 | 70 |
| #1490, #1485, #1492, #1493, #1494, #1497 | 30 Dec 00:58 | 27 | 140 | -15 | 1 | 27, 214 | 16 |

Reading it:

- **Every group was green at its first run.** The 9 groups took 229 minutes of the queue, against about 936 one after the other by the pilot's estimate.
- **`main` lost its stored build, and that cost the most time.** From 20:45 UTC on `main`'s own runs found no store in GitHub's cache: the pull requests' stores, about 950 MB each, had pushed it out of the 10 GB. Each run compiled everything. Two were cut off at 90 minutes, and one lost its machine, which GitHub puts down to CPU or memory. When GitHub reported that one as failed, at 23:08, the queue stopped for 31 minutes, as rule K8 asks, until #1486 (I45) had landed. A build from nothing then took 143 and 147 minutes on the swap space, and one was still cut off at 150 minutes. #1489 (I46) lets a pull request store only what its base lacks, and gives the job 240 minutes.
- **Swap space isn't a full cure.** `main`'s run on #1487 lost its machine all the same, 74 minutes into a build from nothing, and stopped the queue again from 03:21 to 03:34. With `main`'s store back it was green at the second attempt, and so were the other runs without a verdict. The cure is that `main` keeps its store.
- **The longest waits, 238 and 247 minutes, weren't the queue's.** #1438 was held until its thread handed it over with Tim's choice. #1489 waited for #1486, then took one more commit.
- **A change that must go alone can keep a group small.** #1482 and #1484 formed a group of two, because #1489 was ready, had been passed once, and may not be passed a second time.
- **The Agda studies run in eleven jobs since #1496.** With nine, three jobs passed 1,600 of their 1,800 seconds in one evening. One directory, CA25Q, had a proof of 309 seconds; the same statement is now proved in under 6.

### 3.30 The round of PRs 1507 and 1508 (30 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1506 to #1561, in landing order. 47 changes landed between 04:12 and 11:08 UTC: 39 in the 9 groups below, and 8 alone, all with `scripts/batch_pilot.py`. The first, #1506, is the log of the round before. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.29 | now |
|---|---:|---:|
| changes | 64 | 47 |
| landings an hour, from the start of the round | 6 | 7 (from 04:12 UTC) |
| first ready to landing, median, min | 62 | 46 |
| the same, longest, min | 247 | 92 |
| landed within 45 min of the first readiness | 22 of 64 | 23 of 47 |
| ready changes in the queue, at most | 18 | 20 |
| runner minutes on the change's own last run, median | 33 | 33 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1513, #1515, #1514, #1516, #1520, #1522, #1521, #1524 | 30 Dec 05:44 | 21 | 72 | 3 | 1 | 21, 142 | 23 |
| #1510, #1512, #1518, #1517, #1519, #1527, #1528 | 30 Dec 06:06 | 28 | 100 | 2 | 1 | 28, 186 | 31 |
| #1525, #1526, #1529, #1530, #1531, #1536 | 30 Dec 06:35 | 23 | 61 | 5 | 1 | 23, 98 | 20 |
| #1532, #1534, #1535 | 30 Dec 06:59 | 36 | 51 | 11 | 1 | 25, 82 | 21 |
| #1538, #1543, #1545, #1546 | 30 Dec 07:37 | 23 | 51 | 1 | 1 | 23, 73 | 22 |
| #1539, #1540, #1542, #1547, #1548 | 30 Dec 08:01 | 27 | 92 | -3 | 1 | 27, 144 | 16 |
| #1549, #1551 | 30 Dec 08:29 | 34 | 47 | 1 | 1 | 34, 61 | 21 |
| #1553, #1554 | 30 Dec 09:04 | 25 | 39 | 1 | 1 | 25, 54 | 17 |
| #1557, #1558 | 30 Dec 09:30 | 15 | 25 | -3 | 1 | 15, 31 | 7 |

Reading it:

- **Every group was green at its first run.** The 9 groups took 221 minutes of the queue, against about 871 one after the other by the pilot's estimate.
- **`main` was red once, for an outside reason.** On the landing of #1525 to #1536 the job `imports` waited five minutes for its download of the build and was cut off (run 52699093802). The same job was green at its second attempt. The queue stood still from 07:26 to 07:35. The pilot goes on after such a halt only when it is told to (`--resume`), and then lands a group that it has tested without testing it again.
- **A trial held up the other runs.** The first trial of the divided second kernel (step I47) took twelve of the shared machines at once. It was stopped, and the next one takes six at most.
- **The Agda study jobs keep their distance from the limit.** The longest took 1,502 of its 1,800 seconds, with eleven jobs; the others that were looked at stayed under 1,430.
- **A must-fail file can be refused for a wrong reason.** #1556 failed one job because an error message of 300 kB didn't fit into the environment of `grep`: in `agda/scripts/check.sh` the variable `out` has a name that Nix exports. This can only refuse too much. The message was shortened; the variable should get another name in a later change.

### 3.31 The round of PRs 1570 and 1571 (30 and 31 December), from the API

`scripts/merge-log.py`, for the changes that landed from #1562 to #1631, in landing order. 61 changes landed between 11:15 UTC on 30 December and 06:15 UTC on 31 December. The first is the log of the round before, seven are choices of Tim's between the two rounds, and the round itself began at 19:46. 30 landed alone, the others in the shared tests below, all with `scripts/batch_pilot.py`. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.30 | now |
|---|---:|---:|
| changes | 47 | 61 |
| landings an hour, from the start of the round | 7 | 5 (from 19:46 UTC) |
| first ready to landing, median, min | 46 | 78 |
| the same, longest, min | 92 | 234 |
| landed within 45 min of the first readiness | 23 of 47 | 19 of 61 |
| ready changes in the queue, at most | 20 | 23 |
| runner minutes on the change's own last run, median | 33 | 34 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1575, #1578, #1581 | 30 Dec 20:58 | 23 | 33 | 9 | 1 | 23, 55 | 49 |
| #1579, #1585, #1587, #1588, #1590 | 30 Dec 21:42 | 22 | 54 | 1 | 1 | 22, 93 | 31 |
| #1576, #1577, #1580, #1582, #1589, #1593 | 30 Dec 22:56 | 27 | 94 | -1 | 1 | 27, 168 | 25 |
| #1592, #1600, #1604, #1603, #1607, #1608 | 30 Dec 23:25 | 19 | 66 | -8 | 1 | 19, 106 | 27 |
| #1584, #1586, #1594, #1596, #1601, #1602, #1598, #1605 | 30 Dec 23:45 | 29 | 166 | -5 | 1 | 29, 260 | 11 |
| #1606, #1610, #1614 | 31 Dec 00:15 | 29 | 51 | 2 | 1 | 29, 78 | 31 |
| #1615, #1618 (red) | 31 Dec 01:29 | 19 | 10 | 9 | 3 | 27, 26 | - |

Reading it:

- **The waits are longer for two reasons, both of them limits of our own checks.** From 21:21 to 23:25 UTC no Agda package landed, because the first of the two `agda-roots` jobs took 1,675 of its 1,800 seconds on the first run of #1586, and 1,624 on #1605. The queue waited for a division by newer times (#1599). In the three shared tests after it the longer job took at most 1,461 seconds. #1623 adds a third job. Its first landing test ended red at 04:16 UTC, because the new job stood at its limit of 30 minutes; the same commit took 923 seconds when it ran again. Its log couldn't tell a slow machine from a program that stood still, so each of these jobs now says every minute what it does. #1623 landed 234 minutes after it was first ready, the longest wait of the round. In its test the longest part took 1,177 seconds.
- **One shared test was red, the second since the pilot began.** #1615 and #1618 were sound. The list of example modules that the build writes had 1,636 rows with both, and Lean's recursion limit ends one list literal between 1,630 and 1,632 (run 52879227041). #1618 failed alone as well. Since #1626 (step I49) the build writes the list in blocks. By the stop rule no more groups are made after that until Tim decides, so the changes after 01:37 UTC landed one at a time: 12 in 278 minutes.
- **The seven shared tests** took 176 minutes of the queue, against about 786 one after the other by the pilot's estimate. The red one is among them.
- **A must-fail file with a long message can pass now.** #1586 met the fault that 3.30 names; #1611 (step I48) repairs `agda/scripts/check.sh`.
- **The second kernel's trials share the machines.** The third trial was stopped at 20:46 to leave six machines to the round, and started again after it. One start lost its machine after 54 minutes, without a verdict.

### 3.32 The round of PRs 1635 and 1637 (31 December and 1 January), from the API

`scripts/merge-log.py`, for the changes that landed from #1633 to #1695, in landing order. 54 changes landed between 06:23 UTC on 31 December and 04:51 UTC on 1 January. The first three are the log of the round before, the fourteen Agda study jobs (#1632) and the repair of the weekly second kernel (#1634); the round itself began with its first plan at 20:32. 18 landed alone, the others in the shared tests below, which `scripts/batch_pilot.py` made. The list was compared with the first-parent history of `main`: no landing is missing; #1639, a study, is in the history of #1649 and came with it. The script's table of 26 columns isn't copied here.

| | 3.31 | now |
|---|---:|---:|
| changes | 61 | 54 |
| landings an hour, from the start of the round | 5 | 6 (from 20:32 UTC) |
| first ready to landing, median, min | 78 | 76.5 |
| the same, longest, min | 234 | 196 |
| landed within 45 min of the first readiness | 19 of 61 | 13 of 54 |
| ready changes in the queue, at most | 23 | 19 |
| runner minutes on the change's own last run, median | 34 | 36 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1640, #1641 | 31 Dec 21:29 | 29 | 36 | 7 | 1 | 29, 49 | 48 |
| #1642, #1647, #1652, #1654 | 31 Dec 22:00 | 31 | 54 | 8 | 1 | 31, 86 | 30 |
| #1646, #1655, #1656, #1660, #1661, #1662 | 31 Dec 23:39 | 26 | 133 | -9 | 1 | 26, 200 | 30 |
| #1658, #1657, #1650, #1663 | 01 Jan 00:30 | 20 | 63 | -1 | 1 | 20, 93 | 44 |
| #1648, #1665, #1670 | 01 Jan 00:51 | 18 | 38 | -4 | 1 | 18, 60 | 36 |
| #1664, #1666, #1667, #1669, #1673, #1674, #1675, #1676 | 01 Jan 01:09 | 28 | 121 | 3 | 1 | 28, 223 | 14 |
| #1671, #1679, #1680, #1683, #1686 | 01 Jan 01:57 | 22 | 60 | 0 | 1 | 22, 86 | 24 |
| #1687, #1688 | 01 Jan 03:11 | 26 | 37 | 1 | 1 | 26, 50 | 27 |
| #1691, #1692 | 01 Jan 03:37 | 14 | 25 | -4 | 1 | 14, 32 | 20 |

Reading it:

- **Shared landings are on again, with a new count.** After the second red test (3.31) the pilot had stopped making groups. Tim chose "Go on, count anew" on a card at 19:34 UTC on 31 December. As the program's own fourth rule says, it then began a new journal, so the table holds only the groups since that choice. None was red.
- **The nine shared tests** took 214 minutes of the queue for 36 changes, against about 879 one after the other by the pilot's estimate.
- **The changes that landed alone are what the others waited for.** Between 22:33 and 03:11 UTC, eight of them took 148 minutes of the queue: #1643, #1645, #1649, #1653, #1668, #1678, #1682 and #1685. Between 22:31 and 00:05 only three changes landed, while the queue grew to 19. Two of the eight, #1645 and #1678, were ordinary Agda changes: no younger change could join without passing another change a second time.
- **Three of the eight were alone only for a study's script.** #1653, #1682 and #1685 each edit a script of a study that is in `main` already (`scripts/m203/Pieces.lean`, `scripts/rep193/write.py`, `scripts/m197/Trial.lean`). The rule exempts a study's own new scripts, but not an edit of an old one, and counts it as a change to the checks. That was 47 minutes. Whether such an edit may share is a question about the rule, so it is Tim's; nothing is changed here.
- **#1648 waited longest, 196 minutes.** It conflicted with #1643 in the list of reports at the top of `Cleap/Bridge/NegFind.lean`, had to be joined by its author and tested again, and then waited for a group with #1657, one of whose modules it rebuilds.
- **Machines were short at times.** When several runs were open at once, one shared test waited ten minutes for its first machine, and the jobs of one Agda run took up to eleven minutes to start. No job reached its time limit. CAF24 (`doc/reports/REPORT-CAF24.md`) measured these waits over the round and keeps 14 study jobs and three `agda-roots` shares.

### 3.33 The round of PRs 1701 and 1702 (1 and 2 January), from the API

`scripts/merge-log.py`, for the changes that landed from #1696 to #1759, in landing order. 56 changes landed between 04:55 UTC on 1 January and 03:49 UTC on 2 January. The first five are the log of the round before, step I50 (#1697), and two of Tim's choices with their guide change (#1698, #1699, #1700); the round itself began with its first plan at 19:16. 18 landed alone, the others in the shared tests below, all with `scripts/batch_pilot.py`. The list was compared with the first-parent history of `main`: no landing is missing. The script's table of 26 columns isn't copied here.

| | 3.32 | now |
|---|---:|---:|
| changes | 54 | 56 |
| landings an hour, from the start of the round | 6 | 6 (from 19:16 UTC) |
| first ready to landing, median, min | 76.5 | 78 |
| the same, longest, min | 196 | 141 |
| landed within 45 min of the first readiness | 13 of 54 | 13 of 56 |
| ready changes in the queue, at most | 19 | 18 |
| runner minutes on the change's own last run, median | 36 | 37 |

The pilot's own figures (`scripts/batch_pilot.py --report`):

| Batch | Formed (UTC) | Landed after: median, min | One at a time, min | The oldest: later by, min | Runs | The queue's time: batch, one at a time, min | Each further member, s |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| #1704, #1705 | 01 Jan 20:16 | 29 | 39 | 2 | 1 | 29, 51 | 19 |
| #1708, #1711 | 01 Jan 21:11 | 38 | 43 | 9 | 1 | 38, 57 | 94 |
| #1715, #1714, #1716, #1717, #1718, #1719, #1722, #1721 | 01 Jan 21:50 | 30 | 106 | 8 | 1 | 30, 195 | 25 |
| #1709, #1713, #1723, #1725, #1727 | 01 Jan 22:21 | 40 | 124 | -2 | 1 | 40, 185 | 26 |
| #1720, #1726, #1728, #1729, #1734, #1730, #1735, #1738 | 01 Jan 23:03 | 42 | 95 | 24 | 1 | 42, 185 | 26 |
| #1731, #1733, #1736, #1739, #1740 | 01 Jan 23:46 | 40 | 118 | -6 | 1 | 40, 175 | 22 |
| #1741, #1750 | 02 Jan 00:32 | 20 | 42 | -9 | 1 | 20, 55 | 41 |
| #1744, #1745, #1746, #1748, #1751, #1754 | 02 Jan 01:21 | 47 | 111 | 8 | 1 | 47, 189 | 14 |

Reading it:

- **The 8 shared tests** took 286 minutes of the queue for 38 changes, against about 1092 one after the other by the pilot's estimate. None was red.
- **No change of this round was alone for a study's script.** Since step I50 (#1697, Tim's "Yes" of 1 January) an edit of a study's own script may share a landing, unless a check reaches that study. What landed alone was alone for another reason: a plan or a document between two tests, a change to the Agda check or to CI (#1742, #1757), or a Lean change with no second one that fitted.
- **Certificates, not machines, made the longest Lean test.** The group of #1720 took 42 minutes: its build alone ran 27 minutes, against 11 to 14 for the other shared Lean tests, because it checks the large certificates of REP203 and REP205 for the first time. Later builds find them in the store.
- **The Agda groups waited for machines.** GitHub runs 40 of our jobs at once, and an Agda run has 22 long ones. The last long job of an Agda group started 4 and 6 minutes after the first job in the first two groups, and 11, 13 and 20 minutes after it in the later three. So those three took 40, 40 and 47 minutes, against 26 to 28 in 3.32. During the last one three Agda runs were open at once, itself included; the integrator had handed out one turn too many.
- **An outside fault stopped the queue for 15 minutes.** At 21:32 UTC the run of `main` on 6d88d91b (#1707) failed because a download of the stored build stalled for its limit of five minutes. The failed job, run again once, was green, and the queue went on at 21:47. No resolution file was needed.
- **The Agda jobs came near their limit, and were divided again.** In the run of #1751 one study job took 1,573 of its 1,800 seconds and a share of `agda-roots` 1,531. #1757 makes 17 study jobs of 14 and four shares of three; in its landing test, with all packages of the round in `main`, the longest took 1,382 and 1,365 seconds. An Agda run then holds 26 machines in place of 22, so a Lean test beside one finds 14 free in place of 18.
- **The quiet Agda jobs now say how far they are** (#1742, step I51; Tim chose "Add it" on a card on 1 January). A stalled job can be told from a slow one in its log.
- **Three studies of the round became changes to the Lean commands** at Tim's choice on cards of 1 January: #1752 (M218A), #1755 (M217A) and #1759 (M220A). Each landed after its study, alone.

## 4. Summary

Three rounds are logged under the single-integrator rule. 25 code PRs landed: 10 in round 1, 7 in round 2, 8 in
round 3. This meets the 20 PRs and three rounds set for a decision.

Open to merge, median: baseline 25 minutes (37 PRs). Round 1, 136 minutes. Round 2, 65 minutes. Round 3, 69
minutes over seven PRs. PR 254 is left out of round 3: it was held from round 1 and took 840 minutes. The figures
include holds by Tim (241, 245, 258). The baseline recorded no refreshes, queue waits or rebuilds per PR, so only
this measure compares.

Refreshes: 9 over 10 landed PRs in round 1, 5 over 7 in round 2, 8 over 8 in round 3. No PR in rounds 2 and 3 was
refreshed more than once. The baseline had 65 merges of main into branches over three days, with no count per PR.

Approval to landing, median: 22 minutes in round 2, 44.5 minutes in round 3. In round 3 each refresh waited for
`main`'s push run (8 to 26 minutes). Time at the front of the queue had a median of 36 minutes in round 3.

Landing runs: in round 2, four of seven built 350 to 400 of about 700 jobs. In round 3, seven of eight built 0 to
77 jobs, and one (254) built 372. The PRs of the two rounds touched different modules, and a landing run counts
only what changed since the PR's previous run.

Broken `main`: one red incident, 52 minutes, in round 2. Its cause was the cache change, on a path its own landing
run could not exercise. Separately, green runs printed Lean panics from 19:04 (PR 262) to 00:19 (PR 273). CI now
fails on a panic.

Procedure slips in round 3: PR 271 was merged while its memo-equality check was still running. The check passed
later. PR 268 was merged before its thread's last commit arrived. That commit became PR 270.

The rule, the cache policy, the refresh practice, the PR mix and the number of threads all changed in the same
period. Nothing here is attributed to the serial rule or to the cache alone.

One fact holds under both cache policies. A change to a module near the root rebuilds about half the tree, and
that half holds most of the compile time.

Decision (Fable, 21 December): the single-integrator rule stays, one PR at a time; come back to Fable if a round's
median approval to landing passes 60 minutes. The store (CB1) stays. A refresh waits for `main`'s push run unless
the PR that just landed changed no Lean source or build file (lakefile, manifest, toolchain); each skip is logged.
A PR is approved only when every check on its head has completed. The memo-equality check must pass on a PR's
head before approval; it need not be awaited again after a clean refresh that brings no change to its trigger
paths (CM1 in `doc/CHECKS.md`). The question of batching was with Tim; on 21 December he adopted
a bounded trial (`doc/TASK-I8.md`, `doc/integration/PLAN.md` section 6).

Amended by step I7 (K7 of `doc/TASK-I7.md`): a refresh no longer waits for `main`'s push run when the store published for the new base's tree exists (CB2 in `doc/CHECKS.md`). The reason is tree identity: the landed merge commit's tree is the tree the landing run built and checked, so `main`'s run on it verifies nothing new and serves only as a backstop (K8). Where the artifact is missing (expired, a failed upload), the rule above applies as written.
