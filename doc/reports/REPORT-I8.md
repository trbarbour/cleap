# Report: step I8 (two independent changes as one tested candidate): script, eligibility on two days' landings, dry run

21 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I8.md` · Trace `doc/trace/I8.md` · Fable's ruling: addendum "21 December: I8 B2 ruling", `/mnt/project-files/integration/fable-ruling.md`

## 1. Summary

- **I8.2 (the candidate, by script) is done.** It is in `scripts/integrate.py` (`candidate`, `candidate-history`, the pure `admit` and `decide_candidate`), with self-tests for B1/B2, T3 and T4 under CQ1.
- **No candidate lands.** The default is a dry run. `--land` exists for when Tim amends `CLAUDE.md` (I8.1's text is in §5).
- **The finding (T1):** B2 as written admits **none of the 46 consecutive pairs** of 20 December's landings, and none of the 6 pairs since (21 December, to I7's landing).
  - B2's classes are not the main reason.
  - Leaving out the workflow, audit and toolchain classes, only **2 of 46** code pairs avoid every other refusal (shared files, near the root, one depending on the other).
  - The serial queue's work in this project is mostly near-root or interacting changes.
  - Fable kept B2 as written and asked for the finding to go to Tim (§8).
- **T2 (a dry run) waits for Tim's yes** to push a scratch candidate branch, and for two ready changes that B2 admits.
- **I8.3:** split on failure is the B7 path in `decide_candidate`; the self-test T3 covers it.
- **I8.4 (five candidates compared):** not reached, because nothing qualified.
- **I8.5:** the merge queue is described in §6.

## 2. Tests

| Id | Result |
| --- | --- |
| T1 | `scripts/integrate.py candidate-history --since 2026-12-20T00:00Z --until 2026-12-21T00:00Z`: 0 of 46 admitted, each with every reason (§3). 271 is refused as workflow code, and so is 273 (pair #273 + #254 on 21 December). By the import graph, 273 is not near the root. |
| T2 | Not run yet. It needs two ready changes that B2 admits, and Tim's yes to the candidate branch (§7). |
| T3 | Self-test: a candidate with a red check is discarded (B7), also while other checks still run. Each change then goes through the usual queue alone. A live red candidate waits on T2's permission. |
| T4 | Self-test: if either head moves during the run, the candidate is discarded and nothing lands, even when the tip is green. The landing (since `main`'s protection, a merge of the candidate's pull request with its head pinned to the recorded tip; first, a fast-forward push) comes after a final recheck. |

## 3. What B2 refused, and whether it was right

Per pair (20 December, 46 pairs; a pair counts under every reason that applies):

| Reason | Pairs |
| --- | --- |
| audit code (a file that decides what the audit checks or accepts) | 38 |
| workflow code (`.github/**`, `scripts/*.sh|py|lean`) | 37 |
| one change depends on the other (it touches a module in the other's rebuild set) | 32 |
| the two touch a common file | 30 |
| near the root (a rebuild set of at least 250 modules) | 30 |
| documentation only (lands on review alone) | 9 |
| toolchain | 6 |

On 21 December (6 pairs): documentation only 4, near the root 4 (V18 #254 rebuilt 368 modules and V19/V20.0 #275 369), workflow 2, audit 2, a shared file 1, dependence 1.

Whether each refusal was right, decided mechanically per pair (Fable's ruling 3):

- **(a) right:** the heads don't merge cleanly, or both edit one list (30 pairs touch a common file).
- **(b) right by B2:** audit, workflow or toolchain code.
- **(c) right then, not needed now:** only a list edit in a file that has since been generated or made local. The common files were `Cleap/Bridge/AuditAll.lean` before I4a, and `scripts/check-classical.sh` until I9.

Every pair refused by a class alone (no common file, not near the root, no dependence) involves documentation, toolchain or workflow code: #236 + #237 (lakefile, audit) and #272 + #271 (two workflow changes) on 20 December, plus 4 pairs with a docs-only change. None of these refusals is wrong by B2.

Whether an admitted pair would have been green was not run, because none was admitted.

`scripts/test-checks.sh` was edited by 11 of 20 December's landings. Each brief adds its gate's test there. That meets the "revisit" condition of Fable's I4 ruling; it is recorded here and not changed in I8.

## 4. B9's comparison

There are no candidates, so there is no row. The serial baseline after I7, for when a candidate exists:
- PR 282 (M4) was refreshed at 08:45 and landed at 08:52 UTC, all checks green within 7 minutes.
- PR 281's refresh started at 08:53, within a minute of that landing. It restored the store that 282's own run had published for the landed tree, without waiting for `main`'s push run (I7's T3).

At that service time, a candidate saves at most one service time (about 7 minutes) per admitted pair, and costs a discard plus two serial runs when red. With no pair admitted on either day, the trial's expected yield is near zero until the layout changes (I9 and later).

## 5. I8.1: proposed text for `CLAUDE.md` (Tim edits it)

Add after step 5 of "Pull request integration":

> 6. *Trial (step I8), until Tim ends it.* The integrator may test two reviewed PRs as one candidate.
>    - Both must be ready at the same time; a ready PR is never held back to fill a candidate.
>    - `scripts/integrate.py candidate` must admit the pair. It refuses:
>      - workflow code (`.github/**`, `scripts/*.sh`, `*.py`, `*.lean`);
>      - toolchain files;
>      - audit code (the files listed in the script);
>      - a change whose rebuild set has 250 or more modules;
>      - two changes that touch a common file;
>      - a change that touches a module importing one the other changes.
>    - The candidate is the recorded `main` with each head merged in order. The integrator reads its combined diff, then its gates run on a pull request of its own from branch `claude/candidate-A-B`.
>    - If every check on the tip is green and `main`, both heads and the tip are unchanged at a final recheck, the candidate's pull request is merged with its head pinned to the tip; the merge commit has the tip's tree and the recorded `main` as first parent. Both PRs then show as merged.
>    - Otherwise the candidate is discarded and each PR is integrated alone as above.
>    - The trial ends after five candidates, at the first missed check, or at the first tail wait worse than serial.

This text needs two things from Tim: confirmation of the class definitions above, and permission to push `claude/candidate-*` (given once, for the T2 dry run, on 21 December).

## 6. I8.5: GitHub's merge queue (B11), described, nothing changed

**Availability.** GitHub's documentation says merge queues "are available in any public repository owned by an organization, or in private repositories owned by organizations using GitHub Enterprise Cloud". `trbarbour/cleap` is public but owned by a personal account, so it would first have to move to an organization (free for public repositories).

**What the workflow needs:**
- a `merge_group` trigger on `ci.yml`, beside `pull_request`, with the required check (`all green`) reported on the queue's commits;
- the queue enabled by a branch rule (ruleset) on `main` that requires that check (`main` has been protected since 21 December, with `all green` required: the queue would add itself to that rule);
- store keys for the queue's refs: the queue tests temporary branches (`gh-readonly-queue/main/...`), so the build job would look up the published store for the queue base's tree (`HEAD^1`) as for a PR, and save under a queue key. The published-store admission rule (CB2, head landed) holds unchanged, because the queue's commit becomes `main` when it lands.

**What moving to an organization involves** (GitHub's page on transferring a repository):
- Web and git links redirect, and issues, PRs, webhooks, secrets and deploy keys move with the repository. Creating a repository at the old name breaks the redirects.
- GitHub Pages is not redirected.
- The page says nothing of app installations. The Claude and Codex GitHub apps would have to be installed on the organization, and each project's repository setting changed to the new name.
- Branch names and this queue's scripts are unaffected apart from `--repo`.

**How its candidates differ from B3.** The queue merges each entry onto the previous entries (main + 1, main + 1 + 2, ...), tests those cumulative commits concurrently up to a group size, and lands the tested commits. B3 tests only the final tree of two changes, and the intermediate tree is never tested (B5). The queue doesn't apply B2: it batches any changes and relies on removing a failing entry.

**Recommendation.** Don't move until the trial shows candidates are admitted in practice. At today's admission rate (0 of 52 pairs), the queue's grouping would add little, and the organization move has real costs (apps, settings, links). Revisit after a round on I9's layout.

## 7. Decisions and departures

- **Gates through a pull request of the candidate's own** (not a manual dispatch; not a draft, since GitHub refuses to merge a draft and landing merges this pull request): the run gets pull_request semantics with no workflow change. It restores the store published for `main`'s tree, and after a landing, `main`'s push run finds the candidate's own published store. Fable accepted it (ruling 4): `main` only moves forward, so an unchanged `main` at landing means the run's test merge had the tip's tree.
- **Deterministic tip:** the merges carry `main`'s commit date and one identity, so the same three revisions always give the same tip. The integrator reads `git diff main tip` and passes `--read TIP`. The read is logged, and the script checks that the combined diff's paths are exactly the union of the two changes' paths.
- **Branch `claude/candidate-A-B`:** outside this thread's push rule. Tim confirms before the first push (Fable's ruling 4).
- **Near the root = a rebuild set of at least 250 modules**, on the candidate tip's import graph (I9's threshold and script). No definition existed.
- **Classes:** path-based only, per Fable (ruling 1). The exception data and deliberate test subjects count as audit code; pins and the generated lists are data under the overlap rule.
- **Every reason is reported** (Fable 5e), and the log names the untested intermediate tree (`tip^1`), the tested tip, both reviews and the run (B5, B6).

## 8. For Tim

1. **For information:** B2 as written admitted none of 52 pairs across 20 and 21 December. Even without its classes, only 2 of 46 code pairs would have passed the overlap, near-root and dependence rules. The trial's yield depends on I9's layout, and five candidates may be slow to arrive.
2. **To confirm:** the class definitions in §5. (The push of a `claude/candidate-*` branch: Tim allowed one, for the T2 dry run, on 21 December.)
3. **Recommendation on B11:** don't move to an organization for the merge queue yet (§6).
