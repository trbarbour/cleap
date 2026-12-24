# Report: step I27 (could one Lean and one Agda change safely share a run?)

24 December 2026 · Claude for Timothy Barbour · Brief: "I27" in `doc/TASK-LEAN-AFTER-476.md` · Model, tests and replay `scripts/i27/` · Trace `doc/trace/I27.md` · Base: main `c524fd6`

Offline only. The live queue, CI, the routing and the integration rules are unchanged. GitHub was only read.

## 1. Answer

**It can be made safe, with one small gap that the queue has today as well. I recommend not to try it now, because the gain is small.** Tim decides.

- **Safety.** A pair can be tested as one tree, by both full suites, and landed by one merge that brings both changes or neither. In the model only a fully checked, unchanged candidate succeeds (section 4). The gap: GitHub can't make a merge conditional on `main`. If somebody else lands during that one request, the result is a tree that nobody tested. It is noticed and stops the queue, but it isn't prevented. Every landing today has this gap.
- **Gain.** The round of 24 December suited the idea as well as any could: nine Lean and nine Agda packages, ready at about the same time. Under cautious rules three pairs would have formed. The median wait falls from 54 to 48 minutes, and the round ends at the same minute.
- **Bound.** If any Lean change could go with any Agda change, at no cost, the median would be 29 minutes and the round 67 minutes shorter. "Half the wait", as `doc/integration/merge-log.md` 3.17 put it, is this bound and not an expectation.
- **What uses up the gain.** A pair that costs the integrator 8 minutes of its own instead of the 3 assumed, or about one red pair in four.
- **Under today's exclusions there would have been no pair at all.** Each of the nine Lean changes brought measuring scripts or changed an audit list.

## 2. Which pairs are eligible

`eligible` in `scripts/i27/pair.py` gives every reason that applies. A pair needs all of these:

| Condition | From |
| --- | --- |
| One change needs the Lean suite only, the other the Agda suite only | `scripts/change_routes.py` |
| Each has its own green run, a clean review of its head (or of a commit from which only clean refreshes lead to it, as in the queue) and authorisation; no draft, no hold, nothing that blocks it | B1 of step I8 |
| `main` isn't red | K8 |
| One of the two is the change whose turn it is, and nobody waits for a partner | B1; the order of step I11 |
| The other doesn't pass a change that was passed once already | K3 of step I11 |
| No common path, documents included; no conflict with `main` or with each other, not even in a generated list | B2; the brief |
| No workflow, routing, queue, toolchain or audit file; not near the root (250 modules); not the memo comparison's paths | B2, `scripts/integrate.py`; CM1 |
| **New:** not the Agda check's scripts, pin, accepted answers (`agda/expected/`, and the clients' `expected.txt` and `search.txt`) or shared library files | B2 knows no Agda classes |
| Neither was in a pair that was dropped: such a change is tested alone | B7 |

Dependence between the streams needs no graph. No Lean job reads `agda/`, the Agda job checks out nothing else, and the policy's self-test holds the workflow to that. The Lean change's rebuild set is still computed on the pair's tree.

**These rules of today would need a new decision:**

1. `CLAUDE.md`, step 1: one change at a time.
2. The trial of pairs is parked, and `candidate --land` is refused (21 December).
3. `admit` refuses every Agda change, because "there is no build to share". For a mixed pair that isn't the purpose.
4. Every program under `scripts/` keeps its change out. Cautious pairs need an exception for a directory `scripts/<name>/` that the change itself creates and that no workflow, build file or other script names (`own_directories`).
5. The commit "`main` with the Lean change alone" enters the history and was never tested as such (B5). It isn't on `main`'s first-parent line.

## 3. The candidate and its landing

**What it binds** (`Binding`): the base, both heads, both reviews, the combined commit, its tree, and the name of every check that must pass. The names are read from the `ci.yml` of that very tree, 14 today.

**Both suites do run.** Three pieces of evidence:

- In a checkout of the candidate's test merge, the workflow's own policy answers `lean=true, agda=true`, and its verdict is red when any job is skipped, cancelled or failed (`test_both_suites`). The same holds for `main`'s run after the landing.
- The 14 names are exactly those of three recorded runs that needed both suites (51536472123, 51538198092, 51592246449), all successful (`test_required_checks`).
- Those runs took 6.7 to 7.7 minutes and 35 to 36 runner minutes. Their jobs waited 6.5 seconds for a machine at the median and 19 at most. In the landing runs of the round it was 7 and 23, so the larger run didn't wait longer.

**One atomic landing exists.** The candidate is a pull request of its own: the base, then the Lean head, then the Agda head, by two merge commits that name the two pull requests. It is merged once, with its head pinned.

- `main`'s protection asks for a pull request and `all green`. The candidate has both on its own head. No bypass is needed.
- GitHub marks a pull request as merged when its commits become reachable from the base branch through another pull request ([GitHub's documentation](https://docs.github.com/en/pull-requests/reference/pull-request-merges)). So both changes close as merged. **This is documented, but I found no such case among the merged pull requests of this repository.** A trial would have to show it first.
- A direct push of the combined commit would be conditional on `main`, but the protection forbids it without a bypass. Two merges one after the other are out, as the brief says.

Two facts about today's protection, for whoever builds this: it doesn't require a branch to be up to date, and administrators are exempt from it. So the script's own last look is what guards a landing, for a pair and for a single change.

## 4. Tests of the model

`scripts/i27/test_pair.py`, in local repositories that it makes and deletes. All pass, in about 7 seconds.

| The brief asks for | Test | Result |
| --- | --- | --- |
| Movement of the base and of each head; changed review | `test_movement`: 8 kinds of change (also a hold, a finding on the candidate, a red `main`), before each of five steps, with a crash at each of eight points or none: 360 runs | Landed only where the merge came before the change. `main` never holds one change alone |
| Skipped or cancelled suite, missing evidence | `test_evidence`: each of the 14 checks, missing, unfinished, or with each of seven conclusions other than success; evidence about another commit or tree | Never lands |
| Only an unchanged, fully checked candidate succeeds | `test_decision`: all 3,888 combinations of the conditions | It lands in exactly one |
| Conflict | `test_conflict`, `test_eligibility` | No candidate; the reason names the file |
| Partial failure | `test_failure`: one suite red, cancelled or skipped | Dropped for good, even if the check turns green later |
| Restart while a candidate is being dropped | `test_abandoned`: a crash just before or after the withdrawal, then everything green | The decision was written down first, so the candidate isn't published or landed again |
| Independent checks afterwards, no verdict transferred | `test_failure`: the queue's real `decide` is asked about each change | It asks for a run of its own on the current `main` |
| Duplicate delivery and restart | `test_lands`, `test_movement` | One merge, whatever is repeated |
| `main` moves during the merge request itself | `test_interval` | **Not prevented.** It lands untested, is reported as an incident, never as a success, and stops the queue |

These are finite tests of a model with a stand-in for GitHub. They are no proof about GitHub, nor about the code that a trial would use.

## 5. The round replayed

`scripts/i27/replay.py` replays the eighteen changes that needed a suite. It keeps each change's recorded times: when it could be chosen, how long its suite took, and what the queue spent before and after, slips included. Serial service then comes out as recorded, to the second, with the same final tree. The trees of each scenario are really made in git, so conflicts are real and not estimated.

| Minutes | Pairs landed | Median wait | Nine in ten within | Longest | Within 45 | Mean | End of the round after 09:50 | Runner minutes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Serial, as recorded | 0 | 54 | 94 | 103 | 8 of 18 | 53.8 | 197 | 358 |
| Pairs, today's exclusions | 0 | 54 | 94 | 103 | 8 of 18 | 53.8 | 197 | 358 |
| Pairs, cautious | 3 | 48 | 82 | 94 | 9 of 18 | 47.7 | 197 | 356 |
| Bound: any with any, free of cost | 7 | 29 | 45 | 46 | 15 of 18 | 20.7 | 130 | 354 |

Waits are from the latest readiness to the landing. From the first readiness the medians are 76, 76, 68 and 30. (The log's 44 minutes in 3.17 include two documents.)

*Cautious* means the rules of section 2 with the exception in point 4, 3 minutes for each pair to build it, read its difference and open its pull request, and half a minute more for machines. Both figures are my assumptions, varied below.

**Why only three pairs.** The replay formed 460 + 463, 467 + 459 and 464 + 470. The other choices failed for these reasons:

| Reason | Choices refused |
| --- | ---: |
| The Lean change conflicts with `main` in the generated list `Audit/InventoryExamples.lean` | 5 |
| The Lean change edits `Audit/Library.lean`, which is audit policy | 2 |
| The Agda change is the one that changes the Agda check (471, also refused for the conflict) | 1 |

At other times only one stream had a change that was ready: the round ended with three Lean changes and no Agda one. The queue's rule about overtaking never refused a pair here.

**In other rounds pairs would be rarer.** Since the Agda stream began, 38 landings were Lean only. Today's classes leave 3 of them free, the proposed exception 11. Of 22 Agda landings 12 are free. (`scripts/i27/replay.py census`; it looks at each landing alone, not at whether a partner was ready.)

### How far the figures can be trusted

| What is assumed | Mean wait, serial | Cautious | Saved |
| --- | ---: | ---: | ---: |
| As recorded, a pair's own cost 3 min | 53.8 | 47.7 | 6.1 |
| That cost is 0 min | 53.8 | 44.4 | 9.4 |
| 1 min | 53.8 | 45.5 | 8.3 |
| 5 min | 53.8 | 49.9 | 3.9 |
| 8 min | 53.8 | 53.8 | 0 |
| 10 min | 53.8 | 56.6 | -2.8 |
| Runs of a pair wait 2 min for machines | 53.8 | 49.4 | 4.4 |
| The integrator's holds left out | 53.7 | 47.1 | 6.5 |
| Every change could be chosen 5 min later | 58.8 | 52.7 | 6.1 |
| ... or 5 min earlier, not before it was ready | 53.7 | 47.3 | 6.4 |
| No slips: the usual time before each run at most | 50.9 | 45.9 | 5.0 |

What isn't recorded is when a thread told the integrator that its change was ready; the log has only the integrator's hold and its end. The four lines about holds, times and slips cover that. The saving stays between 5.0 and 6.5 minutes.

**Red pairs.** A red pair costs its whole run, and then each of its changes is tested alone, with no other partner either. Every pattern of red and green pairs was replayed (8 of them, with at most three pairs).

| Chance that a pair is red | Mean wait | Chance that the round is slower than serial | Runner minutes |
| ---: | ---: | ---: | ---: |
| 0% | 47.7 | 0% | 356 |
| 5% | 49.0 | 10% | 362 |
| 10% | 50.3 | 19% | 368 |
| 25% | 54.5 | 44% | 386 |
| 50% | 61.8 | 75% | 415 |
| 100% | 77.0 | 100% | 475 |

For scale: since 23 December 16:00, 2 of the 68 runs that followed an ordinary refresh were red. A pair holds two changes, so 5 to 10 percent is a reasonable guess. It is a guess: no pair has ever run.

**Not modelled:** a landing by somebody else during a run, which costs a pair and a single change the same; early builds, which the replay leaves as they were; `main`'s own runs after a landing, of which a pair needs one and not two; and that shorter waits might change when threads finish.

## 6. Recommendation

**Decline a live trial for now.** Six minutes of 54, in the round that suits it best, don't pay for five changes of rule, new code in the script that lands everything, and a rarer path that has to be kept working. The wait comes from testing one change at a time at 9 to 10 minutes each, and three pairs in eighteen landings barely touch that.

**What would change this:** a later round in which both streams have several free changes ready for most of its length. The figure to watch is the share of choices at which a cautious pair existed. `replay.py` gives it for any round once its numbers are in `snapshot.py`.

**If Tim wants a trial anyway,** this is the smallest that I would defend:

- At most five pairs, in one round, under the rules of section 2. The integrator reads each combined difference first, as in step I8.
- First a rehearsal in a scratch repository with the same protection, to see that one merge marks both pull requests as merged.
- **Stop at the first of these:** a red pair; `main` moving during the merge; a pull request that isn't marked merged within five minutes; a required check that is missing or skipped; more than five minutes of the integrator's time for one pair; or a change that lands later than serial service would have landed it.
- Afterwards the queue is serial again until Tim has seen the comparison.

It would also need code: `admit`, `land_candidate` and the record of a landing in `scripts/integrate.py`, and `scripts/merge-log.py`, which counts one pull request for each landing.

## 7. Checks

| Command | Result |
| --- | --- |
| `scripts/i27/test_pair.py` | 13 tests pass |
| `scripts/i27/replay.py`, `scripts/i27/replay.py census` | the figures above, in about 40 and 25 seconds, without network, in a full clone |
| `MYPYPATH=scripts:scripts/i27 python3 -m mypy --strict scripts/i27/*.py` | no errors |
| `scripts/check-trace.sh`, `check-forbidden.sh`, `check-guard-order.sh` | pass |

Left to CI: the Lean suite, which this change needs only because it adds files under `scripts/`. It has no Lean code. CI doesn't run the tests of `scripts/i27/`, since that would be a change to the workflow.

**What is trusted:** the times that GitHub and the integration records give; that a suite takes in a pair as long as it took alone; git's merge as `scripts/integrate.py` calls it.

**Differences from the brief:** none in scope. The merge request's gap (section 4) means that "only an unchanged candidate can succeed" holds for what the model *reports* as success, not for what GitHub could be made to land.
