# CLeaP on Cubical Agda — readiness and outlook

26 December 2026, US Eastern time · [Snapshot 73d6ec9b](https://github.com/trbarbour/cleap/tree/73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422) · [Try the tutorial](GETTING-STARTED-AGDA.md)

**Try it now.** You can compile and run a generated search, change a constraint and ask Agda to check an answer. If your aim is to write a new constraint program without studying the generator, the most valuable next milestone is a supported starter project with a small public interface.

## What works on this revision

| What you might want to do | Evidence and limits |
| --- | --- |
| Run a program with shared choices | [CA11H](reports/REPORT-CA11H.md) generates and executes the bounded coin problem. The source relation, order and exhaustion results cover variable inputs. The command-line driver accepts a fixed set of queries. |
| Write a related program | [Workload](../agda/clients/CA11H/Workload.agda) shows the source and generation commands. [Linked](../agda/clients/CA11H/Linked.agda) shows the translation evidence. Some matching definitions still need manual proofs. Changing the question also changes the specification you need to justify. |
| Use constraints to avoid work | [CA19F.Client](../agda/clients/CA19F/Client.agda) recognises a useful class of generated queries through offers. [ClientRight](../agda/clients/CA19F/ClientRight.agda) connects it to ordinary search. A quick answer may leave status open. An unsupported product can use ordinary search instead. |
| Count or select without listing everything | [CA25D](reports/REPORT-CA25D.md) counts covered Boolean blocks and [CA26F](reports/REPORT-CA26F.md) selects winners of a block in request order. Counts of assignments, projected tuples and successful paths answer different questions. These are specialised APIs. |
| Pause and resume | [Saved](reports/REPORT-SAVED.md) replays a position from text across processes. Recovery costs work. Its [design](DESIGN-SAVED-SEARCH.md) documents incomplete detection of insertions and deletions. The optional funded opening in [#1026](https://github.com/trbarbour/cleap/pull/1026) was pending at this snapshot. |

The strongest result is that several optimisations can be judged against the **same observable search**. An implementation can return mathematically valid answers and still be wrong about sharing, order or completeness. The tutorial makes all three visible. The weakest part for a new user is discovering which combinations of features have actually been checked together.

The [host decision](HANDOVER-AGDA.md#standing-decisions) still stands. Lean remains the production host. The Agda executable path uses the Cubical-compatible core with explicit computations and checked evidence. [CA8](reports/REPORT-CA8.md) explains why a compiled client can require a certificate. This does not establish general compilation of full Cubical transport. Host adoption, trust in compiler output and correctness of a particular search are separate decisions.

## How quickly is it moving?

In the six hours ending at 22:38 Eastern on 26 December I count **24 CA or CAF report files** in five landings. [#920](https://github.com/trbarbour/cleap/pull/920) and [#929](https://github.com/trbarbour/cleap/pull/929) supplied one each. [#980](https://github.com/trbarbour/cleap/pull/980), [#1005](https://github.com/trbarbour/cleap/pull/1005) and [#1021](https://github.com/trbarbour/cleap/pull/1021) supplied seven, seven and eight. This measures a burst of integration including queued work. It cannot predict how many new features a user gets tomorrow.

The [integration log, section 3.22](integration/merge-log.md) records 239 changes across the project in about 26 hours. Median time from first readiness to landing rose from 72 to 191 minutes, with 176 minutes of median queueing. The [#1021 run](https://github.com/trbarbour/cleap/actions/runs/52046161462) passed its Agda jobs. [#1006](https://github.com/trbarbour/cleap/pull/1006) proposes five study jobs. Shortening the slowest job helps throughput, while repeated setup costs additional runner time.

Research progress and usability can diverge. [CA11H's original comparison](reports/REPORT-CA11H.md) put a generic search at roughly half a second for 7,381 candidates versus under a millisecond for direct loops. Later specialised searches address particular costs. A credible current comparison must use the same query, demanded output, ordering and completeness guarantee.

## Forecast from this snapshot

These are planning ranges assuming similar effort, working CI and no new foundational blocker. They are estimates for specific demonstrations. No release date or migration is implied.

| Horizon | Likely outcome | What would convince me |
| --- | --- | --- |
| Now | A developer can try a real program on x86-64 NixOS. | Reproduce the tutorial, see a false claim rejected and change the denomination. |
| Next 2–3 days | More of the outstanding studies should land. Confidence is higher for individual proofs than for their combination. | Look for landed controls for the [CA27 studies](TASK-AGDA-CA27.md), including spending limits and repeated selection. Check the exact revisions before importing them. |
| About a week | A repeatable first-user experience is plausible if one owner takes responsibility for it. | A clean checkout, one short build command, a checked example outside the study namespace and a useful diagnostic for a rejected query. |
| Two to four weeks | A small developer preview is plausible with deliberate consolidation. Confidence is moderate to low until that work is assigned. | A second person writes a different problem from the public imports, compares ordinary and optimised answers at a cut, resumes a search and upgrades once without rewriting the client. |
| One to three months | Enough experience for a better host decision is possible. Production readiness cannot be dated from the present evidence. | Independent applications, predictable resource behaviour, a compatibility policy and an explicit comparison with Lean on the same obligations. |

If all capacity keeps going to new studies, expect more proven special cases while the first-use experience stays close to today's. **Reserve one ongoing assignment for the user journey.** Keep the remaining studies independent. A useful first test is to give one developer the tutorial alone, record the first point they need an author's help, and fix that point before adding another example.

## What to try after the tutorial

Use a small problem whose answer you can check by hand. For instance, given two lengths of cable, how many pieces of each fill a run exactly, subject to stock limits? Start with lengths one and three. Then add a one-unit connector cost for every piece of the longer type. Predict how the answer changes and how much fuel proves exhaustion. Record three things for the next review.

1. Which source lines described the problem and which were only needed to generate or connect it?
2. Could you tell a rejected optimisation, an incomplete search and a proved impossibility apart?
3. Which single import, diagnostic or command would have saved you the most time?

A second program written without an implementer's help would tell us more about readiness than another large batch of internal reports.
