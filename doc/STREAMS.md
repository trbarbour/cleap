# CLeaP work streams

24 December 2026 UTC · [Coordinator instructions](../CLAUDE.md) · [Architecture](ARCHITECTURE.md) · [Design](DESIGN.md)

Keep one repository and one coordinator. Develop and review work in parallel. When authorised to merge, use one integrator for `main`. A research question in one stream should hold up another only when its answer is a real dependency.

| Stream | Current assignment | Decisions to bring back to Tim |
| --- | --- | --- |
| Architecture and Lean | Lean 4.36.0 remains the production pin. [REP1](reports/REPORT-REP1.md) is complete. [Start REP2, REP3, M13 and V29 in parallel](#lean-work-after-rep1). REP4 and REP5 are later investigations. See the [Lean handoff](ARCHITECTURE.md#what-lean-took-from-the-cubical-pilot) and [solver and validator review](REVIEW-LEAN-THROUGH-430.md). | Changes to the public contract, production pin or audit guarantees |
| Cubical Agda (CA) | CA8, CA9A, CA9B, CA9C and CAF1 are [reported](#five-parallel-agda-assignments) and [reviewed together](REVIEW-CA8-CAF1.md). Nothing is assigned now. Prove every primary claim in the compatible core. Theorems that need a Cubical mode are provisional. | Whether certified search uses the certificate in the core ([review §8](REVIEW-CA8-CAF1.md#8-decision-for-tim)), whether CA10 is commissioned, and any change of pin or host |
| Compilation of univalent transport (CU) | [CU0](reports/REPORT-CU0.md) and CA7 together answer CU1’s main question. Keep explicit maps. No separate CU task is assigned. | Reopen for a concrete unmet client need. Tim decides compiler work and upstream contact. |
| Foundations and upstream | [Constructive recursion](TASK-CONSTRUCTIVE-RECURSION.md) is studied ([I17D](reports/REPORT-I17D.md)) and [reviewed](REVIEW-I17D.md), and [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) accepts the result and holds the pin. [I17E](reports/REPORT-I17E.md) closed the gaps of the judge. Nothing is assigned now. A port to a stable 4.38 would start from its list of open claims. | Changes to L13 or D29, adoption of a replay checker, external release or contact |

For background on canonical comparisons, read [Where type theory meets category theory](NOTE-CATEGORY-THEORY.md) and [Yoneda and observable behaviour](NOTE-YONEDA.md).

For the foundations and Agda discussions, see [When are two proofs the same?](NOTE-EQUALITY.md) on proof irrelevance, identity, witness extraction and univalence.

## How to coordinate

* Give each stream its own discussion, branch and worktree per active task. Keep the CA implementation and CU experiments independent of the Lean build. Keep caches, lock files and toolchain pins independent.
* Record each assignment's owner, base revision, files in scope, dependencies and expected evidence in its brief or PR. Name one owner for overlapping changes, especially workflows, integration scripts and shared specifications. Resolve conflicts before assigning concurrent edits.
* Use the repository for handoffs. Link the brief, PR, exact revision, report, tests, unresolved decisions and relevant counterexamples. Distinguish proposed work from merged decisions. Keep reports under `doc/reports/` and decision traces under `doc/trace/`. Each thread must be able to resume from those links.
* Share behavioural contracts and examples first. Let each host choose its own representation. Create a shared directory only when two actual consumers need it. Review both implementations together before adopting any common abstraction. Record which lessons transfer and which depend on a host.
* Keep one integration queue and the required `all green` verdict. Only the selected PR needs refreshing. Follow [the integration rules](CHECKS.md) and the existing merge authorisation. Do not change another stream's acceptance tests to get a green build.

## Lean work after REP1

These six [Claude Code](../CLAUDE.md) briefs share [the reviewed base at a851fdc](https://github.com/trbarbour/cleap/tree/a851fdc6fc56d67c51fc76ff587a15d3cfaa34fe), including [REP1](reports/REPORT-REP1.md) and [its review](REVIEW-LEAN-THROUGH-434.md). The first four are ready to start together. Match any work already in progress to its row before starting another thread. Give each active row one owner and its own branch and worktree based on current main. Record the actual starting commit and any relevant differences from the reviewed base.

| Assignment | Independent work and ownership | Handoff |
| --- | --- | --- |
| [REP2](TASK-REP2.md) | Proof-producing checks for supplied match-free terms. Own the command and REP2 proofs and fixtures. | List supported shapes and claims that still depend on a supplied term. |
| [REP3](TASK-REP3.md) | Projection demand. Own REP3 model proofs and generated controls. Work directly against REP1. | Give REP2 a proved consumer rule or a counterexample before adding matches to the command. |
| [M13](TASK-M13.md) | Measure guard sums with existing rules first. Own the solver experiment and any isolated case-checker prototype. | Report incremental wins, checking costs and branch-scope evidence before proposing a change of defaults. |
| [V29](TASK-V29.md) | Validate the remaining unit arms and fuel function. Own the G3 validator, writers and controls. | Review the new trust table before extending the exception. |
| Later · [REP4](TASK-REP4.md) | Redundant store representations and a theorem for clients. | Compare lookup simulation with normalisation. No production store change. |
| Later · [REP5](TASK-REP5.md) | After REP3, study a complete family of observations for a specified context grammar. | Return a theorem for the precise grammar and examples of its limits. |

REP4 and REP5 are briefs for a subsequent round. The coordinator assigns them separately. Neither blocks the current four or CA8. REP2 and REP3 share examples by specification and use separate local fixtures. Leave C6 and REP1 interfaces fixed during their first implementations. Reconcile any duplicated helper after both reports. A delay in one thread need not delay another.

### Delivery for each Lean assignment

- Follow [CHECKS](CHECKS.md) and the single integration queue above. Keep Lean 4.36.0, L13, D29, the public contract, toolchain and CI safeguards intact. No new axioms, proof holes, choice dependencies or audit exceptions. Keep computational evidence executable. Pin headline theorem profiles within the existing limits, at most `propext` and `Quot.sound` for these proofs. Preserve stricter local limits.
- Use the paths in the brief. Each owner supplies their own per-module records, examples, classical-free list and required imports. Keep edits to common inventory, registration and test entry points additive. The integrator resolves overlaps on the selected branch, regenerates affected records and verifies the combined tree. Leave shared design documents and other threads' tests to the coordinator.
- For a command emitting declarations include registration, injected failure, clean rollback and successful retry. Run `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory` and the applicable text, audit and self-tests. Record exact commands, local results and checks left to CI. Require the repository's checks for the selected change.
- For step S return `doc/reports/REPORT-S.md` and `doc/trace/S.md`, substituting the step name. Link each acceptance test to declarations or reproducible evidence, identify trusted inputs and unresolved cases, and separate measurements from proofs. If a proposed theorem fails, preserve the smallest counterexample, prove the useful restriction and report the remaining gap. Do not weaken the observation or silently narrow the task.

## Five parallel Agda assignments

**All five have landed** ([CA8](reports/REPORT-CA8.md), [CA9A](reports/REPORT-CA9A.md), [CA9B](reports/REPORT-CA9B.md), [CA9C](reports/REPORT-CA9C.md), [CAF1](reports/REPORT-CAF1.md)), and the [joint review](REVIEW-CA8-CAF1.md) accepts them. The plan below is kept as the record of how they were run, and of who wrote which paths.

Start all five threads from landed CA7 or later on main, each in its own worktree and branch with one implementation PR and its own report and trace. CA8 continues. Its advice for CA9 is input to the joint review. No thread needs another thread's unmerged code, results or permission to start, submit or land through the queue.

| Owner | Write scope in addition to its own report and trace |
| --- | --- |
| CA8 | Generated search experiment, shared pilot modules, client drivers and `agda/scripts/check.sh` as specified in its brief. Leave the reserved paths below to their owners. |
| CA9A | `agda/clients/CA9A/`, `agda/test/refused/CA9A/` and optional isolated runs in `agda/ca9a/` |
| CA9B | `agda/clients/CA9B/`, `agda/test/refused/CA9B/` and isolated runs in `agda/ca9b/` |
| CA9C | `agda/clients/CA9C/`, `agda/test/refused/CA9C/` and optional isolated runs in `agda/ca9c/` |
| CAF1 | `agda/caf1/` only for its independent harness, fixtures and experimental pins. No imports into the pilot. |

The coordinator owns the stream plan, shared instructions and any later integration of common tooling. Use the same task code in `doc/reports/REPORT-<code>.md` and `doc/trace/<code>.md`. Report shared needs there. Avoid concurrent edits to indexes, common modules, CI or toolchain files. Keep the Lean programme and integration queue independent of these research results.

**Common checks.** Use [the pin](../agda/toolchain.nix) and run [the clean check](../agda/scripts/check.sh) for each PR. Its recursive discovery checks safe Agda files under `clients` outside `clients/main` without rewriting their modes. Use the assigned module prefix and first-line `--safe` options, keep warnings fatal and pair any expected refusal with an accepted control. Follow the existing diagnostic conventions. Keep standalone drivers, additional library files and experimental toolchains outside the discovery roots. Give each separate run a reproducible command and record its actual result. Green pilot CI alone says nothing about those runs. No symbolic links under `agda/`.

**Trust and handoff.** Follow [CA8 §4](TASK-CA8.md#4-foundational-safeguards). Keep compatible arguments independently checkable and label Cubical comparisons experimental. Exclude postulates, unchecked termination, replacement implementations and new assumed laws from verified modules. Keep external I/O separate. CAF1 owns isolated upstream reproducers. Escalate any effect on a live correctness claim immediately, qualify that claim and continue unaffected work. Preserve the production pin, foundational policy and existing limits on external communication.

For each handoff record the base and tested revision, exact files, commands, results, counterexamples, trust assumptions, limitations and recommendation. At joint review compare obligations actually discharged, second-client reuse, lost observations, emitted code and costs where relevant. Decide what to carry into [the representation investigation](NOTE-REPRESENTATION.md) and CA10. No automatic promotion to production, adoption of a shared framework, CU implementation or upstream contact follows.

## Cubical Agda milestones

CA0 to CA3 are done. CA4 is reported in two steps ([CA4A](reports/REPORT-CA4A.md), [CA4B](reports/REPORT-CA4B.md)), and [reviewed](REVIEW-CA4B.md). CA5 is [reported](reports/REPORT-CA5.md), and CA6 is the [conclusion of the study](reports/REPORT-CA6.md).

| Step | Question and evidence |
| --- | --- |
| CA0 | Can each host change without rebuilding the other? Test routing and required checks. |
| CA1 | Can a safe, reflected, executable fragment coexist with computational univalence? Compare two architectures on the same example. |
| CA2 | Give a small handwritten runtime and independent source semantics for naturals, pairs, choice, failure, sharing, structural recursion and bounded search. |
| CA3 | Generate lifted datatypes and functions from ordinary declarations. Test fresh and shared choices, demand and rejection of unsupported inputs. |
| CA4 | Prove correspondence for the supported fragment, including preservation of sharing and demand. Distinguish exhaustion of a budget from absence of solutions. |
| CA5 | Compare direct proofs with univalent transport. Separate derivations, distinct answers and mere existence using explicit equivalences, quotients or truncation as appropriate. Compare absence proofs with executable refutation certificates. |
| CA6 | Assess correctness, execution, compile time, proof effort and maintenance cost. Recommend whether to continue and what Lean should learn from the study. |

## Next investigations

[CA6](reports/REPORT-CA6.md) and its [independent review](REVIEW-CA5-CA6.md) conclude the original feasibility study. Tim has chosen to retain its checked reference and pursue two new questions. Following the [CA7 and CU0 review](REVIEW-CA7-CU0.md), Tim authorised five parallel investigations. They are done and [reviewed together](REVIEW-CA8-CAF1.md). The Cubical evidence is provisional, since [CAF1](reports/REPORT-CAF1.md) reproduced the foundational issues on the pin. Later milestones remain proposals. Lean remains the production host. Neither a favourable Agda result nor a compiler experiment changes that decision automatically.

### CA — Could we develop CLeaP for production on Agda?

| Step | Evidence for the next decision |
| --- | --- |
| [CA7](TASK-CA7.md) | [Interface experiment](reports/REPORT-CA7.md). A compiled client uses explicit maps and imports an erased theorem. CA8 builds on this result. |
| [CA8](TASK-CA8.md) | [Reported](reports/REPORT-CA8.md). One certificate in the core covers generated `upTo` at every number, fuel and value, and a compiled client can demand it without univalence. Its interface awaits Tim's decision. |
| [CA9A](TASK-CA9A.md) | [Reported](reports/REPORT-CA9A.md). Uniqueness for the named observations forces the conversion and its laws, in the core. A local pattern to copy, and no framework. |
| [CA9B](TASK-CA9B.md) | [Reported](reports/REPORT-CA9B.md). Three laws about lookup make stores interchangeable for every client. Use the relation. Agreement key by key isn't enough for constraints. |
| [CA9C](TASK-CA9C.md) | [Reported](reports/REPORT-CA9C.md). Ways to compute a pair are the compatible pairs of ways to compute its sides. In general this is no pullback. |
| [CAF1](TASK-CAF1.md) | [Reported](reports/REPORT-CAF1.md). All four issues are real on the pin, and no available Agda is free of them. The core isn't exposed. |
| CA10 | Not commissioned. The [joint review](REVIEW-CA8-CAF1.md#7-recommended-next-steps) recommends a step in the core only, if Agda stays a candidate host. Measure realistic search, sharing, allocation, residency, time and proof maintenance against explicit baselines. Compare equivalent workloads and results, including cuts. |
| Later | Extend in bounded increments through algebraic data and matching, unknowns and constraints, then higher-order use and practical source syntax. Reassess reflection, lost sharing, coverage and developer cost before proposing adoption. |

The decision depends on whether the verified implementation can serve real programs at acceptable cost. A separate proof layer may suffice. Record what a client loses if it cannot import a theorem. A general compiler for full Cubical Agda is no prerequisite.

### CU — How much transport can we execute and verify?

| Step | Evidence for the next decision |
| --- | --- |
| [CU0](TASK-CU0.md) | [Assessment complete](reports/REPORT-CU0.md). The proposed first client uses explicit maps. |
| CU1 | Covered by CA7 and CU0. The input selects the runtime map. Open forward and inverse agreement with transport is checked separately. |
| CU2 | Test named structural relationships, inference, ambiguity and agreement of composed conversions. Share CA9's counterexamples. |
| CU3 | Derive executable operations on compound types, including a dependent example. Check laws and costs against hand-written code. |
| CU4 | Specify a supported fragment. Generate executable definitions, checked correspondence proofs and precise refusals outside it. |
| CU5 | Reassess a cubical evaluator or wider backend only for a demonstrated missing use. Bring any upstream proposal to Tim before contact. |

CU studies how to execute a chosen relationship. [The architectural recommendation](NOTE-REPRESENTATION.md) asks which relationship is justified. Share examples and evidence between CA and CU without making either depend on a future implementation. Return a negative result when an explicit map already meets the need more simply.

## Foundations and upstream

The first two items are done; the third exists as an [unsent draft](DRAFT-I17C-UPSTREAM.md), which would now lead with the one changed line of step I17D. [Step I17E](reports/REPORT-I17E.md) is done, and there is no current assignment. What its judge does is where a comparison of versions starts: what there is to judge comes from the sources; declarations are compared whole; a text that is the same counts as the same only if all that it is made of is; and each open case is listed by name. Its result holds for the revision that it was run on, and a port repeats it.

1. Have a reviewer independent of the implementation reproduce the I17B example, inspect the declaration mapping and negative controls, reconcile the claimed coverage with the inventory and identify what was actually rerun. Review the four open findings and proposals P1–P4 separately. Leave production unchanged.
2. Use the approved I17C brief once available. Separate replay against the earlier constructive foundation from justification in the restricted 4.38 kernel. Produce a standalone example and a deliberate refusal. A reproducible obstruction in 4.38 is worth reporting alongside a 4.37 success.
3. Prepare an unsent technical note and Zulip draft. Acknowledge the maintainers' goal of avoiding reduction through proofs. Ask about constructive recursion with propositional equations and the usefulness of separate replay evidence. Preserve the raw axiom report. Give Tim the exact claims, public-safe examples and limitations for review.
4. Tim decides whether to contact maintainers. After feedback, propose an RFC only if a concrete feature emerges. Do not publish code, post messages or open upstream issues or PRs without explicit authorisation.
