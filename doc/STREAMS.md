# CLeaP work streams

23 December 2026 · [Coordinator instructions](../CLAUDE.md) · [Architecture](ARCHITECTURE.md) · [Design](DESIGN.md)

Keep one repository and one coordinator. Develop and review work in parallel. When authorised to merge, use one integrator for `main`. A research question in one stream should hold up another only when its answer is a real dependency.

| Stream | Current assignment | Decisions to bring back to Tim |
| --- | --- | --- |
| Architecture and Lean | Continue the existing Lean programme on the production pin, 4.36.0: steps [M10](TASK-M10.md), [G16](TASK-G16.md), [V26](TASK-V26.md), [A11](TASK-A11.md), [I20](TASK-I20.md), [I21](TASK-I21.md) and [C5](TASK-C5.md). Maintain shared semantics and review changes affecting both hosts. | Changes to the public contract, production pin or audit guarantees |
| Cubical Agda | The second bounded step of CA4 is done ([report](reports/REPORT-CA4B.md)), as [the review of CA4A](REVIEW-CA4A.md) sets it out: typed translation rules, recursion included. What follows waits for Tim. CA0 to CA3 are done. The work stays under `agda/`. | Evidence for proceeding beyond the pilot, including limitations of reflection, execution and univalence |
| Foundations and upstream | Study [constructive alternatives](TASK-CONSTRUCTIVE-RECURSION.md) to the new well-founded recursion, in isolation, and have the result reviewed independently. [The review of the Lean work](REVIEW-LEAN-THROUGH-373.md) specifies its controls. [I17B](reports/REPORT-I17B.md), [its review](REVIEW-I17B.md) and [I17C](reports/REPORT-I17C.md) are done. | Changes to L13 or D29, adoption of a replay checker, external release or contact |

For the foundations and Agda discussions, see [When are two proofs the same?](NOTE-EQUALITY.md) on proof irrelevance, identity, witness extraction and univalence.

## How to coordinate

* Give each stream its own discussion, branch and worktree per active task. Start with one Agda investigation at a time. Allow CA1 design work alongside CA0. Land the CI separation before the Agda implementation. Keep caches, lock files and toolchain pins independent.
* Record each assignment's owner, base revision, files in scope, dependencies and expected evidence in its brief or PR. Name one owner for overlapping changes, especially workflows, integration scripts and shared specifications. Resolve conflicts before assigning concurrent edits.
* Use the repository for handoffs. Link the brief, PR, exact revision, report, tests, unresolved decisions and relevant counterexamples. Distinguish proposed work from merged decisions. Keep reports under `doc/reports/` and decision traces under `doc/trace/`. Each thread must be able to resume from those links.
* Share behavioural contracts and examples first. Let each host choose its own representation. Create a shared directory only when two actual consumers need it. Review both implementations together after CA1 and before adopting any common abstraction. Record which lessons transfer and which depend on a host.
* Keep one integration queue and the required `all green` verdict. Only the selected PR needs refreshing. Follow [the integration rules](CHECKS.md) and the existing merge authorisation. Do not change another stream's acceptance tests to get a green build.

## Cubical Agda milestones

CA0 to CA3 are done. CA4 is reported in two steps ([CA4A](reports/REPORT-CA4A.md), [CA4B](reports/REPORT-CA4B.md)), and the second waits for its review. CA5 and CA6 are proposals.

| Step | Question and evidence |
| --- | --- |
| CA0 | Can each host change without rebuilding the other? Test routing and required checks. |
| CA1 | Can a safe, reflected, executable fragment coexist with computational univalence? Compare two architectures on the same example. |
| CA2 | Give a small handwritten runtime and independent source semantics for naturals, pairs, choice, failure, sharing, structural recursion and bounded search. |
| CA3 | Generate lifted datatypes and functions from ordinary declarations. Test fresh and shared choices, demand and rejection of unsupported inputs. |
| CA4 | Prove correspondence for the supported fragment, including preservation of sharing and demand. Distinguish exhaustion of a budget from absence of solutions. |
| CA5 | Compare direct proofs with univalent transport. Separate derivations, distinct answers and mere existence using explicit equivalences, quotients or truncation as appropriate. Compare absence proofs with executable refutation certificates. |
| CA6 | Assess correctness, execution, compile time, proof effort and maintenance cost. Recommend whether to continue and what Lean should learn from the study. |

## Foundations and upstream

The first two items are done; the third exists as an [unsent draft](DRAFT-I17C-UPSTREAM.md). The current assignment is [constructive recursion](TASK-CONSTRUCTIVE-RECURSION.md).

1. Have a reviewer independent of the implementation reproduce the I17B example, inspect the declaration mapping and negative controls, reconcile the claimed coverage with the inventory and identify what was actually rerun. Review the four open findings and proposals P1–P4 separately. Leave production unchanged.
2. Use the approved I17C brief once available. Separate replay against the earlier constructive foundation from justification in the restricted 4.38 kernel. Produce a standalone example and a deliberate refusal. A reproducible obstruction in 4.38 is worth reporting alongside a 4.37 success.
3. Prepare an unsent technical note and Zulip draft. Acknowledge the maintainers' goal of avoiding reduction through proofs. Ask about constructive recursion with propositional equations and the usefulness of separate replay evidence. Preserve the raw axiom report. Give Tim the exact claims, public-safe examples and limitations for review.
4. Tim decides whether to contact maintainers. After feedback, propose an RFC only if a concrete feature emerges. Do not publish code, post messages or open upstream issues or PRs without explicit authorisation.
