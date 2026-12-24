# CLeaP work streams

23 December 2026 · [Coordinator instructions](../CLAUDE.md) · [Architecture](ARCHITECTURE.md) · [Design](DESIGN.md)

Keep one repository and one coordinator. Develop and review work in parallel. When authorised to merge, use one integrator for `main`. A research question in one stream should hold up another only when its answer is a real dependency.

| Stream | Current assignment | Decisions to bring back to Tim |
| --- | --- | --- |
| Architecture and Lean | Continue the existing Lean programme on the production pin, 4.36.0: the later parts of [C6](TASK-C6.md), [G17](TASK-G17.md) and [I22](TASK-I22.md), then [M12](TASK-M12.md), [V28](TASK-V28.md) and [I23](TASK-I23.md). Maintain shared semantics and review changes affecting both hosts. | Changes to the public contract, production pin or audit guarantees |
| Cubical Agda | CA0 to CA4 are done, and so is the bounded CA5 ([report](reports/REPORT-CA5.md)) that [the review of CA4B](REVIEW-CA4B.md) sets out: what univalence adds to reusing a proof. CA6 is the [conclusion](reports/REPORT-CA6.md), which proposes to close the stream and keep the code as a checked reference. [The review](REVIEW-CA5-CA6.md) agrees, with two qualifications. Closing it waits for Tim. The work stays under `agda/`. | Evidence for proceeding beyond the pilot, including limitations of reflection, execution and univalence |
| Foundations and upstream | [Constructive recursion](TASK-CONSTRUCTIVE-RECURSION.md) is studied ([I17D](reports/REPORT-I17D.md)) and [reviewed](REVIEW-I17D.md), and [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) accepts the result and holds the pin. [I17E](reports/REPORT-I17E.md) closed the gaps of the judge. Nothing is assigned now. A port to a stable 4.38 would start from its list of open claims. | Changes to L13 or D29, adoption of a replay checker, external release or contact |

For the foundations and Agda discussions, see [When are two proofs the same?](NOTE-EQUALITY.md) on proof irrelevance, identity, witness extraction and univalence.

## How to coordinate

* Give each stream its own discussion, branch and worktree per active task. Start with one Agda investigation at a time. Allow CA1 design work alongside CA0. Land the CI separation before the Agda implementation. Keep caches, lock files and toolchain pins independent.
* Record each assignment's owner, base revision, files in scope, dependencies and expected evidence in its brief or PR. Name one owner for overlapping changes, especially workflows, integration scripts and shared specifications. Resolve conflicts before assigning concurrent edits.
* Use the repository for handoffs. Link the brief, PR, exact revision, report, tests, unresolved decisions and relevant counterexamples. Distinguish proposed work from merged decisions. Keep reports under `doc/reports/` and decision traces under `doc/trace/`. Each thread must be able to resume from those links.
* Share behavioural contracts and examples first. Let each host choose its own representation. Create a shared directory only when two actual consumers need it. Review both implementations together after CA1 and before adopting any common abstraction. Record which lessons transfer and which depend on a host.
* Keep one integration queue and the required `all green` verdict. Only the selected PR needs refreshing. Follow [the integration rules](CHECKS.md) and the existing merge authorisation. Do not change another stream's acceptance tests to get a green build.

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

## Foundations and upstream

The first two items are done; the third exists as an [unsent draft](DRAFT-I17C-UPSTREAM.md), which would now lead with the one changed line of step I17D. [Step I17E](reports/REPORT-I17E.md) is done, and there is no current assignment. What its judge does is where a comparison of versions starts: what there is to judge comes from the sources; declarations are compared whole; a text that is the same counts as the same only if all that it is made of is; and each open case is listed by name. Its result holds for the revision that it was run on, and a port repeats it.

1. Have a reviewer independent of the implementation reproduce the I17B example, inspect the declaration mapping and negative controls, reconcile the claimed coverage with the inventory and identify what was actually rerun. Review the four open findings and proposals P1–P4 separately. Leave production unchanged.
2. Use the approved I17C brief once available. Separate replay against the earlier constructive foundation from justification in the restricted 4.38 kernel. Produce a standalone example and a deliberate refusal. A reproducible obstruction in 4.38 is worth reporting alongside a 4.37 success.
3. Prepare an unsent technical note and Zulip draft. Acknowledge the maintainers' goal of avoiding reduction through proofs. Ask about constructive recursion with propositional equations and the usefulness of separate replay evidence. Preserve the raw axiom report. Give Tim the exact claims, public-safe examples and limitations for review.
4. Tim decides whether to contact maintainers. After feedback, propose an RFC only if a concrete feature emerges. Do not publish code, post messages or open upstream issues or PRs without explicit authorisation.
