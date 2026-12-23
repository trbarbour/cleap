# I17C — Investigate Lean 4.38 and prepare a standalone demonstration

23 December 2026 · Follow-up for Claude Code · [I17B](TASK-I17B.md) · [Upstream proposal](NOTE-WF-UPSTREAM.md) · [L13 and D29](DESIGN.md)

## Assignment

Find out whether a Lean 4.38 proof whose stock dependencies include Choice through well-founded recursion can be constructively replayed. Give Lean maintainers a small example they can check without CLeaP. Use the completed I17B work as the baseline. Record its revision, reviewed scope and unresolved obligations. If unavailable, run the independent probes below and mark dependent results pending.

Work in isolation. Keep the production toolchain, audit, exception list, CI requirements and I17B acceptance criteria unchanged. Submit a follow-up PR for Tim's review. Prepare drafts only. Do not contact maintainers, publish a repository or open an upstream issue or PR.

**Fixed decisions.** Choose the engineering approach. Do not lower the evidence standard in response to schedule, performance or compatibility problems. Never treat a stopped dependency walk, hidden body, replacement axiom, successful execution or recompilation of a script as certified replay. Keep failed examples and report the smallest obstruction to Tim. Continue independent investigations. Only Tim can change the scope or approve adoption.

## 1. Establish the boundary experimentally

Pin 4.36.0, 4.37.1 and 4.38.0-rc2 in separate clean environments. Also test the stable 4.38 release if available when this work runs, keeping the RC results distinct. Record exact revisions, kernel versions, flags and build commands.

* Print the recursor signatures, stock recursion equations and actual axioms. Compile a minimal elimination of `Acc` into data and a control into `Prop`. Capture the expected restriction on 4.38 and verify the failure reason. Inspect [the stock source](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/WF.lean) and trace the changed dependency, including any use of `Acc.rec'`.
* Compare a small arithmetic theorem proved by `omega`, an explicit dependent recursion client and an unaffected proof. Choose an arithmetic example with an observed path to Choice. Record paths through both types and bodies. If the tactic changes, retain the original observation and isolate a stable minimal client.
* Recheck the abstract uniqueness proof and the constructive realisation separately. Determine exactly where the old construction ceases to typecheck. Failure of that construction alone does not show that every constructive realisation is impossible.

## 2. Test two distinct claims

| Question | Evidence required |
| --- | --- |
| Can a particular 4.38 derivation be replayed in the I17B reference theory? | Export the actual elaborated closure, apply the reviewed interpretation, and have the named target kernel check the translated declarations and conclusions. |
| Can the restricted 4.38 kernel itself justify the interface within the axiom budget? | Supply a realisation and its laws checked there, or a separately justified conservativity argument with explicit scope. Otherwise record this as open. |

For the first question, use 4.37.1 as a candidate target only after checking the required elimination rule and axiom budget there. Explain how the importer handles changes to primitive recursors, universe parameters, reduction rules and declarations across kernels. Do not assume binary compatibility of compiled modules. Separate failure to transport an unrelated library feature from failure to interpret recursion. Run a same-version control before diagnosing a cross-version failure.

Preserve I17B's checks of the declaration mapping, the full stock dependency graph and the reconstructed proof. Make the target checker independently rebuild or verify its inputs. Account for every trusted component. Detect any extra postulate, skipped body or unchecked import. Distinguish unchanged statements from translated ones and show the correspondence. A hand-written alternative proof is useful evidence of provability only.

If the standalone case succeeds, test one affected CLeaP theorem and one generated proof on the isolated candidate where feasible. Record attempted and successful roots, time and peak memory. Keep these measurements separate from the standalone package. No sample establishes full project coverage.

## 3. Build the maintainer demonstration

Deliver a self-contained directory that works when copied outside this repository. Include a short README, exact toolchain pins, minimal Lean files, any required exporter and checker sources, a single documented verification command and a small expected-results table. Require no CLeaP imports, private services, unpublished binaries or pre-existing build cache. List prerequisites and test from a clean directory. Keep setup separate from verification.

| Fixture | Required observation |
| --- | --- |
| Unaffected theorem | Identity translation and original axiom budget |
| Affected arithmetic theorem with unchanged conclusion | Visible stock Choice path and independently checked target proof for a successful replay |
| Dependent client | Explicit mapping of its type and equation, including any change of statement |
| Same client with an independent use of Choice in a retained term | Stock audit confirms both paths and certification refuses the extra path |
| Client relying on the stock implementation by unfolding | Detect the dependency and refuse unsupported conversion |
| Tampered conclusion, missing dependency or changed pin | Verification fails for the intended reason |

Check the negative fixtures actually exercise the intended paths after elaboration. Make the harness fail for an unexpected acceptance, an unrelated error or a missing positive result. If cross-version replay remains blocked, ship the passing 4.37 control and the minimal 4.38 failure with separate verdicts. Label the demonstration incomplete and keep the failed check visible.

## 4. Report and prepare discussion

Submit the standalone directory, `doc/reports/REPORT-I17C.md`, `doc/trace/I17C.md` and an unsent Zulip draft. Include a short RFC outline if the evidence warrants one. Use the questions in the [proposal](NOTE-WF-UPSTREAM.md). Credit prior Lean work on the graph and proof erasure. State what was demonstrated, what remains conjectural and how to reproduce both a success and a refusal.

Give separate verdicts for I17B baseline replication, 4.38 cross-version replay, same-kernel justification, CLeaP sample coverage and readiness for external review. Supply exact commands and logs for each verdict. Make no claim about future Lean versions. Leave publication and any production change to Tim.
