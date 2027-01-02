# CLeaP work streams

25 December 2026 UTC · [Coordinator instructions](../CLAUDE.md) · [Architecture](ARCHITECTURE.md) · [Design](DESIGN.md)

**Latest Lean dispatch after #1763** · [Review](REVIEW-LEAN-AFTER-1763.md) · [24 briefs](TASK-LEAN-AFTER-1763.md#dispatch) · [Checkpoint](HANDOVER-LEAN.md#current-checkpoint-after-1763)

LU15, M233–241 and REP226–239 start independently on #1809. Reserve LU15 for usability. Prioritise M233–235, M238, REP226–229 and REP232. Claude checks local owners, schedules and integrates. Preserve #1806 and #1813. Follow CHECKS rule 5. This supersedes previous Lean start lists.

Keep one repository and one coordinator. Develop and review work in parallel. When authorised to merge, use one integrator for `main`. A research question in one stream should hold up another only when its answer is a real dependency.

**Current Lean dispatch** · [Review after #867](REVIEW-LEAN-AFTER-867.md) · [Twenty-one briefs](TASK-LEAN-AFTER-867.md) · [Current checkpoint](HANDOVER-LEAN.md#current-checkpoint-after-867)

M95–101 and REP71–77 start independently from #926. Prioritise M95, M96, M98, REP71, REP72 and REP75. Release M102–105 and REP78–80 only after their named landings. This supersedes older Lean start lists below. Preserve existing owners including M82.

| Stream | Current assignment | Decisions to bring back to Tim |
| --- | --- | --- |
| Architecture and Lean | Update the [Lean handover](HANDOVER-LEAN.md) in every Lean review PR. Lean 4.36.0 remains the production pin. [Pace new work](#lean-after-811) against the shared queue. | Changes to the public contract, solver defaults, exception scope, production pin or audit guarantees |
| Cubical Agda (CA) | [CA40 and CAF27](#agda-after-ca39) from #1812 alongside CAU1. Update the [Agda handover](HANDOVER-AGDA.md) with each CA review. Primary proofs stay compatible. Full and erased Cubical evidence remains provisional. | Strict depth first remains the reference. The two-class gate is active. Tim decides adoption and changes of host or pin. |
| Compilation of univalent transport (CU) | [CU0](reports/REPORT-CU0.md) and CA7 together answer CU1’s main question. Keep explicit maps. No separate CU task is assigned. | Reopen for a concrete unmet client need. Tim decides compiler work and upstream contact. |
| Foundations and upstream | [Constructive recursion](TASK-CONSTRUCTIVE-RECURSION.md) is studied ([I17D](reports/REPORT-I17D.md)) and [reviewed](REVIEW-I17D.md), and [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) accepts the result and holds the pin. [I17E](reports/REPORT-I17E.md) closed the gaps of the judge. Nothing is assigned now. A port to a stable 4.38 would start from its list of open claims. | Changes to L13 or D29, adoption of a replay checker, external release or contact |

For background on canonical comparisons, read [Where type theory meets category theory](NOTE-CATEGORY-THEORY.md) and [Yoneda and observable behaviour](NOTE-YONEDA.md).

For the foundations and Agda discussions, see [When are two proofs the same?](NOTE-EQUALITY.md) on proof irrelevance, identity, witness extraction and univalence.

## How to coordinate

* Tim reserved one ongoing Codex thread within CA for [usability and documentation](TASK-AGDA-CAU1.md). Follow the [CAU1 report](reports/REPORT-CAU1.md) and prioritise Tim’s first obstacle. This assignment continues when the numbered CA dispatch changes.
* Give each stream its own discussion, branch and worktree per active task. Keep the CA implementation and CU experiments independent of the Lean build. Keep caches, lock files and toolchain pins independent.
* Record each assignment's owner, base revision, files in scope, dependencies and expected evidence in its brief or PR. Name one owner for overlapping changes, especially workflows, integration scripts and shared specifications. Resolve conflicts before assigning concurrent edits.
* Use the repository for handoffs. Link the brief, PR, exact revision, report, tests, unresolved decisions and relevant counterexamples. Distinguish proposed work from merged decisions. Keep reports under `doc/reports/` and decision traces under `doc/trace/`. Each thread must be able to resume from those links.
* Share behavioural contracts and examples first. Let each host choose its own representation. Create a shared directory only when two actual consumers need it. Review both implementations together before adopting any common abstraction. Record which lessons transfer and which depend on a host.
* Keep one integration queue and the required `all green` verdict. Only the selected PR needs refreshing. Follow [the integration rules](CHECKS.md) and the existing merge authorisation. Do not change another stream's acceptance tests to get a green build.

## Lean after #811

Use the [review](REVIEW-LEAN-AFTER-811.md) and [twenty-one briefs](TASK-LEAN-AFTER-811.md). M84–90 and REP61–67 can start independently on #863. Prioritise M84, M85, M87, REP61, REP62 and REP64. M91–94 and REP68–70 need their named landings. Preserve M81, M82 and existing implementation and CI owners.

## Lean after #754

Read the [review](REVIEW-LEAN-AFTER-754.md) and [eighteen briefs](TASK-LEAN-AFTER-754.md). M74–80 and REP53–57 can start independently from #766. Prioritise M74–76 and REP53–55. M81–83 and REP58–60 wait for the named landings. Check local ownership of M68, M70, M72 and M73. All have their inputs. Keep #783, #805, #806, #808 and #809 with their owners.

## Lean after #726

Read the [Lean review](REVIEW-LEAN-AFTER-726.md) and [sixteen briefs](TASK-LEAN-AFTER-726.md). Start unclaimed M65–71 and REP46–50 independently from #746. Prioritise M65, M66, M69, REP46, REP48 and REP49. M72–73 and REP51–52 wait for their named inputs. Check earlier conditional work too. M63, REP44 and REP45 have their inputs, while M64 needs M52. Preserve existing owners and coordinate timing slots and submissions across streams.

## Lean after #692

Read the [Lean review](REVIEW-LEAN-AFTER-692.md) and [sixteen briefs](TASK-LEAN-AFTER-692.md). Keep unfinished work with its owners under [current dispatch](#lean-after-811).

## Lean after #654

Read the [Lean review](REVIEW-LEAN-AFTER-654.md) and [fourteen briefs](TASK-LEAN-AFTER-654.md). Keep unfinished work with its owners under [current dispatch](#lean-after-811).

## Lean after #625

Read the [review through #652](REVIEW-LEAN-AFTER-625.md) and [fourteen briefs](TASK-LEAN-AFTER-625.md). Keep unfinished work with its owners subject to [current dispatch](#lean-after-811).

## Lean after #588

Read the [review through #624](REVIEW-LEAN-AFTER-588.md) and [eight independent briefs](TASK-LEAN-AFTER-588.md). These assignments have landed. Use [current dispatch](#lean-after-811).

## Lean after #562

Read the [Lean review through #587](REVIEW-LEAN-AFTER-562.md) and [task briefs](TASK-LEAN-AFTER-562.md). These assignments have reports. Use [current dispatch](#lean-after-811) and retain the existing owners.

## Lean after #554

Read the [review through #561](REVIEW-LEAN-AFTER-554.md) and [task briefs](TASK-LEAN-AFTER-554.md). Use [current dispatch](#lean-after-811) for follow-ups.

## I35 bounded batching

[Investigate bounded batching with recursive subdivision and atomic GitHub landings](TASK-I35.md). The offline report, [hosted rehearsal](reports/REPORT-I35-REHEARSAL.md) and [I36 replay](reports/REPORT-I36.md) have landed. Preserve strict protection and one writer. The authorised pilot is tracked in #587. Leave deployment to its owner.

## Lean after #526

Read [the review](REVIEW-LEAN-AFTER-526.md) and [briefs and start conditions](TASK-LEAN-AFTER-526.md). All ten #526 tasks have PRs. Leave their integration and fixes with the owners. See [current dispatch](#lean-after-554) before resuming any assignment.

## Lean work alongside #501

The [previous review](REVIEW-LEAN-DURING-501.md) and [briefs](TASK-LEAN-PARALLEL-501.md) remain the reference for the assignments below. Do not redispatch them.

| Brief | Question | Ownership |
| --- | --- | --- |
| [M23](TASK-LEAN-PARALLEL-501.md#m23) | Checked integer rounding after combinations | Local proof checker and replay |
| [M24](TASK-LEAN-PARALLEL-501.md#m24) | Stop when an ordinary sum already refutes the rows | Existing multiplier format |
| [M25](TASK-LEAN-PARALLEL-501.md#m25) | Certify the bounds behind a finite search | Bounded boxes and their limits |
| [REP16](TASK-LEAN-PARALLEL-501.md#rep16) | Remove redundant nested constructor tests | Source observer basis |
| [REP17](TASK-LEAN-PARALLEL-501.md#rep17) | Follow a generated constructor-only match | Single fifth observer |
| [REP18](TASK-LEAN-PARALLEL-501.md#rep18) | Distinguish open pieces using their environment | One shared free bit |
| [REP19](TASK-LEAN-PARALLEL-501.md#rep19) | Compare bounded log solving after reordering | Operational solver observations |
| [V34](TASK-LEAN-PARALLEL-501.md#v34) | Check stability across importing environments | Read-only validation study |
| [I30](TASK-LEAN-PARALLEL-501.md#i30) | Find tests missed by aggregate imports | Offline reachability inventory |
| [I31](TASK-LEAN-PARALLEL-501.md#i31) | Measure the cost of repeated site reads | Isolated flatness proofs |

Follow the [delivery rules](#delivery-for-each-lean-assignment) and [handoff](TASK-LEAN-PARALLEL-501.md#integration-handoff). No production, CI or public contract changes are assigned here.

## Independent Lean work during CI

Read the [interim review](REVIEW-LEAN-DURING-478.md) and [common brief](TASK-LEAN-PARALLEL-478.md#start-now). Each of these ten rows has a PR. Retain the existing owners and check current status before resuming. Do not restart completed work. Keep the #478 owners on their own CI fixes. Avoid shared-file changes beyond required additive registration. Coordinate pushes with the integrator and benchmark slots with Agda. Follow the [delivery rules](#delivery-for-each-lean-assignment).

| Brief | Question | Ownership |
| --- | --- | --- |
| [V32](TASK-LEAN-PARALLEL-478.md#v32) | Independently check which unit an obligation names | Read-only theorem inspection |
| [REP12](TASK-LEAN-PARALLEL-478.md#rep12) | Relate site numbering across choice-free calls | Supply correspondence |
| [REP13](TASK-LEAN-PARALLEL-478.md#rep13) | Rename private branch roots safely | Names and freshness |
| [REP14](TASK-LEAN-PARALLEL-478.md#rep14) | Test substitution of code under local bindings | C6 source semantics |
| [REP15](TASK-LEAN-PARALLEL-478.md#rep15) | Prove a generated Boolean conditional | One hand-checked consumer |
| [M20](TASK-LEAN-PARALLEL-478.md#m20) | Read linear requested results such as sums | Equation extraction |
| [M21](TASK-LEAN-PARALLEL-478.md#m21) | Recover and check positive witnesses | Derivations on fixed inputs |
| [M22](TASK-LEAN-PARALLEL-478.md#m22) | Compare bounded elimination orders | Pivot policy and certificate replay |
| [I28](TASK-LEAN-PARALLEL-478.md#i28) | Prove NatOnly without a large case split | Local typing proof |
| [I29](TASK-LEAN-PARALLEL-478.md#i29) | Detect list conflicts before a CI refresh | Offline merge preflight |

[Compare after landing](TASK-LEAN-PARALLEL-478.md#after-the-reports). No pending result is an input, no production decision is delegated and I29 has no live queue role.

## Lean after #476

The [eleven original assignments](TASK-LEAN-AFTER-476.md#common-brief) are under way or landed. Check current owners and PRs before resuming any row. Do not restart completed work. If capacity is limited, prioritise V31, M17, M18, REP8 and I25 within Lean. One owner, worktree, branch and PR per row. Reserve separate benchmark slots across both streams. Follow the [delivery rules](#delivery-for-each-lean-assignment).

| Brief | Assignment | Evidence |
| --- | --- | --- |
| [V31](TASK-LEAN-AFTER-476.md#v31) | Test direct obligations and fixed G3 templates together | V30 coercion and instance controls |
| [M17](TASK-LEAN-AFTER-476.md#m17) | Run the combined bounded solver on real requests | Checked vectors and request-level differences |
| [M18](TASK-LEAN-AFTER-476.md#m18) | Prove what a retry can claim about exactness and listings | Reply contracts and counterexamples |
| [M19](TASK-LEAN-AFTER-476.md#m19) | Check a successful certificate without repeating search | Proof-producing replay and costs |
| [REP8](TASK-LEAN-AFTER-476.md#rep8) | Read and prove one written pair match | Source, origins and actual matcher |
| [REP9](TASK-LEAN-AFTER-476.md#rep9) | Study shared demand for a constructor without its fields | Context theorem or separating client |
| [REP10](TASK-LEAN-AFTER-476.md#rep10) | Relate decision maps together with their constraint logs | One-step branch simulation |
| [REP11](TASK-LEAN-AFTER-476.md#rep11) | Transport four source observations to generated examples | Four independently checked clients |
| [I25](TASK-LEAN-AFTER-476.md#i25) | Reuse evidence for shared bindings | Proof construction and sharing regressions |
| [I26](TASK-LEAN-AFTER-476.md#i26) | Prove site flatness without a large case split | Checked list proof and typing costs |
| [I27](TASK-LEAN-AFTER-476.md#i27) | Simulate mixed Lean and Agda integration offline | Feasibility, safety and estimated queue costs |

Keep production and the single integration queue unchanged. I27 is offline only. [Compare the results](TASK-LEAN-AFTER-476.md#coordinator-handoff) after the relevant reports land.

## Lean work after REP1

The #437 assignments have landed and are [reviewed](REVIEW-LEAN-THROUGH-451.md). See [REP2](reports/REPORT-REP2.md), [REP3](reports/REPORT-REP3.md), [M13](reports/REPORT-M13.md) and [V29](reports/REPORT-V29.md). Keep the [Lean handoff](ARCHITECTURE.md#what-lean-took-from-the-cubical-pilot) in scope.

All [nine Claude Code assignments](TASK-LEAN-AFTER-451.md) from #452 have landed. The [review through #474](REVIEW-LEAN-THROUGH-474.md) records the results and recommendations. The table below records that completed round. See [current Lean assignments](#lean-after-476).

| Assignment | Ownership | Handoff |
| --- | --- | --- |
| [REP4](TASK-LEAN-AFTER-451.md#rep4) | Store simulation and canonical forms | [Full brief](TASK-REP4.md) and CA9B comparison |
| [REP5](TASK-LEAN-AFTER-451.md#rep5) | Context grammar and observation basis | [Full brief](TASK-REP5.md) with REP3 controls |
| [REP6](TASK-LEAN-AFTER-451.md#rep6) | Generated known-pair matcher proofs | Experimental command and all-level tests |
| [REP7](TASK-LEAN-AFTER-451.md#rep7) | Independent written-source reader | Binding and label controls |
| [M14](TASK-LEAN-AFTER-451.md#m14) | Bounded elimination after checked pairs | Support-two proof, costs and certificate preservation |
| [M15](TASK-LEAN-AFTER-451.md#m15) | Requested-value root sums | Request-specific exclusion and replay |
| [M16](TASK-LEAN-AFTER-451.md#m16) | Raised root bounds | Marginal gains without splits |
| [V30](TASK-LEAN-AFTER-451.md#v30) | Filter class types and coverage | Equation comparison and remaining trust |
| [I24](TASK-LEAN-AFTER-451.md#i24) | Proof registration cost | Phase timings and isolated prototype |

Leave the production interfaces fixed. On the selected combined tree the integrator runs `lake exe inventory`, even on a clean merge (the lists that it once wrote come from the build since step I43). Follow the existing queue rules.

### Delivery for each Lean assignment

- Follow [CHECKS](CHECKS.md) and the single integration queue above. Keep Lean 4.36.0, L13, D29, the public contract, toolchain and CI safeguards intact. No new axioms, proof holes, choice dependencies or audit exceptions. Keep computational evidence executable. Pin headline theorem profiles within the existing limits, at most `propext` and `Quot.sound` for these proofs. Preserve stricter local limits.
- Use the paths in the brief. Each owner supplies their own per-module records, examples, classical-free list and required imports. Keep edits to common inventory, registration and test entry points additive. The integrator resolves overlaps on the selected branch, regenerates affected records and verifies the combined tree. Leave shared design documents and other threads' tests to the coordinator.
- For a command emitting declarations include registration, injected failure, clean rollback and successful retry. Run `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory` and the applicable text, audit and self-tests. Record exact commands, local results and checks left to CI. Require the repository's checks for the selected change.
- For step S return `doc/reports/REPORT-S.md` and `doc/trace/S.md`, substituting the step name. Link each acceptance test to declarations or reproducible evidence, identify trusted inputs and unresolved cases, and separate measurements from proofs. If a proposed theorem fails, preserve the smallest counterexample, prove the useful restriction and report the remaining gap. Do not weaken the observation or silently narrow the task.

## Agda after CA39

[Interim review](REVIEW-AGDA-CA39.md) · [Dispatch](TASK-AGDA-CA40.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca39)

CA40A–L and CAF27 start independently on #1812. [M–P](TASK-AGDA-CA40.md#after-landing) require named landings. Finish outstanding CA39 work with existing owners and reserve CAU1. Codex chooses concurrency and merges. Keep new studies private.

## Agda after CA38

[Review](REVIEW-AGDA-CA38.md) · [Dispatch](TASK-AGDA-CA39.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca38)

CA39A–P and CAF26 start independently on #1761. [Q–T](TASK-AGDA-CA39.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. The programming agent (Codex) chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA37

[Review](REVIEW-AGDA-CA37.md) · [Dispatch](TASK-AGDA-CA38.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca37)

CA38A–P and CAF25 start independently on #1699. [Q–T](TASK-AGDA-CA38.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA36

[Review](REVIEW-AGDA-CA36.md) · [Dispatch](TASK-AGDA-CA37.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca36)

CA37A–P and CAF24 start independently on #1632. [Q–T](TASK-AGDA-CA37.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA35

[Review](REVIEW-AGDA-CA35.md) · [Dispatch](TASK-AGDA-CA36.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca35)

CA36A–P and CAF23 start independently on #1569. [Q–T](TASK-AGDA-CA36.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA34

[Review](REVIEW-AGDA-CA34.md) · [Dispatch](TASK-AGDA-CA35.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca34)

CA35A–P and CAF22 start independently on #1505. [Q–T](TASK-AGDA-CA35.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA33

[Review](REVIEW-AGDA-CA33.md) · [Dispatch](TASK-AGDA-CA34.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca33)

CA34A–P and CAF21 start independently on #1437. [Q–T](TASK-AGDA-CA34.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA32

[Review](REVIEW-AGDA-CA32.md) · [Dispatch](TASK-AGDA-CA33.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca32)

CA33A–P and CAF20 start independently on #1375. [Q–T](TASK-AGDA-CA33.md#after-landing) require named landings. Reserve CAU1 for the guide. Keep new studies private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA31

[Review](REVIEW-AGDA-CA31.md) · [Dispatch](TASK-AGDA-CA32.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca31)

CA32A–P and CAF19 start independently on #1312. [Q–T](TASK-AGDA-CA32.md#after-landing) require named landings. Preserve CAU1 and #1313’s owner. All new studies stay private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA30

[Review](REVIEW-AGDA-CA30.md) · [Dispatch](TASK-AGDA-CA31.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca30)

CA31A–P and CAF18 start independently on #1257. [Q–T](TASK-AGDA-CA31.md#after-landing) require named landings. Keep CAU1 assigned. Certified is installed by name. All new studies stay private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA29

[Review](REVIEW-AGDA-CA29.md) · [Dispatch](TASK-AGDA-CA30.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca29)

CA30A–P and CAF17 start independently on #1199. [Q–T](TASK-AGDA-CA30.md#after-landing) require named landings. Keep CAU1 assigned. Only CA30A installs the approved certified client. Keep automatic routing private. Claude chooses concurrency and merges. Earlier Agda lists are historical.

## Agda after CA28

[Review](REVIEW-AGDA-CA28.md) · [Dispatch](TASK-AGDA-CA29.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca28)

CA29A–P and CAF16 can start independently on #1143. [Four follow-ups](TASK-AGDA-CA29.md#after-landing) need named landings. Keep one CAU1 thread in addition to the studies. Claude checks ownership and chooses concurrency. Proposed shared changes await Tim.

## Agda after CA27

[Review](REVIEW-AGDA-CA27.md) · [Dispatch](TASK-AGDA-CA28.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca27)

Use this list for new work. CA28A–N and CAF15 start independently on #1021. [Six further studies](TASK-AGDA-CA28.md#after-landing) have explicit prerequisites. Preserve earlier owners and recheck CA26R and T after #1021. Claude chooses concurrency.

## Agda after CA26

Use the [CA26 review](REVIEW-AGDA-CA26.md), [dispatch](TASK-AGDA-CA27.md#dispatch) and [checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca26). CA27A–N and CAF14 start independently on #1005. [Six follow-ups](TASK-AGDA-CA27.md#after-landing) need named landings. Claude checks capacity and ownership first. This replaces the older start lists. Keep outstanding assignments with their owners.

## Agda after CA25

[Review](REVIEW-AGDA-CA25.md) and [briefs](TASK-AGDA-CA26.md#dispatch) from #975. Check [CA26P, R and T](TASK-AGDA-CA26.md#after-landing) against their original gates.

## Agda after CA24

[Review](REVIEW-AGDA-CA24.md) · [Task briefs](TASK-AGDA-CA25.md#dispatch) · [Checkpoint](HANDOVER-AGDA.md#checkpoint-after-ca24). Fifteen independent starts from #926. Check local owners and preserve earlier studies. Claude chooses concurrency. Earlier dispatch lists are historical.

| Work | Studies |
| --- | --- |
| Packages | A solver keys, B status evidence, C settlement |
| Counting and pages | D exact blocks, E prefix bounds, F success selection, G pricing, H stable slices |
| Sessions | I repeated openings, J validation and moves, K probes |
| Arithmetic and products | L denominations, M fuel increments, N cumulative checks |
| Audit | CAF12 isolated retries |
| [After landing](TASK-AGDA-CA25.md#after-landing) | O visible answers, P scoped reuse, Q origins, R interval preservation, S classes, T funded moves |

## Agda after CA23

[CA23 review](REVIEW-AGDA-CA23.md) and [CA24 and CAF11 briefs](TASK-AGDA-CA24.md) from #863.

## Agda after CA22

[Review](REVIEW-AGDA-CA22.md) · [Task briefs](TASK-AGDA-CA23.md#dispatch). Fifteen studies can start independently on #766. Claude chooses concurrency after checking assignments. Preserve CA22P and other existing work, including #785, #807 and #812. This dispatch supersedes the earlier lists.

| Area | Studies |
| --- | --- |
| Checkpoints | CA23A retention, B validation, C observation, D cumulative replay limit |
| Answers | E refinement, F bounds, G first solution, H slices, I shared bit, J order |
| Clients | K independence, L productive reading, M fees, N symmetry |
| Audit | CAF10 import order on clean builds |
| [After landing](TASK-AGDA-CA23.md#after-landing) | O portable marks, P selection, Q pricing, R continuations, S projection |

## Agda after CA21

Read the [review](REVIEW-AGDA-CA21.md) and [briefs](TASK-AGDA-CA22.md#dispatch). Fourteen studies start independently on #746. Preserve earlier owners and the separate CA20G landing. Review the declaration gap before any decision on the audit split. Leave both the gate and CI unchanged.

| Area | Available work |
| --- | --- |
| Audit | CAF9A declaration policy prototype, CAF9B joint import checks |
| Checkpoints | CA22A discard prior pages, B mark identity, C bounded observers |
| Plans and answers | D weighted waits, E prefix demand, F success order, G success selection, H open keys, I bounds |
| Generated clients | J product continuation, K decided overlap, L status cost |
| [After landing](TASK-AGDA-CA22.md#after-landing) | M portable restart, N source product, O quick reports, P fee client |

## Agda after CA20

Read the [review](REVIEW-AGDA-CA20.md) and [CA21 briefs](TASK-AGDA-CA21.md#dispatch). All fifteen can start independently on #708. Check ownership first. Keep pending CA20 and CAF8 work under its own briefs, including individual landings for the two repairs. Earlier start lists are historical.

| Area | Studies |
| --- | --- |
| Checkpoints | A compressed metering, B compiled restart, C cross-store replay, D bounded validation |
| Assignments | E fate counts, F order criterion, G rank and selection, H refining halts |
| Visibility | I nonuniform private weights, J distinct projections |
| Generated clients | K quick report sharing, L indexed keys, M partial demand, N supply separation, O fee semantics |

## Agda after CA19

The [review after #653](REVIEW-AGDA-AFTER-653.md) covers all thirteen landed studies. [Fourteen assignments](TASK-AGDA-CA20.md#dispatch) can start locally on the same fixed tree. Claude chooses concurrency. Earlier Agda dispatch tables are historical. Give repairs separate landings and check affected clients on selection. Keep existing queue rules.

| Area | Available work |
| --- | --- |
| Generated clients | [CA20A](TASK-AGDA-CA20.md#ca20a) indexed outcome, [F](TASK-AGDA-CA20.md#ca20f) guard support, [M](TASK-AGDA-CA20.md#ca20m) fee status |
| Solver | [B](TASK-AGDA-CA20.md#ca20b) shared routes, [C](TASK-AGDA-CA20.md#ca20c) assignment order, [D](TASK-AGDA-CA20.md#ca20d) stops, [E](TASK-AGDA-CA20.md#ca20e) weighted counts |
| Compiled repairs | [G](TASK-AGDA-CA20.md#ca20g) interruptible steps, [H](TASK-AGDA-CA20.md#ca20h) report sharing |
| Replay | [I](TASK-AGDA-CA20.md#ca20i) one-pass metering, [J](TASK-AGDA-CA20.md#ca20j) smaller checkpoints, [K](TASK-AGDA-CA20.md#ca20k) changing stores, [L](TASK-AGDA-CA20.md#ca20l) independent subsearch |
| Audit | [CAF8](TASK-AGDA-CA20.md#caf8) isolated root jobs |

## Agda after CA18

The [review through #652](REVIEW-AGDA-THROUGH-652.md) closes the #626 assignments. [All thirteen briefs](TASK-AGDA-CA19.md#dispatch) can start independently at #652. Claude chooses parallelism according to capacity. Earlier Agda dispatch tables and slot limits are historical. Keep the single integration queue and current pilot rules.

| Area | Available assignments |
| --- | --- |
| Solver clients | [CA19A](TASK-AGDA-CA19.md#ca19a) aliases, [B](TASK-AGDA-CA19.md#ca19b) conditional draws, [C](TASK-AGDA-CA19.md#ca19c) runtime residuals, [D](TASK-AGDA-CA19.md#ca19d) private unknowns, [E](TASK-AGDA-CA19.md#ca19e) counting |
| Generated guards | [F](TASK-AGDA-CA19.md#ca19f) evidence, [G](TASK-AGDA-CA19.md#ca19g) discovery, [H](TASK-AGDA-CA19.md#ca19h) status |
| Search clients | [I](TASK-AGDA-CA19.md#ca19i) occurrence transport, [J](TASK-AGDA-CA19.md#ca19j) page marks, [K](TASK-AGDA-CA19.md#ca19k) interruption, [L](TASK-AGDA-CA19.md#ca19l) replay |
| Checks | [CAF7](TASK-AGDA-CA19.md#caf7) parallel source checks in isolation |

## Agda after CA17

Read the [review through #621](REVIEW-AGDA-THROUGH-621.md) and [current dispatch rules](TASK-AGDA-CA18.md#dispatch). Earlier Agda dispatch tables below are historical. CA14C has landed and passed scope review. Check ownership first, including work already delivered through groups. Reconcile CA17E with #586. Preserve existing assignments. Use up to four Agda slots total, starting locally and staggering integration.

| Priority | Work |
| --- | --- |
| First available | [CA15A](TASK-AGDA-CLP.md#ca15a) actual solver readout, [CA18A](TASK-AGDA-CA18.md#ca18a) labelled prefixes, [B](TASK-AGDA-CA18.md#ca18b) generated hints, [C](TASK-AGDA-CA18.md#ca18c) residual regions |
| Refill | [D](TASK-AGDA-CA18.md#ca18d) repeated draws, [E](TASK-AGDA-CA18.md#ca18e) cached bands, [F](TASK-AGDA-CA18.md#ca18f) interruptible compressed stores, [G](TASK-AGDA-CA18.md#ca18g) sustained width, [H](TASK-AGDA-CA18.md#ca18h) counting fibres |

## Agda after the shared changes

Read the [review](REVIEW-AGDA-AFTER-564.md) and [handoff rules](TASK-AGDA-ROUNDS.md#dispatch). Check local ownership. Give ready earlier work priority. The shared stack through #568 and the CA13 studies have landed, clearing the old CA14 and CA16 release checkpoint. Preserve their bases, owners and remaining dependencies, especially CA14C before CA15A. The active roots job now requires inventory entries at selection even for older branches.

| Brief | Question | Priority |
| --- | --- | --- |
| [CA17A](TASK-AGDA-ROUNDS.md#ca17a) | Which order does an initial price limit induce? | Local first |
| [CA17B](TASK-AGDA-ROUNDS.md#ca17b) | Can reopening a frontier pause midway? | Local first |
| [CA17C](TASK-AGDA-ROUNDS.md#ca17c) | When should a search restart instead of keeping work? | Local first |
| [CA17D](TASK-AGDA-ROUNDS.md#ca17d) | What does compressing waiting states cost? | Reserve |
| [CA17E](TASK-AGDA-ROUNDS.md#ca17e) | Which certificates can a consuming stream reader offer? | Reserve |
| [CA17F](TASK-AGDA-ROUNDS.md#ca17f) | Does projecting a record repeat a compiled search? | Reserve |

## Agda work alongside CA14

Read [the review after #559](REVIEW-AGDA-AFTER-559.md) and [dispatch rules](TASK-AGDA-AFTER-559.md#dispatch-and-handoff). All ten CA13 and CAF5 studies have landed. Offer up to two additional local slots from this table only, independent of CA14 and CA15. Count parked work. The release checkpoint has cleared. Keep current owners and stage submissions.

| Brief | Question | Priority |
| --- | --- | --- |
| [CA16B](TASK-AGDA-AFTER-559.md#ca16b) | Preserve occurrence identity across compressed releases | Local first |
| [CA16C](TASK-AGDA-AFTER-559.md#ca16c) | Validate cache reuse using visited keys | Local first |
| [CA16A](TASK-AGDA-AFTER-559.md#ca16a) | Walk a stream with compressed decisions | Alternative |
| [CA16D](TASK-AGDA-AFTER-559.md#ca16d) | Continue after a short-circuit list observation | Alternative |
| [CA16E](TASK-AGDA-AFTER-559.md#ca16e) | Check renaming beneath nested binders | Reserve |
| [CAF6](TASK-AGDA-AFTER-559.md#caf6) | Measure Agda study group assignment offline | Reserve |

## Agda during the CA13 backlog

Read the [review through #553](REVIEW-AGDA-THROUGH-553.md) and [start and release rules](TASK-AGDA-AFTER-528.md#when-to-start). Use [one fixed implementation base](TASK-AGDA-AFTER-528.md#common-brief). Give review and integration priority. No pending implementation or sibling is a prerequisite.

| Brief | Question | Timing |
| --- | --- | --- |
| [CA14A](TASK-AGDA-AFTER-528.md#ca14a) | Prove that a cut hides only failures | Local only until checkpoint |
| [CA14B](TASK-AGDA-AFTER-528.md#ca14b) | Drive a search without exposing past states | Local only until checkpoint |
| [CA14C](TASK-AGDA-AFTER-528.md#ca14c) | Relate Boolean draws to satisfying valuations | Reserve |
| [CA14D](TASK-AGDA-AFTER-528.md#ca14d) | Solve the equal-denomination case | Reserve |
| [CA14E](TASK-AGDA-AFTER-528.md#ca14e) | Check a pair binder under an outer binder | Reserve |
| [CA14F](TASK-AGDA-AFTER-528.md#ca14f) | Select a payment with occurrence evidence | Reserve |

## Constraint logic programming in Agda

Read [the CA13H explanation](NOTE-CA13H.md) and [architecture principles](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations). Keep [CA14C](TASK-AGDA-AFTER-528.md#ca14c) independent. Its follow-up connects actual solver enumeration to search after that proof lands. The [CA15A–E reserve briefs](TASK-AGDA-CLP.md#dispatch-and-dependencies) also cover partial demand, constraint domains, residual answers and pruning. Keep the [existing release checkpoints](TASK-AGDA-AFTER-528.md#when-to-start) and give current owners and integration priority.

## Agda work from the landed CA11 baseline

All ten have PRs. Preserve their owners and the [original scope](TASK-AGDA-PARALLEL-502.md#start-now). See the [previous review](REVIEW-AGDA-DURING-502.md) for the rationale.

| Brief | Assignment |
| --- | --- |
| [CA13A](TASK-AGDA-PARALLEL-502.md#ca13a) | Stream answers with a terminal status |
| [CA13B](TASK-AGDA-PARALLEL-502.md#ca13b) | Compress the pausable frontier |
| [CA13C](TASK-AGDA-PARALLEL-502.md#ca13c) | Prove exactly-once delivery across collections |
| [CA13D](TASK-AGDA-PARALLEL-502.md#ca13d) | Compute a payment threshold and count |
| [CA13E](TASK-AGDA-PARALLEL-502.md#ca13e) | Infer freshness for allocating recursion |
| [CA13F](TASK-AGDA-PARALLEL-502.md#ca13f) | Catch correlated binder errors |
| [CA13G](TASK-AGDA-PARALLEL-502.md#ca13g) | Observe lazy list constructors and fields |
| [CA13H](TASK-AGDA-PARALLEL-502.md#ca13h) | Preserve correlations between finite unknowns |
| [CA13I](TASK-AGDA-PARALLEL-502.md#ca13i) | Justify projected keys for cached answers |
| [CAF5](TASK-AGDA-PARALLEL-502.md#caf5) | Rehearse the two-class audit on a copy |

## Independent Agda work during CI

**Previous dispatch.** CA11B and CA12A–I have PRs. Leave completion and review with their owners. Use the [new dispatch](#agda-work-from-the-landed-ca11-baseline) for spare slots.

Keep [CA11 and the foundation tasks](#agda-after-ca10j) with existing owners. Read the [snapshot review](REVIEW-AGDA-THROUGH-488.md) and [common brief](TASK-AGDA-AFTER-488.md#start-now). Fill free slots from the following nine rows on the fixed #488 baseline. No pending result is a prerequisite. If capacity is limited prioritise B, C, D, E and G. The coordinator owns subsequent integration and audit reconciliation.

| Brief | Assignment |
| --- | --- |
| [CA12A](TASK-AGDA-AFTER-488.md#ca12a) | Enumerate occurrences by increasing price |
| [CA12B](TASK-AGDA-AFTER-488.md#ca12b) | Account for failing paths in exhaustion |
| [CA12C](TASK-AGDA-AFTER-488.md#ca12c) | Compose costs through shared decisions |
| [CA12D](TASK-AGDA-AFTER-488.md#ca12d) | Solve the bounded payment relation directly |
| [CA12E](TASK-AGDA-AFTER-488.md#ca12e) | Derive translations for deterministic recursion |
| [CA12F](TASK-AGDA-AFTER-488.md#ca12f) | Translate calls of arbitrary arity |
| [CA12G](TASK-AGDA-AFTER-488.md#ca12g) | Give pair elimination a source meaning |
| [CA12H](TASK-AGDA-AFTER-488.md#ca12h) | Check a declaration against an independent source |
| [CA12I](TASK-AGDA-AFTER-488.md#ca12i) | Reuse the lookup path when splitting |

## Agda after CA10J

[CA10J](reports/REPORT-CA10J.md) closes the previous round. Read the [independent review](REVIEW-AGDA-THROUGH-474.md) and [common brief](TASK-AGDA-AFTER-474.md#common-brief). The CA11 baseline was #474 and CAF3 started after #479. [CAF4](TASK-CAF4.md) has its own brief. Retain existing assignments and do not restart landed work. One owner per row, separate worktrees and PRs. If capacity is limited give CAF3, B, H, A and F first access. Run timing sessions separately on a shared host. No thread waits for a sibling.

| Brief | Assignment |
| --- | --- |
| [CA11A](TASK-AGDA-AFTER-474.md#ca11a) | Isolate the answer interface |
| [CA11B](TASK-AGDA-AFTER-474.md#ca11b) | Measure demand with a stable reference |
| [CA11C](TASK-AGDA-AFTER-474.md#ca11c) | Compress long decision paths |
| [CA11D](TASK-AGDA-AFTER-474.md#ca11d) | Make store and scheduler changes commute |
| [CA11E](TASK-AGDA-AFTER-474.md#ca11e) | Price individual occurrences |
| [CA11F](TASK-AGDA-AFTER-474.md#ca11f) | Resume a bounded search |
| [CA11G](TASK-AGDA-AFTER-474.md#ca11g) | Link a generated match to dependent bind |
| [CA11H](TASK-AGDA-AFTER-474.md#ca11h) | A bounded change-making query |
| [CA11I](TASK-AGDA-AFTER-474.md#ca11i) | Repair the memory comparison |
| [CAF3](TASK-AGDA-AFTER-474.md#caf3) | Audit [verified core and executable support](ARCHITECTURE.md#agda-audit-classes-and-strictness) separately. Strict is permitted only in support. |
| [CAF4](TASK-CAF4.md) | Verify the #6990 example and prepare unsent upstream drafts. Tim decides contact. |

Use the single integration queue. Keep shared changes on disposable copies for this round. The coordinator owns the [subsequent joint review](TASK-AGDA-AFTER-474.md#joint-review-after-landing). CAF4 does not gate that review. These tasks do not depend on Lean or restart CU implementation.

## Agda after the joint review

**All eight have landed, and the joint step is [reported](reports/REPORT-CA10J.md).** Its section 7 has four decisions for Tim. The plan below is kept as the record of how they were run.

The following instructions applied to the completed round. See the [previous assessment](REVIEW-AGDA-THROUGH-451.md).

| Brief | Independent deliverable |
| --- | --- |
| [CA10A](TASK-CA10A.md) | A small certificate for answer occurrences. Use CA8 and the source evaluator. |
| [CA10B](TASK-CA10B.md) | An independently justified right-first search. Export the reader for later adaptation. |
| [CA10C](TASK-CA10C.md) | Account for the baseline search cost. Check the comparison model and isolate rendering. |
| [CA10D](TASK-CA10D.md) | A persistent decision trie. Prove ordered agreement even at cuts. |
| [CA10E](TASK-CA10E.md) | Progress across fuel budgets. Preserve labelled positions as fuel increases. |
| [CA10F](TASK-CA10F.md) | A source-linked workload with sharing. Use the baseline store and export the workload. |
| [CA10G](TASK-CA10G.md) | Compatible occurrences for dependent sequencing. Test the limits of the pairing theorem. |
| [CAF2](TASK-CAF2.md) | Check the evidence for each Agda root. Keep the diagnostic matrix isolated. |

**Ownership.** For each CA10 letter use only `agda/clients/<code>/` (module prefix matching the full uppercase task code), `agda/test/refused/<code>/` and an isolated `agda/<lowercase-code>/` for scripts, benchmarks and I/O drivers. CAF2 owns only `agda/caf2/` under Agda. Each author also owns `doc/reports/REPORT-<code>.md` and `doc/trace/<code>.md`. Propose shared changes in the report. Leave existing pilot files, indexes, generator, CI and pins to the coordinator. No symlinks.

**Checks for each PR.** Run [agda/scripts/check.sh](../agda/scripts/check.sh) from a clean tree with the existing pin. Follow [CA8 §4](TASK-CA8.md#4-foundational-safeguards). Start new checked modules with `{-# OPTIONS --safe --cubical-compatible #-}`. Keep warnings fatal. Give each refusal its own `-- expect:` diagnostic, `-- because:` where needed, and an accepted twin. Exclude postulates, unsafe overrides, replacement code and unchecked termination from proofs. Keep I/O separate. Add no new erased or full Cubical theorem clients. CAF2's isolated probes are deliberately outside the verified roots.

For every new primary root inspect a fresh Agda `--dependency-graph` and effective modes through the closure. Record external assumptions and distinguish builtins from project imports. Do this directly without waiting for CAF2. The pilot checks Search.Consumer's closure. Run isolated programs separately on clean copies and record commands and results. Escalate and qualify any affected claim immediately while unrelated work proceeds.

**Common measurements for C, D and F.** Preserve the CA8 list baseline. For up-to use n = 0, 1, 100, 300, 600, 900, 1200, 1500 with fuel n, plus selected zero, intermediate and excessive budgets. F uses its own size series and includes up-to 600 for calibration. Validate ordered answers and status before timing. Include a mode forcing every value (report status, count and sum of numeric components) alongside full rendering. A checksum alone cannot validate order or multiplicity. Record inputs, flags, revisions, machine, warm-up, at least five interleaved samples for timed comparisons, median and range, elapsed and CPU time, allocation and maximum residency. Separate build, startup, parsing and output where possible. Set and report resource limits and censored runs. Avoid competing benchmark runs on one machine. Repeat paired comparisons on the same host before drawing conclusions across reports.

**Handoff.** One PR per thread with base, tested revision, files, exact replay, results, failure cases, proof maintenance cost and open premises. Use the single integration queue. After individual reviews the coordinator should join A and B on their common source, check the completed bag and a label-sensitive client, and apply E only where its hypotheses hold. Run F with D against the original, using C's controls. Recheck the combined roots with CAF2. Record the joint result, including any unresolved adapter or performance gap, and consider G separately for reuse. Bring interface, store, host and foundational decisions to Tim. No production adoption, external contact or new CU work follows automatically.

## Five parallel Agda assignments

**All five have landed** ([CA8](reports/REPORT-CA8.md), [CA9A](reports/REPORT-CA9A.md), [CA9B](reports/REPORT-CA9B.md), [CA9C](reports/REPORT-CA9C.md), [CAF1](reports/REPORT-CAF1.md)), and the [joint review](REVIEW-CA8-CAF1.md) accepts them. The plan below is kept as the record of how they were run, and of who wrote which paths.

The following instructions applied to the previous round only.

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

[CA6](reports/REPORT-CA6.md) and its [independent review](REVIEW-CA5-CA6.md) conclude the original feasibility study. Tim has chosen to retain its checked reference and pursue two new questions. Following the [CA7 and CU0 review](REVIEW-CA7-CU0.md), Tim authorised five parallel investigations. They are done and [reviewed together](REVIEW-CA8-CAF1.md). The Cubical evidence is provisional, since [CAF1](reports/REPORT-CAF1.md) reproduced the foundational issues on the pin. CA10 tested the core interface and CAF2 audited its foundations. Lean remains the production host. Neither a favourable Agda result nor a compiler experiment changes that decision automatically.

### CA — Could we develop CLeaP for production on Agda?

| Step | Evidence for the next decision |
| --- | --- |
| [CA7](TASK-CA7.md) | [Interface experiment](reports/REPORT-CA7.md). A compiled client uses explicit maps and imports an erased theorem. CA8 builds on this result. |
| [CA8](TASK-CA8.md) | [Reported](reports/REPORT-CA8.md). One certificate in the core covers generated `upTo` at every number, fuel and value, and a compiled client can demand it without univalence. Tim chose the core certificate as its interface on 24 December, with univalence only in separate proof modules. |
| [CA9A](TASK-CA9A.md) | [Reported](reports/REPORT-CA9A.md). Uniqueness for the named observations forces the conversion and its laws, in the core. A local pattern to copy, and no framework. |
| [CA9B](TASK-CA9B.md) | [Reported](reports/REPORT-CA9B.md). Three laws about lookup make stores interchangeable for every client. Use the relation. Agreement key by key isn't enough for constraints. |
| [CA9C](TASK-CA9C.md) | [Reported](reports/REPORT-CA9C.md). Ways to compute a pair are the compatible pairs of ways to compute its sides. In general this is no pullback. |
| [CAF1](TASK-CAF1.md) | [Reported](reports/REPORT-CAF1.md). All four issues are real on the pin, and no available Agda is free of them. The core isn't exposed. |
| CA10 | [Joint report](reports/REPORT-CA10J.md). [Seven compatible-core investigations and a parallel CAF2 audit](#agda-after-the-joint-review). Test the smaller certificate, a second scheduler, progress, store cost, shared workloads and dependent sequencing. |
| CA12 | [Nine independent experiments](#independent-agda-work-during-ci) from landed #488 while CA11 integrates. |
| CA11 and CAF3 | [Parallel assignments](#agda-after-ca10j) after the [independent review](REVIEW-AGDA-THROUGH-474.md). Test application use, responsiveness, provenance and proof coverage. |
| CA40 | [Minimum guard replies, counting costs and recovery](#agda-after-ca39). |
| CA39 | [Minimum guards, reusable joins and transcript recovery](#agda-after-ca38). |
| CA38 | [Direct counting, overlap bounds and restart evidence](#agda-after-ca37). |
| CA37 | [Overlap witnesses, selection costs and saved sessions](#agda-after-ca36). |
| CA36 | [Saved row meaning, guarded queries and partial counts](#agda-after-ca35). |
| CA35 | [Dependent draws, sparse counts, saved work and costs](#agda-after-ca34). |
| CA34 | [Source questions, block counts, replay schedules and decoder costs](#agda-after-ca33). |
| CA33 | [Source and fuel, exact counts, shared places and resource limits](#agda-after-ca32). |
| CA32 | [Connector proofs, intersection bounds, portable places and session costs](#agda-after-ca31). |
| CA31 | [Certified example, union bounds, batch selection and saved searches](#agda-after-ca30). |
| CA30 | [Certified client, projection bounds, batch routes and session budgets](#agda-after-ca29). |
| CA29 | [Client proofs, counting, saved sessions and cost bounds](#agda-after-ca28). |
| CA28 | [Solver decisions, funded pages, selection and probe bounds](#agda-after-ca27). |
| CA27 | [Solver guarantees, projection, resource limits and CI placement](#agda-after-ca26). |
| CA26 | [Verdicts, updates, records and memory measurements](#agda-after-ca25). |
| CA25 | [Packages, counts, observers and audit trials](#agda-after-ca24). |
| CA24 | [Search clients and token audit](#agda-after-ca23). |
| CA23 | [Checkpoints, answers, clients and import order](#agda-after-ca22). |
| CA22 | [Search clients and audit evidence](#agda-after-ca21). |
| CA21 | [Executable checkpoints, operations on answers and generated clients](#agda-after-ca20). |
| CA20 | [Executable clients and solver composition, alongside CAF8](#agda-after-ca19). |
| CA19 | [Solver clients and readers, alongside CAF7](#agda-after-ca18) from #652. |
| CA18 | [Connecting the Agda studies](#agda-after-ca17) from #621. |
| CA17 | [Search clients and rounds](#agda-after-the-shared-changes) after CA14G. |
| CA16 and CAF6 | [Six independent investigations](#agda-work-alongside-ca14) on the landed CA13 results. |
| CA15 | [Constraint solver investigations](#constraint-logic-programming-in-agda) in reserve. |
| CA14 | [Two local tasks and four reserves](#agda-during-the-ca13-backlog) from #528. |
| CA13 and CAF5 | [Ten independent assignments](#agda-work-from-the-landed-ca11-baseline) from #500 during the CA12 queue. |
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
