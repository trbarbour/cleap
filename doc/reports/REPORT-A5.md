# Report: step A5 (inventory, exactness at an input, one certificate library, the mismatch, sharing)

doc/TASK-A5.md, from Fable's design round (PR 277) and the decisions of PR 278. All five parts are done, in the brief's order. Trace: `doc/trace/A5.md`. `doc/DESIGN.md` is not edited.

## 1. Decisions, theorems and tests

| # | What was built | Where |
| --- | --- | --- |
| Z1 | One generated inventory. `rowsX` (extended library) and `rowsVal` (value rules) give one row per rule: demand, change of evidence, exactness, and what it answers. The joint guard has two rows, "top level" and "under `letFree` (bounds only)". `#logic_rule_inventory` checks the rows against the constructors of `CertX` and `ValCert` (a missing or a stale row fails, naming it), then prints the table and the worked case of a disabled root beneath an enabled one. The checked-in copy is the `#guard_msgs` in `A5Tests`. The hand-written table in the `AbsCases` module documentation is replaced by a pointer. | `RuleRow` (`NegTable.lean`), `rowsX`, `rowsX_spec` (`AbsCases.lean`), `rowsVal`, `inventoryXV`, `inventoryWorkedCase` (`ValRule.lean`), the two commands (`NegTableGen.lean`) |
| Z2 | Exactness at this input. `ExactKind` per root (`always`, `withinTwoRows`, `never`); `exactAtX` decides it at an input. `freeN` is exact where every peeled body has at most two leading atoms, given a proposer with the support-two property (A4's lemma, `pairTwo`). A checker carries `name`, `gaps` and `absGaps` with laws. `Status` and `AnyStatus` carry `Gaps` (checker name and the enabled searches that are inexact here), so every "no certificate found" reply names them and adds that not finding a certificate does not mean the input has a result. | `exactKindX`, `exactAtX`, `findAtX_exactAt` (`AbsCases.lean`); `TableChecker.gaps`/`absGaps`, `gaps_iff`, `Gaps` (`NegTable.lean`) |
| Z3 | A table with a root removed gets "no rule of the table applies", never a certified absence (T3, `cutLess`). A hint is a candidate checked like any other: a wrong hint gives "no certificate found" (T3, `badHint`). | `A5Tests` T3 |
| Z4 | R3's compatibility tests moved to the extended library and were compared as data with the older library's replies before it was removed (commit 42c939f, T4). Then `libA`, `libAV`, their checkers, `compatA` and the T9 adapter were removed. Kept: `Cert.toX`, `AdmA.toX` (H1) and `toX_embeds`; exactness transfers at NEG4's leaves only (`checkX_leaf_iff`). | `AbsCases.lean`, `NegTable.lean`, `ValRule.lean`; `A5Tests` T4, H1 |
| Z5 | The mismatch, minimised and recorded as a typed limit (section 3). | `Cleap/Source/CaseRefine.lean`; `PairTarget.lean`; `A5Tests` T5, H2 |
| Z6 | One leading-atom summary per proposal call (section 4). | `proposeS`, `proposeS_eq`, `findAtXS`, `findAtXS_eq` (`AbsCases.lean`); `A5Tests` T6 |
| H1 | An accepted old certificate translates to an accepted new one for the same claim. | `AdmA.toX`; `A5Tests.h1`, `h1_data` |
| H2 | Z5's minimal case: the graph's verdict, proved at source level. | `A5Tests.h2_priv`, `h2_pub`; `Cleap.Source.refineCase_iff` |
| T1–T6 | All in `Cleap/Bridge/A5Tests.lean`. T1 injects a constructor without a row into a scratch type, and the check fails. | |

Axioms: `propext` and `Quot.sound` only (pins in `A5Tests`). No `sorry`.

**One change to the supplied-checker syntax.** A supplied checker's `exact` clause is now per input, `exact (x) (h')`: a Boolean test `x` and a proof `h'` that where `x` holds and the checker returns nothing, no certificate exists (`TableChecker.ofExact` takes `x`). A universal exactness proof over the extended library is impossible for most checkers. R1Tests uses the new form.

## 2. What still depends on a removed name

Removed: `libA`, `libTableChecker`, `libRootChecker`, `tableEv_leaves`, `libAV`, `libAVChecker`, `tableEv_inlLeaves`, `compatA`, `RootX.toA?`, `tableToA`, `mem_tableToA`, `leafRoot`, `leafRoot_cert`, `libA_embeds`, `libA_adm_embeds`, `libANames`. The signature of `TableChecker.ofExact` changed.

Rename rule (CHECKS rule 7): no module changed on `main` since the branch point (bcbfa53, up to 23cabfc) uses any of these names. The combined tree builds. Within the branch every user moved to the extended library. R4.5's `admCertS` and `rootCertS?` (AbsSearch) stay, with their tests; their only checker clients were removed.

## 3. Z5: the private-result mismatch

**Minimal case.** One case split on the private `y`, returning the public input or the private scrutinee:

- `pubR`: `match y with | zero => x | succ w => w ≤ x &> x`
- `privR`: the zero branch returns `y`
- `privS`: the successor branch returns `y`

**Cause.** The lifter's case-tree recovery reads the scrutinee as the constructor inside its branch. `privR.L` passes `N.L.zero` there, and `privS.L` passes `n.succ`. `source%` keeps `var y`. So the target that `#logic_pairing` predicts from the source differs from the lifted program, and pairing fails.

**Which is right against the graph.** Both. Refining a case (binding the constructor again inside each branch and reading the variable through it) preserves `Derives` at every environment (`refineCase_iff`). H2 states the graph of the minimal bodies: at input `n`, `privR`'s body derives exactly `0` or `n`, and `pubR`'s exactly `n`.

**What was done (Fable's ruling, option (a), no escalation).** The limit is recorded with a typed reason. `findLimit` finds the first case on a variable whose branch reads it. `#logic_pairing` refuses before prediction, naming `PairingLimit.scrutineeInBranch path branch`. `pubR` and `shadowR` (a successor binder that shadows the scrutinee's name) still pair.

**The limit.** Every program that reads its scrutinee inside a branch is now unpaired, with that reason. Two options lift it:

- (b) Make the target side refine the case, with new bridge rules for the refined form.
- (c) Make `source%` produce the refined case, as the lifter does. `refineCase_iff` is the proof that the meaning is unchanged. Fable leans to (c).

**A defect found on the way.** When several trace entries share a source location, `sourceOf` takes the first one, which can attribute a message to the wrong subterm. It is recorded here and not fixed in this step.

`Cleap/Source/CaseRefine.lean` is a new module of the source semantics. It is listed in `sourceModules` and in `check-classical.sh`, and it imports only `Cleap.Source.Renaming`. **For integration:** the generator module `Cleap/Meta/PairTarget.lean` imports it, and `Cleap/Meta/Inventory.lean` lists it. Both are near the root of the generator's closure, so this PR rebuilds much of the tree.

## 4. Z6: sharing the leading-atom summary

`propose` decides, at each guard of a chain of leading atoms, the head rules, then the body, then whether any leading atom is false. That rescans every suffix, so a chain of `n` atoms costs about `n(n+1)/2` atom inspections for the fallback alone. `proposeS` computes the first false leading atom once (`AbsRules.firstFalse`, R4.5's summary) and carries it down the chain, where it inspects no atom again.

- The summary starts empty at each proposal call and at every subterm that isn't the rest of the chain (choice, pair, binding, case). It is never shared across root requests or environments, which needs D43's agreement proof.
- The checker's replay (`checkX`) never reads the summary. A wrong summary could lose a certificate but could never let a wrong one through.
- `proposeS_eq` proves that, with a summary that agrees with the chain, `proposeS` returns what `propose` returns, certificate included. `findAtXS_eq` lifts that to the search for one root.
- `rsX` and `rsXV` take `share` (default on, so the command uses the summary). T6 compares the replies of the two checkers as data, listing included, on chains that are all true, chains with a false atom late, and chains under a choice, a pair and a case split. `t6_found` checks that the inputs aren't vacuous.

## 5. Measurements

- The audit (`#audit_generated` in `AuditAll`) passes under a limit of 1,000,000k heartbeats on the branch, before and after merging `main` (limit 1,500,000; Fable's threshold for asking again is about 1,200,000).
- The full build is green on the combined tree; `lake exe coverage --repin` re-pinned it. New pins: `generated/` and `records/` for `Cleap.Bridge.A5Tests`.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | Lift the Z5 limit by option (c): `source%` emits the refined case, with `refineCase_iff` as the bridge. Then `privR` and `privS` pair, and `PairingLimit` stays for any remaining shapes. |
| P2 | Fix `sourceOf` so that a message names the subterm whose trace entry matches, not the first one at that location. |
| P3 | Share the summary across the root requests of one listing, once the agreement lemma of D43 is proved (the summary depends only on the chain and the environment entries it reads). |
| P4 | Retire `AbsSearch`'s `admCertS`/`rootCertS?`, or move them to the extended library: since A5 they have no checker client. |
