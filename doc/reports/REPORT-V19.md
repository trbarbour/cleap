# Report: step V19 (records for unnamed function values; what would retire a refusal)

21 December 2026 · brief: `doc/TASK-V19.md` · ruling: Fable's ruling on V19 (P1 to P9, in the thread) · design: `doc/DESIGN.md` Q25 · code: `Cleap/Bridge/Regions.lean` (`FnBase`, `FnRef`, `Callee.value`, sections "V19" and "Step V19.4"), `Cleap/Meta/CaseTree.lean` (`FnBaseRec`, `FnRefRec`, `UseRec.applyFn`, `UseRec.applyUnknown`), `Cleap/Meta/Lift.lean` (`sourceRef`, `liftExprRef`, `liftValueApp`), `Cleap/Meta/PairTarget.lean` (section `RecordValidate`: `NoRecordCause`, `Verdict.noRecord`, `readValue`, `retCheck`, `spineReceiver`, `recordOutcomes`), `Audit/Coverage.lean` (records pin family) · tests: `Cleap/Bridge/V19Tests.lean`; pins `Audit/pins/records/` · trace: TRACE V19 (`doc/trace/V19.md`)

**Status: V19.1, V19.2 (J2, J3, J4, parameters' later arrows; J5 by the conservative route), V19.3 and V19.4 (D1, D2) complete. No production verdict changed (diffed over every keyed body, section 4). Every new theorem depends on at most `[propext, Quot.sound]`.** T2's two J5 contract lines are not met: no contract command was built (Fable's P9 allowed this).

## Three findings for Tim

1. **Of the 46 bodies V18 could not judge, 39 now have a record and validate; 7 still have none, for two reasons the reader states.** Six reach a function value through `Boundaries.forward.L`, which returns its parameter rather than a lambda: J4 needs a syntactic lambda to tie a summary to, so these stay "no record: returns no syntactic lambda". One (`Admissible.apps`, and the new fixture `V10Tests.headApp`) applies a function taken from a list by a pattern: the receiver really is unknown, and J5's conservative route keeps it without a record. Nothing is guessed.
2. **One new disagreement, of the kind V18 already found.** `List.zipWith.G` had no record (its function parameter is used at its second arrow); now the validator accepts it and production refuses it by G3, as for `List.filter.G` and `lamRec.G`. Production's verdict stands. D2 proves the at-most-one-continuation property for the matcher on numbers; `List.zipWith.M1.L` and `List.filter.M1.L` match on lists, which D2 does not cover (section 3).
3. **J7 and J8 are now theorems about definitions, not declarations.** D1 is proved from `recLS`'s equations through an invocation relation indexed by depth; D2 from `IsCaseG`/`IsCaseL`, whose instances hold by `rfl` on the generated matcher. That is what separates D2 from the lifter's record `LiftSummary.consumers`, which only says a consumer is a matcher.

## 1. Theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V19.1, J1 | Done | `Verdict` has three outcomes: `accept`, `refuse why`, `noRecord cause` with `NoRecordCause` (no key, unknown receiver, arity unverified, returns no syntactic lambda, too many alternatives). The records pin family: `Audit/pins/records/<Module>.pin`, one line per keyed body (`validated`, `failed`, or `no record: <cause>`), written by `lake exe coverage --repin` and compared by `lake exe coverage`. No total is pinned |
| T1 | Done | `headApp`, `apps`: "no record (unknown receiver `head_1`)", not a failure; `mutSwap.G`: no key |
| V19.2, J2 | Done | A `let`-bound function value: the lifter records the binder's reference (`FnRefRec`, base `lam i`), the reader finds the same reference from the body (`ReadCtx.refs`). `letFn.L` validated; `mutLetFn.L` refused |
| J4 | Done | A function returned past a lifted function's group: base `ret f`. The reader checks the callee's `.L` telescope against `groupArity` and that the return is a syntactic lambda (`retCheck`), following chains of returns through lifted calls that cover exactly their group; a supply-less callee is accepted only when the returned lambda uses no supply. `y8.L`, `sharedAlias.L` validated; `oldAttribution` (the attribution V18 used) refused; `forward.L`'s clients have no record (finding 1) |
| Parameters' later arrows (P6) | Done for record and reader | Base `param k`, arrow `j`. `apply2.L` and `List.foldl` validated; `mutFoldl.G` refused. Instantiation (V13.5) knows no arrows: it refuses a delegation to a later arrow rather than bind a summary at arrow 0 (P6 test) |
| J3 | Done | A choice between function values: base `choice site a b` (binary, recursive). Validated per assignment of each choice site (at most 16 assignments, else "too many alternatives"). `y9.L`, `y7.L` validated; `mutY9.L`, `mutY7.L` refused |
| J5 | Conservative route only | An unknown receiver gives "no record", with the local's name. No contract command (section 5) |
| P2 | Done, differently | `Callee.value (r : FnRef)` is a constructor of its own, not a rendering into `Callee.fn`: injective by construction (`FnRef.render_injective`, no axioms) |
| T3, V19.3 | Done | `List.foldl.G`: validated (was no record). `RegressFuns.foldl.G`: validated (was no record). `Admissible.apps.G`: no record, unknown receiver (was no record, no cause). `Admissible.queryChoice.L` (a stored lambda): still refused |
| V19.4, D1 (J7) | Done for the one-recursive-call shape | `J7` stated in general over an invocation relation and local digits. `Invoked`: one rule per equation of `recLS`, tied to it by `Invoked.reaches` (depth 0 is the step applied, reached along the path) and `Invoked.nest` (depth `k + 1` is depth `k` of the recursive call the step receives). `Invoked.supply`: depth `k` receives exactly `deep k s`. `Invoked.unique`: guard re-enters the same invocation, choice and hole are exclusive alternatives, so a path has at most one invocation per depth. `recLS_J7`, `recLS_fresh_disj`: distinct invocations on one path have disjoint fresh regions after rebasing (`disj_paths`) |
| V19.4, D2 (J8) | Done for the matcher on numbers | `J8` stated in general: the matcher's result is one `MatchTree`, the same for all continuations, with the continuations at its leaves. `caseL_j8`: every `L` with `IsCaseL` over `G` with `IsCaseG`, at every fuel and scrutinee, by induction on the scrutinee; the narrowed hole's lower level is eliminated by the levels' equations (cut at fuel 0). `caseL_j8_regions`: the continuations take no supply, so everything the matcher exposes is the scrutinee's or one leaf call's |
| T4 | Done | `dupM` (calls `c₁` on its own result): `¬ J8`, separated by two instantiations of `c₁` (identity and successor). `exclM` (two exclusive alternatives, each calling once): J8 holds. J7 is not vacuous: `sameSupply` (a recursive call handed the caller's supply) fails it. `caseRec`'s generated matcher satisfies J8 |
| T5 | Done | V18's tests, the `mut*` fixtures and I6's forwarding refusals unchanged; `inertArg` treats a function value with a reference as never inert (new receivers grant no whole-supply permission) |
| Axioms | Done | `#print axioms` pinned in V19Tests: `recLS_J7`, `recLS_fresh_disj` `[propext, Quot.sound]`; `caseL_j8`, `caseL_j8_regions` `[Quot.sound]`; `FnRef.render_injective` none |

## 2. What still has no record, and why

At the time of writing (counted once, not pinned): 571 keyed bodies; 558 validated, 5 failed, 8 with no record. The V18 baseline on `main` before this step was 570 bodies, 519 validated, 5 failed, 46 with no record; `V10Tests.headApp` is new.

| Bodies | Cause | What would give them a record |
| --- | --- | --- |
| `Boundaries.separateForward.L`, `Boundaries.sharedForward.L`, `Capability.narrowed.L`, `Capability.starved.L`, `Combinations.e2b.L`, `Combinations.e2c.L` | `forward.L` returns its parameter: there is no lambda to tie a returned summary to | A summary for a returned parameter: the callee's summary would be "whatever the argument's", an instantiation through the call (V13.5) with arrows, which V13.5 lacks (P6) |
| `Admissible.apps.G`, `V10Tests.headApp.G` | The receiver is an element of a list bound by a pattern | A contract at the use (J5), or a typing of lists of function values with one summary for every element |

## 3. What J7 and J8 need beyond the one shape

Before G3 could be retired for a shape (J9), both properties must hold for that shape's recursion and consumer, and the walker's regions must be connected to them:

1. **J7 for every recursion the lifter emits**, not only `recLS`: recursions over other types, several recursive calls in one level (out of scope here), and recursions whose step itself re-enters at its own supply. The invocation relation should be generated with the lift (one rule per equation, as `IsCaseG` is), so that `Invoked.unique` is checked per level.
2. **J8 for every generated matcher**: matchers on lists and other inductive types (`List.filter.M1.L`, `List.zipWith.M1.L`), nested matchers, and matchers with more than one unary continuation. The proof of D2 is generic in `G` and `L`; a version per lifted type needs its `IsCase` structure generated and its instances proved by `rfl`.
3. **The bridge from the validator to the properties.** The validator accepts `lamRec.G`, `List.filter.G`, `List.zipWith.G` from records. A retirement would need a theorem that a body the validator accepts, with consumers satisfying J8 and recursions satisfying J7, has the support the production check protects. That theorem does not exist yet.
4. **Rebased lambdas inlined twice** (`lamRec.G`): J7 is about invocations of a recursion; a lambda copied by inlining needs the same statement for copies of a lambda, each with its own supply.

## 4. Production verdicts

Production's checks (`recCallFault`, `sharedRecSupply`) are not edited. To check that nothing else moved them, I computed `productionVerdict` and the record key's hash of every keyed body on `main` (b5da21f) and on this branch, over the main environment and each separately loaded module: the verdicts are identical for every body present on both, and every lifted body's hash is unchanged. The only additions are the new fixtures (`headApp.G` and, after the review, `V18Lams.rnA`, `rnB`, `chooseParams`, `chooseLets`, `letInLet`, `aliasParam`, `letRedex`, `choicePartial`, `retUnderLet`, `useRetUnderLet`), all accepted.

## 5. Choices made (small and reversible)

- **`Callee.value` instead of a rendering into `Callee.fn`** (deviation from P2). A constructor of its own makes injectivity a fact of the type; V18's theorems needed one added case.
- **What the reader reads uncrossed.** Inside a `let`-bound value, only a supply lambda, leading `let`s, a choice's identifier and alternatives, and an application with a reference are read as the value; everything else is read as V18 read it (crossed). Reading more uncrossed accepted V18's mutant `mutClosure`.
- **Chains of returns.** `retCheck` follows a returned lambda through lifted calls that cover exactly their group, up to depth 8, checking each callee; a supply-less callee is accepted only if the returned lambda uses no supply.
- **J5's contract command is not built.** The conservative route is J5's own alternative; a contract command emits or registers, so it would need a registration fixture and a rollback test with a retry. T2's "accepted with a correct contract" and "refused with a wrong one" are unmet.
- **Choice assignments are capped at 16**, per Fable's ruling; above it the body has no record ("too many alternatives"). No body in the tree reaches it.

## 6. Fixes after Codex's review of PR 275

- **Lambda references numbered per unit.** The lifter numbers lambdas across the whole lift run, the reader per body; `renumberLams` mapped a lambda's scope but not a reference `lam i` to it, so a `let`-bound lambda in the second unit of a group was refused. References are now renumbered with their scopes, through choices (`renumberBase`). Fixture `V18Lams.rnA`/`rnB` (a mutual group, a lambda in each unit): both validate.
- **A closed supply in a chosen function's arguments.** `readSpine` skipped a supply argument it could not place, so a choice between function values applied to `[]` hid a delegation. It now refuses it, as the ordinary walk does, and reads a function value handed on crossed. Mutant `mutSpine.L`: refused.
- **A choice between locals.** A bare local in a choice's alternative (a parameter, a `let`-bound lambda) was not resolved, so `let h := f <|> g; h 0` had no record. The reader now resolves it as it does an application. Fixtures `V18Lams.chooseParams`, `V18Lams.chooseLets`: both validate.
- **A `let` ending in a bare local.** `let h := (let g := fun y => …; g); h x`: the lifter resolved the inner body only when it built a value, so `h` was an unknown receiver. It now resolves the body as any value (`liftExprRef`), and the reader follows. Fixture `V18Lams.letInLet`: validates.
- **One form for a parameter's first arrow.** Through an alias (`let h := f; h 0`) the lifter recorded a delegation to the parameter and the reader a function value; both now use `valueCallee`. Fixture `V18Lams.aliasParam`.
- **A `let` bound to a redex** whose body is a lambda: the redex now carries its body's reference. Fixture `V18Lams.letRedex`.
- **A partially applied choice of functions** (`let h := (f <|> g) z`) now names the choice past the arrows it fed, in the lifter (`liftValueApp` stamps the reference) and the reader. Fixture `V18Lams.choicePartial`.
- **A returned call under a `let` it uses**: `retCheck` opens each `let` as a local before inspecting the returned call, which before was ill-scoped and refused. Fixture `V18Lams.useRetUnderLet`.
- **A supply captured by a partial application** (round 6, a soundness finding): `let h := g (site 0 s)` fed an arrow its supply but not its value, so `h` could run `g` twice with one supply while the record held one delegation. An application that stops after a supply is now read crossed (`endsMidArrow`), unless what remains starts a new arrow (a supply) or is no function: a lifted function of arity 0 at its own supply completes its group; a lifted call still owing an argument does not, whether its last argument is the supply (round 7) or a value after it (round 8, both Codex P1). The rule is now one test: an application that has fed any supply is read as a named value only if its remaining type starts a new arrow or is no function. Mutants `mutCapture.L`, `mutCaptureVal.L` (refused) and `mutCaptureRet.L` (not validated).
- Apart from the closed supply in a chosen function's arguments (round 1) and the captured supply (rounds 6 to 8), every gap the review found failed safe (no record, or a refusal of a valid body).
- `#logic_summary apply2` moved into `V18Lams`, whose generated declarations an audit job checks (coverage E6).

## 7. Known incomplete shapes (fail safe)

After five rounds of Codex review, each finding a new syntactic form that the lifter's and the reader's two resolvers of function-value references handle differently, Fable ruled (21 December): only a finding that makes the validator accept what it should not, or that changes a production verdict or lifted body, blocks; a shape that gets "no record", or a refusal of a valid body, is a known limit, recorded here with the fixture that pins its outcome, so a later change that turns it into "validated" is visible. The structural fix (one resolver, on the lifted term, owned by the reader; the lifter keeps the sites it hands out and its lambda numbering) is proposal P4 below, for a brief of its own.

| Shape | Outcome | Pinned by |
| --- | --- | --- |
| A function value returned as a parameter, not a lambda (`Boundaries.forward.L`) | no record: returns no syntactic lambda | `Audit/pins/records/` for `Boundaries`, `Capability`, `Combinations` |
| A function taken from a list by a pattern | no record: unknown receiver | `V10Tests.headApp`, `Admissible.apps` (V19Tests T1, records pins) |
| A lambda stored in a list (`List.L.cons`) | refused | `Admissible.queryChoice.L` (V19Tests T3) |

**The reader swept for silent skips** (Fable's ruling, step 2). The one unsound gap found by review was the reader passing over a supply without recording, refusing or noting it. Every branch of `readGo`, `readValue`, `readSpine`, `readFnArg`, `checkRef` and `spineReceiver` that returns without pushing an occurrence was checked: `readGo`'s default (`fvar`, `const`, literals, sorts, binder types) holds no supply application; a supply in argument position is recorded (`basePath`), or refused (`isSupplyArg`) in the ordinary walk and, since round 1, in a chosen function's spine; `let`-bound supplies are refused; a choice's identifier is read before its alternatives; administrative alternatives are skipped only whole, after V18's check. The sweep found no further gap, but Codex's next round found one it missed: a supply captured by a partial application bound with `let` (section 6, round 6), where the reader did record the supply, uncrossed, under a value that could run twice. A mechanical count of supply-typed occurrences against those read would not have caught it; it was not added.

Tim confirmed this rule on 21 December: a Codex finding that is fail safe and pinned counts as resolved, with a row here and no code change.

## 8. Proposals

- **P1.** Generate the invocation relation and the `IsCase` structure with each lift, with instances by `rfl`, so J7 and J8 become checked per level (section 3, items 1 and 2).
- **P2.** Extend V13.5's instantiation with arrows, so a parameter's later arrow and a returned parameter (`forward.L`) can be instantiated rather than refused.
- **P3.** Decide whether J5's contract command is wanted; it would give `apps` and `headApp` a checked record under an assumption.
- **P4.** One resolver for function-value references, on the lifted term, owned by the reader (Fable, 21 December): the lifter records which sites it handed to which application and its lambda numbering; the receiver's name is filled in when the record is built, by the reader's resolver over the lifted body, joined by site path. The comparison with the body (J10) stays; mutants that misname a receiver replace the lost cross-check. Ends the lifter/reader asymmetry behind section 7.

## 9. Before landing: step V20.0 (doc/TASK-V20.md W1, W2)

**W1, lambda numbering.** The coverage check examines every generated declaration of the tree: the run's own output gives the same count expected, examined and met for declarations, proofs, gates and types (`lake exe coverage`, exit code 0). A new mutual fixture, `V18Lams.rcA`/`rcB`, has a lambda in the first unit and, in the second, a direct receiver (`lam 1`) and a choice receiver (`choice 4 (lam 1) (lam 2)`). Its record validates. Three mutants of the record are refused (V19Tests, "V20.0"): the direct receiver swapped to the earlier unit's lambda (index wrong, scope right); the same in the choice's arm; and the scope's index swapped with the references unchanged (index right, scope wrong). Pins changed only for `Cleap.Bridge.V18Lams` (the new fixture's declarations and records).

**W2, `readSpine`'s two answers.** A supply handed to a chosen function value that isn't a scope's by literal sites is now split by whether its owner is established. Closed (no locals) or built from a scope's supply: a known violation, refused with the supply. Built from some other local (a parameter's projection, say): no record, with the typed cause `unknownSupplyOwner` naming the local. An argument that is no supply, by `isSupplyArg` (the ordinary walk's test), is read as the ordinary walk reads it. Tests: `mutSpine2.L` (the closed `[]` at the second arrow, after a legal first) refused; `mutOwner.L` (`p.1` of a parameter) has no record, reason printed; `mutSpine.L` (closed `[]` at the first arrow) still refused.

Production verdicts and body hashes are unchanged for every keyed body, separate modules included; the only new lines are the two fixture bodies (`/mnt/project-files/v19/prod-after.txt`).
