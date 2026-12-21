# Report: step P19 (typed reasons for the other connections; a binder's identity)

21 December 2026 · brief: `doc/TASK-P19.md` · design: `doc/DESIGN.md` Q24 · code: `Cleap/Meta/Reason.lean` (new: `ConnReason`, `Attempt`, `ConnRecord`, `attemptTyped`, `ProofFailure`, `TypeShape`, `TypeRole`), `Cleap/Meta/MonoTac.lean` (`BinderRef`, `introName`, `carrierName`, `walkName`, `binderOfIntro?`, `cleap_carry`, `introsCarried`, `stuckRef`, `takeStuck`, `walkStuckTag`), `Cleap/Meta/Keys.lean` (`ConnReason KeysReason`, `knotRow`, `knotsPinTable`), `Cleap/Meta/Evidence.lean` (`MonoReason`), `Cleap/Meta/Goodness.lean` (`ScopeReason`, `GoodReason`), `Cleap/Meta/Legal.lean` (`LegalReason`, `LegalDecline`), `Cleap/Meta/Typing.lean` (`TypedReason`), `Cleap/Meta/Capability.lean` (`classifyReason` generic), `Audit/Coverage.lean` (family `knots`) · tests: `Cleap/Bridge/P19Tests.lean`, fixture `Cleap/Tests/P19Fixtures.lean`; P17 and P18 tests kept (payload literals updated in P19.4) · trace: `doc/trace/P19.md` · review during the step: Fable (`/mnt/project-files/p19/fable-ruling.md`, ruling D1–D13 and an addendum D14–D21 on P19.4; no escalation)

**Status: P19.1 to P19.5 complete. P19.4 delivers identity as a coordinate in the lifted form. The source index table (Fable's D17) is a gap (§5).**

> **Every connection now records typed reasons.** Monotonicity, goodness, legality and typing fail with a value of their own inductive type, carried in the exception by one tag per connection, and classified from it. Attempt tracking, transport and presentation are shared with keys. No corpus program changed class, and no corpus program became a fault or a limit. The one exception is `withReason`'s goodness bundle, which moves from "internal error" to "unsupported" (§1.4). A reason names a binder by its position in the lifted form, never by a printed name. No statement and no existing pin moved.

## 1. Findings first

1. **One fault found and fixed** (T2 fixture `xq`). For a query whose result type has no legality lemmas (`Bx N`, a lift without a type code), legality threw Lean's own "failed to synthesize `LegalShape (Bx.L N.L)`". That is an untagged error, so it was a generator fault. `legalQuery` now checks the result type first and throws `noLemmas .result`. A first version of the check (by `ScopeWalk.isResult`) also declined two queries that legality proves (`AtomPairedGen`, `PairSourceNest` count guards caught it). The check in place asks for the `LegalShape` instance itself.
2. **The corpus meets no fault.** These are the records of every connection over the whole tree (`Cleap.Bridge.AuditAll`, every attempt), from a run on this branch:
   - no final fault;
   - no earlier fault;
   - no corpus program moved to fault or limit relative to the text classifier it replaces (Fable's A3).
3. **What a stuck walk names** (P19.4, Fable's addendum). The survey looked at every attempt of every connection.
   - Only two reasons name a binder: `WalkStuck.localApp`, inside the walk reasons of all five connections, and `KeysReason.fixedFrame`.
   - Before this step, the names at those sites were:
     - `b0` and `b2`: the statement's parameters, as the generated script introduced them;
     - `f`: rf's continuation, introduced by `intros`;
     - `a`: 65 earlier future-form attempts of match-continuation lifts, plus 2 more. The `a` is the lift's first continuation parameter, introduced anonymously by the successor case of the fuel wrapper's induction. It now records as `intro succ 2 0`.
   - No source name ever reached a stuck site. The walk introduces locals with the binder names of the lemma it applied, and the lifted lambdas are beta-reduced away.
   - Lifted binder names are not unique per lift: `Fairness.conj.M1.L` has two continuations named `c`. `b{i}` also collided with the `Approx` constructors' binders (`Connect.lean`).
   - So D7's name-keyed table was withdrawn (Fable D14).
4. **`withReason`'s bundle is unsupported, not internal.** The bundle's name `withReason.R.good` is already declared. Under the text classifier, Lean's "already declared" error was an internal error. It is now a typed `nameTaken`. The impostor case (`base.R` not generated, `twice.R`) is also `nameTaken`. `Cleap/Tests/Capability.lean`'s guard changed accordingly.
5. **A lambda-bound function applied under its lambda was misreported as a fault** (Fable D20 fixture `t3w`). With carriers in place, the local the walk introduced had no identity. The walk now names the locals it introduces (`BinderRef.walk k`), so `t3w` is an ordinary walk failure.

## 2. Reasons per connection

Counts are from one run on this branch before it merged `main` at ab83fd8 (whole tree, final reason per lift; "dependent" is a `callee` or `upstream` reason). They are the report's only totals: checked-in text states none.

| Connection | Records | Proved | Off | Faults | Most frequent causes |
| --- | --- | --- | --- | --- | --- |
| monotonicity | 909 | 807 | 0 | 0 | not connected 53 (an argument type, a universe: 21); dependent 33; a pair whose fields are not both connected 8; the walk fails 6; heartbeats 2 |
| goodness | 911 | 778 | 0 | 0 | no goodness lemmas 65 (a scrutinee type: 42); dependent 45; the walk fails 20; name taken 3 |
| legality | 909 | 661 | 0 | 0 | no legality lemmas 54; dependent 49; a query without a generated typing context 49; the walk fails 49; declined: a rigid call 45, a product 1, an embedded value 1 |
| typing | 1271 | 923 | 15 | 0 | conservation needs a goodness bridge for `Prod.L` 103; the walk fails 75; no typing lemmas 64; a query without a generated typing context 51; dependent 18; conservation: a pair result 15; conservation needs goodness 5; a pair-valued query result 1; no type code 1 |

Keys are unchanged from P18 (T1).

Every constructor of the four new reason types, and every sub-value, has a client:
- in the corpus;
- in the fixture (`pq`: legality `declined .product` and typing `pairResult`; `xq`: typing `noTypeCode` and the result's `noLemmas`);
- or at its construction site (`incomplete`, `nameTaken`, both limits, both faults).

Constructors without a client were deleted (Fable D5): monotonicity and typing `mixedScrutinees`, typing `notQuery`, and `noConserves false`. Those paths are now faults.

## 3. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P19.1, R1 | Done | `Cleap/Meta/Reason.lean`; keys use it (`ConnReason KeysReason`, `classifyAttempt`, `attempt'` = `attemptTyped`) |
| T1 | Done | `P18Tests`, `P17Tests`, `P17Fault`, `P15Inventory` built unchanged at the P19.1 commit (Fable D9); in P19.4 only payload literals change (`.localApp (.stmt 0)`) |
| P19.2, P19.3, R2 | Done | `MonoReason`, `GoodReason` and `LegalReason` (each embedding `ScopeReason`), `TypedReason`; one tag per connection |
| R3, A2 | Done | another connection's tag, or a malformed tag, is a fault (`P19Tests` A2) |
| A1 | Done | laws of every instance (`kind`, `withDetail`, round trip) |
| R4, T4 | Done | classification ignores words (`P19Tests` T4). Scratch run: the four goodness and legality "has no … lemmas" messages reworded; `P17Tests`, `P18Tests`, `P19Tests` and their imports (74 modules) built unchanged; reverted |
| T2 | Done | `P19Tests` T2: corpus kinds, construction sites, fixtures |
| R5, T3 | Done as a coordinate | `P19Tests` T3: `t3a` binder 2 and `t3b` binder 3 (same name `f`); `t3c` two parameters named `f`, the inner one told apart; `t3r` renamed, with the same identity and cause; `rf` an `intro` coordinate; `t3w` a walk local |
| A5 | Done (codec half) | round trip and no ordinary name decodes (`#guard`s, `MonoTac` examples). The continuation-versus-source half needs D17 (§5) |
| R6, T5 | Done | `knots/<Module>.pin`, generated by coverage and compared (`--repin` rewrites). Rows: internal hypotheses, public obligation verbatim, use as a call-site fact |
| R7 | Done | no vacuity column; the use column says "no call site observed uses one" |
| T6 | Done | `injM`, `injG`, `injL`, `injT`: injected fault, rolled back, retried and proved |
| A4 | Done | one attempt per lift outside keys |
| A6 | Done | typing off is a state (`offQ`); `typingSource` fixtures unchanged |
| Acceptance 1 | Done | no generated statement changed (type and generated pins agree) |
| Acceptance 2 | Done | no existing pin moved. New pins only for the new modules and the new `knots` family |
| Acceptance 3 | See trace | rename rule: renamed or retyped names are listed in the trace and checked against `main` |

The knot table on this run has 67 rows (64 future-form, 3 captured, fixtures included). The brief's 61 counted P18's corpus before this round's modules.

## 4. Deviations and choices

1. `MonoTac.WalkStuck` and the stuck reference serve every mode (`stuckRef`, `recordStuck`; they were `keysStuckRef` and `recordKeysStuck`). A walk records a goal only if it is the walk's own (`isSubjectGoal`).
2. Reserved names now appear in goal dumps inside failure details: `_b.2` for a statement binder, `succ._i.0.6` for a carried local, `_w.1` for a walk local. They replace `b2`, `a✝` and `f✝`. Proof scripts introduce parameters as `_b.i`. Every anonymous local of a group or fuel-wrapper script gets a carrier (`cleap_carry`), in all five connections.
3. The knot table has one row per lift with a future-form proof, not one per group: a group's units share its statement.
4. `noTypedExt` still has an entry for typing turned off (display), written from the record's state.
5. `Capability.classifyReason` is generic over `ConnReason`, replacing the text classifier.
6. `Cleap.Tests.P19Fixtures` imports `Cleap.Std.ProdCore` directly, as a documented importer (CO1): the public module adds the instances that remove the two reasons it tests.
7. The `intros` inside `shareGoal` and `cleap_keys_shared` are not carried. They introduce a frame and hypotheses, never an applied function, and no corpus site reaches them.

## 5. Gaps

1. **The source index (Fable D17) is not delivered.** R5 holds as "no name is identity; identity is a lifted-form coordinate". A reason says "the statement's binder 2", not "source binder 0 (`f`)". The table would be `binderExt`: a lifted declaration mapped to one origin per parameter, either a source index with an optional name, or a generated role with an ordinal. The index would come from a counter in `CaseTree`'s `LiftState`, tagged at the `newLocal` call sites, and be resolved at presentation. A5's continuation-versus-source half waits for it. The renamed parameter in T3 therefore shows the same message as the original, not a new presentation.
2. A renamed source binder keeps its classification (tested). Its new name appears only once D17 presents source names.

## 6. Rebuild set

Measured with I9's `scripts/rebuild-sets.py --touch` on the branch's changed `.lean` files: 404 of 606 modules. Per file: `MonoTac` 398, `Reason` 397, `Typing` 394, `Keys` 377. The step is near the root, as the brief said, and lands as one PR so that the tree is rebuilt for it once.

## 7. Proposals for the design

1. **Q24:** record that every connection classifies by typed reasons, that the five share `Cleap.Meta.Reason`, and that a binder is named by a coordinate in the lifted form.
2. Deliver D17 (source index per parameter) as a small follow-up near `CaseTree`. It is a near-root change, so it is best batched with another `Lift` change.
3. Consider making the walk preserve the identity of a lifted lambda (an annotation it reads before beta reduction). An interior source binder could then be named too: today a function the source binds with a lambda shows as "local k introduced by the walk".
