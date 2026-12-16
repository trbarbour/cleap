# Report: step E1, tier 2 surface (parts E1.5 and E1.6), revised by step E2

16 December 2026 · Claude, for Timothy Barbour · Brief: `doc/TASK-E1.md` (E1.5, E1.6; tests T6, T7, T8) · Traceability: `doc/TRACE.md` §18.2 · Revised by step E2 (`doc/TASK-E2.md`, D35; `doc/TRACE.md` §22), section 5

**Reading note.** Step E2 changed the meaning of the checked conditional before PR 47 merged: the condition is now tested first, and it is matched before any unfolding (D35). Sections 1–4 describe E1.5/E1.6 as revised; section 5 reports step E2. Where they differ, section 5 wins.

Parts E1.5 and E1.6 ran in a thread of their own, in parallel with E1.1–E1.4 (generator proofs). The parts share no code: this work touches `liftRigid` in `Cleap/Meta/Lift.lean` and adds new files. Fable was consulted twice, as Tim's standing rule asks: on the precondition surface (finding 1) and on the proof route for T8 (finding 3). Neither question needed escalation.

## 1. Status

| Part / test | Status | Where |
| --- | --- | --- |
| E1.5: checked preconditions | Done, with K8 read through D35 (finding 1, section 5) | `liftRigid`, `liftDite`, `preconditionOf` in `Cleap/Meta/Lift.lean` |
| T6 | Done: positive ground call equals the embedded result (both forms, by `rfl`, no axioms); a negative call is `fail`; under a shared choice only the bad branch fails; fuel 0 on a free argument gives `narrowingCut` and is not exhaustive; `Nat.sub` with `b ≤ a`; the emitted term is the condition-first reading of `if h :` (changed by E2); 12 pinned refusals | `Cleap/Tests/Precondition.lean` |
| E1.6, T7: instances | Done: each case pinned as accepted with its answers or refused with its message | `Cleap/Tests/RigidInstances.lean` |
| E1.6, T8: grounding | Done, with the theorem for every fuel *and every budget* (finding 3) | `KicsLean/Grounding.lean`, `Cleap/Tests/Grounding.lean` |

**Pinned axioms.** `d62_embed` and `dCoin_generic`: none. `idFree_never_exhaustive` (and the generic `searchAt_known_hole_not_exhaustive`): `propext`, `Quot.sound`. Within L13.

**Pinned counts changed deliberately.** `usePred` in `Cleap/Tests/Rigid.lean` (RK6) was a refusal ("decidable preconditions have no surface yet") and is now accepted, with answer `0`. It adds one generated declaration, and with E1.1 and E1.3 (PRs 48–50) two generated proofs (`usePred.R`, `usePred.good`). On main after PR 50 the audit pins become 108 declarations and 201 proofs (`Cleap/Tests/SumTo.lean`) and 526 declarations and 669 proofs (`Cleap/Tests/Audit.lean`).

**Checks.** `lake build --wfail`, `lake test` (audit: no violations, R9: no `Classical.choice`), and every script in `doc/CHECKS.md` pass. `KicsLean/Grounding.lean` joins the migrated list of `scripts/check-classical.sh`.

## 2. Findings

### Finding 1 (material): K8's literal form can't be written on a choice, so the request is `if h :`

K8 asked that a tier 2 callee whose last argument is a proof be emitted as `rigidDec`. Logic definitions are elaborated against **opaque** placeholders (`Cleap/Placeholders.lean`), deliberately, so that nothing false can be proved about a skeleton. So the source can't assume any fact about a choice or a free variable: `let c := coin; divP six c h` has no `h` to write. A proof can still exist for an unknown argument when the obligation holds for every value, such as the reflexive `subP a a (Nat.le_refl _)` (TASK-E2 K4, test P5). An earlier version of this report said a proof exists "only when the arguments are closed and ground"; that was wrong.

**The request (D35, which replaces the brief's K8′).** The request is Lean's own dependent `if`:

    if h : p ys then f xs h else failed

It is Q19's "explicit request to check an obligation on each ground alternative", needs no new syntax or constant, and the proof is a hypothesis, so the source type-checks for any argument. Its reading is **condition first** (TASK-E2 K1): make known the arguments `ys` that the condition mentions, decide `p` on each ground alternative, `fail` where it is false, and only where it holds make the other arguments known and call `f`. When the condition mentions every value argument this is `rigidDec`/`rigidDec2` (A6, by `rfl`); otherwise it is `rigidCond2a` or `rigidCond2b` (`KicsLean/Rigid.lean`). PR 47 first emitted the strict `rigidDec2` in every case, which made every argument known before the test (section 5, design finding E2-1). The direct call `f xs proof` with a proof Lean accepts stays strict in every argument (K4, D20).

**Conditions** (each refused with a pinned message otherwise): the then branch is one call of a tier 2 function taking `h`, literally, as its last argument; the else branch is `failed` (K6); the condition is, syntactically after instantiating metavariables and before any unfolding, the callee's precondition applied to local variables that are value arguments of the call (K2; instance arguments compared at reducible transparency); it mentions at least one value argument; the `if`'s `Decidable` instance is the one generated code finds (D31).

### Finding 2: what the instance check (K9) covers

`preconditionOf` synthesises `Decidable (p a b)` with the value arguments abstract and every other argument instantiated from the call, which is the instance problem the generated `rigidDec2 f lvl x y` solves. It refuses a local instance, a noncomputable constant in the instance, and `Classical.choice` reached computationally (A1's check 2 walk, `compConsts`/`compAxioms`, reused from `Cleap/Meta/Audit.lean`). With `open Classical`, `Classical.propDecidable` is found and refused as noncomputable (pinned). The `Classical.choice` branch is defence in depth: a computable instance that reaches `Classical.choice` computationally can't be compiled, so it has no test.

In PR 47 the check that the `if`'s condition equals the callee's precondition compared up to definitional unfolding, and so could not fail on code that type-checks. Step E2 made it syntactic (K2), so it now refuses conditions that type-check, such as `hiddenDemand` (section 5).

### Finding 3 (material): "`narrowingCut` at every fuel" is false; "never exhaustive" is true

Fable's measurement: a round of `idN free` at fuel `k` visits `2k + 3` nodes, with the two cut nodes last. With the default budget of 10⁶, a round at a fuel of about 500 000 or more stops on `budgetCut` before it reaches the cut. So T8 states **no fuel and no budget gives an exhaustive round** (`idFree_never_exhaustive : ∀ k budget, … .exhaustive = false`), and `#guard`s `narrowingCut` itself for fuels 0 to 8.

The proof has three reusable parts in `KicsLean/Grounding.lean`: `bfs_clean` (a round with neither cut flag met no `cut` at or below a queued map, by induction on the budget, following `bfs_eq`); `probe_known_need` and `probe_known_cut` (the tree of `known k (hole i) κ` along `k + 1` successor decisions), stated over any result type satisfying `ProbesLikeN` so that a generated type gets them by transport; and `searchAt_known_hole_not_exhaustive`. The generated `N.L` satisfies `ProbesLikeN` by `Transport.probe_eq` (`Cleap/Tests/Grounding.lean`).

### Finding 4: instances behave as D31 intends

- A local, higher-priority instance is honoured: the generated code is elaborated in the same scope, so it finds the same instance and the answers follow it. The same instance passed explicitly where it isn't in scope is refused. The message prints both instances as `instHMul`, because they differ only in an implicit argument; a clearer message would print with `pp.explicit` (small follow-up).
- A `BEq` that disagrees with `=` is accepted, and its answers follow the instance (`0 == 2` is `true` modulo two).
- Two instances that unfold to the same term are accepted (comparison at default transparency).
- A noncanonical `OfNat` is refused like every numeric literal (D9, out of scope).

### Finding 5: strictness order is visible (T8c)

Tier 2 makes its arguments known left to right. `firstN failed (free)` fails before narrowing and is exhaustive with no answer; `firstN (free) failed` narrows first, every branch fails, and the cut at the fuel limit remains. Both are what R6 (strict in every argument) predicts, but only the second is "not exhaustive". A user who reorders arguments changes the flags, not the answers.

## 3. Choices made

- A callee with a precondition must be applied to every argument; a partial application is refused (its closure type would contain a proof).
- The precondition must be the callee's **last** binder, over one or two value arguments (`rigidDec`, `rigidDec2`); three is refused.
- A result type that depends on the proof is refused with its own message, checked before dependence on a value argument.
- The general lift of `if h :` (any branches) is not attempted; it is refused with a message naming the supported shape.

## 4. Open items

- A proof term over `h` in the then branch (`if h : b ≠ 0 then div a b (pos_of_ne h)`): would need the emitted `f` to be a lambda over source types; refused for now. Under D35 it also needs a rule for which arguments the condition mentions when the condition is not the callee's precondition.
- The general `if h :` lift (D21's `Decidable p` to lifted `Bool`).
- Evidence (`q.R`) for queries with `rigidDec` comes from E1.1's `rigidDec_mono'` (PR 48), and for `rigidCond2a`/`rigidCond2b` from `rigidCond2a_mono'`/`rigidCond2b_mono'` (E2): `dCoin.R`, `dShared.R`, `pFree.R` exist and are pinned, `dCoin.R.search 8` is exhaustive. Queries that take no supply (`d62`) get no `R`, by the generator's existing rule.
- `pp.explicit` in the instance-mismatch message.

## 5. Step E2: checked conditionals that test their condition first

Brief `doc/TASK-E2.md` (from `doc/REVIEW-39-53.md` §1, D35). All four parts are done; K3's fallback was not needed. `main` (34cfad0) was merged into PR 47's branch first (E2.0): the one conflict, the end of `KicsLean.lean`, keeps both `import KicsLean.Constrained` and `import KicsLean.Grounding`; both test families are in `CleapTests.lean`, and both module lists in `scripts/check-classical.sh`.

### 5.1 Status

| Criterion | Status | Evidence |
| --- | --- | --- |
| PR 47 mergeable, every check of `doc/CHECKS.md` passing | Done | `lake build --wfail`, `lake test`, all scripts, on the integrated branch |
| K2 implemented; P2 passes | Done | `guardDiff` in `Cleap/Meta/Lift.lean`; `hiddenDemand` refused with the subterm named |
| K1 implemented with A1–A7 | Done | `rigidCond2a`, `rigidCond2b` (`KicsLean/Rigid.lean`); `KicsLean/RigidCond.lean` |
| P1–P8 pass | Done | `Cleap/Tests/Precondition.lean` |
| Report and TRACE §22 | Done | this section; `doc/TRACE.md` §22 |

| Theorem | Statement | Lean names | Axioms |
| --- | --- | --- | --- |
| A1 | embedded arguments: `embed (f …)` if the condition holds, `fail` if not | `rigidCond2{a,b}_embed_pos`, `…_embed_neg` | none |
| A2 | monotone in fuel and arguments (`KnownMono`) | `rigidCond2{a,b}_mono'` | none |
| A3 | goodness preserved (`KnownSW`, `EmbedSW`) | `rigidCond2{a,b}_good'` | none |
| A4 | soundness under a coherent valuation | `rigidCond2{a,b}_sound` | none |
| A5 | completeness; fuel for the condition's argument only when it fails, for both when it holds | `rigidCond2{a,b}_complete_pos`, `…_complete_neg` | none |
| A6 | `rigidDec`/`rigidDec2` are the condition-first reading when the condition mentions every argument | `rigidDec_condFirst`, `rigidDec2_condFirst` (`rfl`) | none |
| A7 | values of the strict call are values; a false condition on a ground alternative is `fail` whatever the other argument | `rigidCond2{a,b}_of_strict`; `…_embed_neg`, `p4_zero_branch` | none |

Every theorem is axiom-free, below the brief's bound of `propext` and `Quot.sound`; the pins are in `Cleap/Tests/Precondition.lean`.

| Test | Result |
| --- | --- |
| P1 `zeroDivisor` | `([], true)` at fuel 0, 1 and 4. PR 47 gave `([], false)` with a narrowing cut |
| P2 `hiddenDemand` | refused: "…is not its precondition at these arguments `0 < toNat b` before unfolding (D35): its subterm `keep b Logic.failed` stands where the precondition has `b`" |
| P3 `sharedOut` | `([0, 1], true)`: `0/2 + 0` and `1/2 + 1`; the dividend's choice is decided once for both uses |
| P4 `p4` | values `[0, 0, 1]` at fuel 3 with a narrowing cut: the zero branch contributes nothing and narrows nothing; theorem `p4_zero_branch` for every fuel and any dividend |
| P5 `subSelf` | `subP a a (Nat.le_refl _)` on a choice: accepted, emitted as `rigidDec2` (`subSelf_strict`, `rfl`), answers `[0, 0]` |
| P6 `p6` | local high-priority `decPos2`: the generated term is `known … (fun a => @dite _ (Pos2 a) (decPos2 a) (fun h => embed (predPos2 a h)) (fun _ => fail))` (`p6_term`, `rfl`), answer `[0]` |
| P7 | T6a–T6e, T6g, T7 and T8 unchanged. T6f (`dCoin_generic`) changed: its condition mentions only the divisor, so the term now makes the divisor known first and the dividend only where the condition holds |
| P8 | `#logic_outcomes` for `zeroDivisor`, `sharedOut`, `p4`: iterates proved, good proved, exact proved, source unsupported |

### 5.2 Design findings against D35 and K1–K7

- **E2-1 (K1 confirmed, material for the meaning).** The strict reading is observably worse, not merely slower: on `zeroDivisor` it narrows a variable the condition never needed and loses exhaustiveness at every fuel (`([], false)` against `([], true)`). Reading the condition first fixes the flag without changing any answer set on the tests (P7: every answer pin of PR 47 is unchanged). D35 is right to make this a matter of meaning.
- **E2-2 (K1, a law gap).** A7's first half ("every value of the strict call is a value of the condition-first call") can't be proved from `KnownLaws` alone: the laws bound fuel only from below (`known_complete` needs `need σ x ≤ n`), so knowing that the strict call reached a value does not give the fuel the reordered call needs. The theorems take both fuel hypotheses. A law "`known n x κ` has a value only if `need σ x ≤ n`" would remove them; it holds for the generated types but is not a `KnownLaws` field. **Proposal:** add it as an optional law (say `KnownExact`) if a later theorem needs fuel-free refinement; not needed now.
- **E2-3 (K2 confirmed).** Comparing up to unfolding was the root of `hiddenDemand`: `keep b failed` unfolds to `b`, so the condition looked right while in logic code it is a strict call on `failed`. A syntactic match (instance arguments at reducible transparency) is enough for every accepted test; nothing that should be accepted was refused. The error names the first differing subterm, which is the one the user wrote.
- **E2-4 (K4, wording).** A proof can exist for an unknown argument when the obligation holds for every value; the placeholders' opacity only stops a proof from assuming facts about a choice. Section 2, finding 1 is corrected. Such calls stay strict, which is right: no condition is decided, so there is nothing to reorder.
- **E2-5 (K5 confirmed).** The decider in the generated term is the instance the source elaborated, including a local higher-priority one (P6). The precondition's instance is still checked against the one generated code would synthesise (D31, `preconditionOf`), so a decider passed explicitly out of scope remains refused.
- **E2-6 (K7 confirmed).** Two lemma registrations per walker (`rigidCond2{a,b}_mono'` in `cleap_mono`, `…_good'` in `cleap_good`) were enough for the generator to prove `iterates` and `good` for every query using the form; no walker logic changed. The audit lists both combinators as rigid with argument `f`.
- **E2-7 (D35, arity).** With two value arguments there are exactly four condition shapes: none, first, second, both. "Both" is `rigidDec2`, "first" and "second" are the new combinators, and "none" is refused (choice 1 below). A callee with three value arguments under a precondition is still refused, as in E1.5; generalising would need a combinator per subset or a list-based `known`, and no use has been seen.

### 5.3 Choices this brief didn't fix

1. A condition that mentions **no** value argument (e.g. `0 < 1`) is refused with a pinned message (`useConst`). It could be decided once before any argument, but that is a third reading with no use yet; refusing is the reversible choice.
2. The proof in the then branch must be literally `h` (unchanged from E1.5).
3. The condition-first shapes are two named combinators, `rigidCond2a` and `rigidCond2b`, rather than inline `known` calls, so that the laws, the evidence lemmas and the audit each have one constant to name.
4. In `rigidCond2a`/`2b` the remaining argument is made known inside the success branch, once per ground alternative of the condition's argument. Because every argument is a let-bound local, the choices it contains are shared with every other use (P3), so this does not duplicate decisions.
5. K3's fallback was not used.

### 5.4 What a source rule for the dependent conditional must say

For the source slice after `doc/TASK-S3.md`, the rule for `if h : p ys then f xs h else failed`, with `f` a tier 2 callee, must say:

- **Demand order.** The values of `ys` (the condition's variables, in argument order) are demanded first and each is decided once per alternative; `p` is evaluated on the ground values; if false the result is ⊥ (no value), with no demand on `xs \ ys`; if true, the remaining arguments are demanded in argument order and the result is `f` applied to the values and the proof.
- **Sharing.** Every variable is let-bound, so the rule reads variables from the environment, not terms: a variable in both `ys` and elsewhere in the program has one value per alternative (call-time choice).
- **Side conditions** (static, as in K2): `p ys` is syntactically the callee's precondition applied to variables; the decider is the elaborated instance; the else branch is `failed`.
- **Adequacy target.** The paired theorem should mirror A4/A5: the lifted value is `embed v` iff the source rule gives `v`, with fuel needed only for `ys` when the condition fails. A general `else` branch (D34) would add a second premise and drop the "no demand on `xs \ ys`" clause only in the else branch.

### 5.5 Codex review of the E2 head (two findings, both fixed)

- **Audit coverage.** `Cleap/Tests/Precondition.lean`, `RigidInstances.lean` and `Grounding.lean` were imported after the `#audit_generated` commands, so their generated declarations got only R9. They are now imported by `Cleap/Tests/Audit.lean`; the pin moves to 554 declarations and 769 proofs (553/1 and 427/342 by profile), with no violation. Other test modules imported only by `CleapTests.lean` (`Fairness`, `Cost`, `Solver`, `Exhibits`, `Constrained`, `Capability`) belong to other steps and are left as they are; worth a sweep.
- **An instance argument only the precondition mentions.** `rebuiltMismatch` unified the callee's remaining type, precondition included, with the source's, so an instance argument that appears only in the precondition was copied from the source instead of checked: `@predW mulZero a h` was accepted while generated code would decide with `instMulNat`. Reconstruction now unifies only the result type past the proof binder; `useW` is refused with the D31 message (checked to be accepted before the fix).

### 5.6 Proposed changes to `doc/DESIGN.md` (not made, per the brief)

- D35: record that a condition mentioning no value argument is refused (choice 1), and the two-argument limit (E2-7).
- Laws of `known`: the optional upper fuel law of E2-2, if a later step needs fuel-free refinement.
