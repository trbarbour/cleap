# Report: step E1, tier 2 surface (parts E1.5 and E1.6)

16 December 2026 · Claude, for Timothy Barbour · Brief: `doc/TASK-E1.md` (E1.5, E1.6; tests T6, T7, T8) · Traceability: `doc/TRACE.md` §18.2

Parts E1.5 and E1.6 ran in a thread of their own, in parallel with E1.1–E1.4 (generator proofs). The parts share no code: this work touches `liftRigid` in `Cleap/Meta/Lift.lean` and adds new files. Fable was consulted twice, as Tim's standing rule asks: on the precondition surface (finding 1) and on the proof route for T8 (finding 3). Neither question needed escalation.

## 1. Status

| Part / test | Status | Where |
| --- | --- | --- |
| E1.5: checked preconditions | Done, with K8 revised to K8′ (finding 1) | `liftRigid`, `liftDite`, `preconditionOf` in `Cleap/Meta/Lift.lean` |
| T6 | Done: positive ground call equals the embedded result (both forms, by `rfl`, no axioms); a negative call is `fail`; under a shared choice only the bad branch fails; fuel 0 on a free argument gives `narrowingCut` and is not exhaustive; `Nat.sub` with `b ≤ a`; the emitted term is the generic reading of `if h :`; 12 pinned refusals | `Cleap/Tests/Precondition.lean` |
| E1.6, T7: instances | Done: each case pinned as accepted with its answers or refused with its message | `Cleap/Tests/RigidInstances.lean` |
| E1.6, T8: grounding | Done, with the theorem for every fuel *and every budget* (finding 3) | `KicsLean/Grounding.lean`, `Cleap/Tests/Grounding.lean` |

**Pinned axioms.** `d62_embed` and `dCoin_generic`: none. `idFree_never_exhaustive` (and the generic `searchAt_known_hole_not_exhaustive`): `propext`, `Quot.sound`. Within L13.

**Pinned counts changed deliberately.** `usePred` in `Cleap/Tests/Rigid.lean` (RK6) was a refusal ("decidable preconditions have no surface yet") and is now accepted, with answer `0`. It adds one generated declaration, and with E1.1 and E1.3 (PRs 48, 49) two generated proofs (`usePred.R`, `usePred.good`). On main after PR 49 the audit pins become 108 declarations and 193 proofs (`Cleap/Tests/SumTo.lean`) and 526 declarations and 655 proofs (`Cleap/Tests/Audit.lean`).

**Checks.** `lake build --wfail`, `lake test` (audit: no violations, R9: no `Classical.choice`), and every script in `doc/CHECKS.md` pass. `KicsLean/Grounding.lean` joins the migrated list of `scripts/check-classical.sh`.

## 2. Findings

### Finding 1 (material): K8's literal form can't be written on nondeterministic arguments

K8 asked that a tier 2 callee whose last argument is a proof be emitted as `rigidDec`. But logic definitions are elaborated against **opaque** placeholders (`Cleap/Placeholders.lean`), deliberately, so that nothing false can be proved about a skeleton. So a proof argument exists only when the arguments are closed and ground: `divP six two (by decide)`. A negative call, `let c := coin; divP six c h`, a call on a parameter or on a free variable can't be written. Most of T6 was unwritable under K8 as stated.

**Decision (Fable, recorded as K8′ in the brief).** The request is Lean's own dependent `if`:

    if h : p x then f x h else failed

It is the generic reading DESIGN already gives for `if h :` ("`Decidable p` becomes the lifted `Bool`… `h` erased"), restricted to a tier 2 then branch and a `failed` else branch. It is Q19's "explicit request to check an obligation on each ground alternative", needs no new syntax or constant, and the proof is a hypothesis, so the source type-checks for any argument. `rigidDec f n x` is by definition `known n x (fun a => if h : p a then embed (f a h) else fail)`, so the emitted term is exactly that reading (`dCoin_generic`, by `rfl`). The literal form is kept: it covers closed proofs.

**Conditions** (each refused with a pinned message otherwise): the then branch is one call of a tier 2 function taking `h` as its last argument; the else branch is `failed`; the condition is the callee's precondition at the call's arguments (definitional equality: a stronger condition with a proof term over `h` is refused, a recorded limit); every value argument the condition mentions is a local variable, so that the condition and the call see one value (call-time choice); the `if`'s `Decidable` instance is the one generated code finds (D31).

### Finding 2: what the instance check (K9) covers

`preconditionOf` synthesises `Decidable (p a b)` with the value arguments abstract and every other argument instantiated from the call, which is the instance problem the generated `rigidDec2 f lvl x y` solves. It refuses a local instance, a noncomputable constant in the instance, and `Classical.choice` reached computationally (A1's check 2 walk, `compConsts`/`compAxioms`, reused from `Cleap/Meta/Audit.lean`). With `open Classical`, `Classical.propDecidable` is found and refused as noncomputable (pinned). The `Classical.choice` branch is defence in depth: a computable instance that reaches `Classical.choice` computationally can't be compiled, so it has no test.

The check that the `if`'s condition equals the callee's precondition can't fail on code that type-checks (the then branch would not elaborate); it stays as an assertion.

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

- A proof term over `h` in the then branch (`if h : b ≠ 0 then div a b (pos_of_ne h)`): would need the emitted `f` to be a lambda over source types; refused for now.
- The general `if h :` lift (D21's `Decidable p` to lifted `Bool`).
- Evidence (`q.R`) for queries with `rigidDec` comes from E1.1's `rigidDec_mono'` (PR 48): `dCoin.R`, `dShared.R`, `pFree.R` exist and are pinned, `dCoin.R.search 8` is exhaustive. Queries that take no supply (`d62`) get no `R`, by the generator's existing rule.
- `pp.explicit` in the instance-mismatch message.
