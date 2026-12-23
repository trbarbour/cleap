import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.TargetCompare
import Cleap.Bridge.E8Rollback
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G7Tests: the joint route's other binder order, permutation, operands, refusals

doc/TASK-G7.md G7.1, G7.3, H2, H3, H7, T4–T6; Fable's ruling on the G7 plan (A, C, E).

* **G7.3, the other order**: `mxr`, a number then a pair, both public (G6.5's query `mx` has the
  pair first; `Cleap/Bridge/G6Mixed.lean`), generated end to end, with asymmetric data.
* **T4**: two number inputs and a private pair, in both orders (`tA`: `x, z`; `tB`: `z, x`): the
  permutation theorem from `Fixed.exch_iff`, and the two graphs differ at a concrete pair.
* **T5**: an atom with a repeated operand and a zero coefficient across a public binder and a
  private one: the posted terms are the source operands in order (R3 on the new representation);
  the mutant emitter that drops cancelled operands is refused on this path too.
* **T6**: a recognised joint request whose proof fails (the injected kernel failure at
  `"readers"`): its own error, nothing left, and the retry succeeds (H2).
* **Refusals by name** (H7, Fable's ruling C): a second private unknown; a public binder after a
  private one; fields of two pairs in one atom.
* **The harness's own negative test** (G7.1): a wrong target fails.
-/

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Le Env linVal)
open Cleap.Bridge.Graph (selGraph Dom pairAt numAt LateRep CandRep)
open Cleap.Bridge (defaultSchedule scalarView)

namespace Cleap.Bridge.G7Tests

/-! ## G7.3: a number, then a pair, both public -/

set_option linter.unusedVariables false in
/-- **The other binder order**: `x` then `p`, both public. -/
@[logic] def mxr : N × N := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p

/--
info: Cleap.Bridge.G7Tests.mxr.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G7Tests.mxr.guard_shape; realisation: binding 1: free, the hole on [0], binding 2: free, the pair hole on [1]
guard: an atom of 2 terms (the number on [0], field 0; fields of the pair on [1]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source mxr
/--
info: #logic_graph Cleap.Bridge.G7Tests.mxr: 2 public binder(s), in source order (step G7; the joint route): x (leading unknown 0, the number hole on [0], read by `numAt`), p (leading unknown 1, the pair hole on [1], read by `pairAt`)
private binder: none
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G7Tests.mxr.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G7Tests.mxr.envReads`)
mxr.graph_iff: at the input x, p₁, p₂, the result v is in the graph exactly when x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂)
added: [Cleap.Bridge.G7Tests.mxr.sel,
 Cleap.Bridge.G7Tests.mxr.body,
 Cleap.Bridge.G7Tests.mxr.opened,
 Cleap.Bridge.G7Tests.mxr.iface,
 Cleap.Bridge.G7Tests.mxr.env,
 Cleap.Bridge.G7Tests.mxr.envReads,
 Cleap.Bridge.G7Tests.mxr.graph,
 Cleap.Bridge.G7Tests.mxr.pubTyped,
 Cleap.Bridge.G7Tests.mxr.graph_iff]
-/
#guard_msgs in
#logic_graph mxr public x p
/--
info: #logic_graph_sound Cleap.Bridge.G7Tests.mxr: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  mxr.soundAtRead: the same, read through mxr.graph_iff
  mxr.soundOfGraph: the closed soundness, by hiding the input
added: [Cleap.Bridge.G7Tests.mxr.graphSound,
 Cleap.Bridge.G7Tests.mxr.soundAt,
 Cleap.Bridge.G7Tests.mxr.soundOfGraph,
 Cleap.Bridge.G7Tests.mxr.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound mxr
/--
info: #logic_graph_covers Cleap.Bridge.G7Tests.mxr at Cleap.Bridge.defaultSchedule: the joint route, 2 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  mxr.coversAtRead: the same, read through mxr.graph_iff
  mxr.coveredOfGraph: the closed coverage, by hiding the input
added: [Cleap.Bridge.G7Tests.mxr.graphCovers,
 Cleap.Bridge.G7Tests.mxr.coversAt,
 Cleap.Bridge.G7Tests.mxr.coveredOfGraph,
 Cleap.Bridge.G7Tests.mxr.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers mxr

/-- The user's statements, in the source order of the binders: `x`, then the pair's two fields. -/
example : type_of% @mxr.coversAt = ∀ (x p₁ p₂ : Nat) (v : Val (.pair .nat .nat)),
    selGraph mxr.sel mxr.body (Val.ofNat x, .pair (Val.ofNat p₁) (Val.ofNat p₂), ()) v →
      ∃ σ, Dom mxr.ctx mxr.iface σ ∧ numAt σ [0] = Val.ofNat x ∧
        pairAt σ [1] = .pair (Val.ofNat p₁) (Val.ofNat p₂) ∧
        LateRep mxr.ctx defaultSchedule mxr.L scalarView σ v := rfl

abbrev in37 : Val (.pair .nat .nat) := .pair (Val.ofNat 3) (Val.ofNat 7)

/-- At `x = 2`, `p = (3, 7)`: `2 ≤ 3`, so `(3, 7)` is in the graph, hence covered. -/
theorem mxr_graph2 : selGraph mxr.sel mxr.body (Val.ofNat 2, in37, ()) in37 :=
  ⟨Total.pair (Total.ofNat 3) (Total.ofNat 7),
    .guard (Derives.let_ (u := Val.ofNat 3) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.var (Le.refl _))⟩

theorem mxr_covers2 : ∃ σ, Dom mxr.ctx mxr.iface σ ∧ numAt σ [0] = Val.ofNat 2 ∧ pairAt σ [1] = in37 ∧
    LateRep mxr.ctx defaultSchedule mxr.L scalarView σ in37 :=
  mxr.coversAt 2 3 7 _ mxr_graph2

/-! ## T4: two inputs of one type, in both orders -/

/-- `x` and `z` public, `p` private: the results `p` with `x + p.1 ≤ z`. -/
@[logic] def tA : N × N :=
  let x : N := free; let z : N := free; let p : N × N := free; atom!(x + p.1 ≤ z) &> p
/-- The same with the two public binders exchanged in source order. -/
@[logic] def tB : N × N :=
  let z : N := free; let x : N := free; let p : N × N := free; atom!(x + p.1 ≤ z) &> p

#logic_pair_source tA
#logic_pair_source tB
/--
info: #logic_graph Cleap.Bridge.G7Tests.tA: 2 public binder(s), in source order (step G7; the joint route): x (leading unknown 0, the number hole on [0], read by `numAt`), z (leading unknown 1, the number hole on [1], read by `numAt`)
private binder: one, the pair hole on [2] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G7Tests.tA.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G7Tests.tA.envReads`)
tA.graph_iff: at the input x, z, the result v is in the graph exactly when ∃ p₁ p₂, x + p₁ ≤ z ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
added: [Cleap.Bridge.G7Tests.tA.sel,
 Cleap.Bridge.G7Tests.tA.body,
 Cleap.Bridge.G7Tests.tA.opened,
 Cleap.Bridge.G7Tests.tA.iface,
 Cleap.Bridge.G7Tests.tA.env,
 Cleap.Bridge.G7Tests.tA.envReads,
 Cleap.Bridge.G7Tests.tA.graph,
 Cleap.Bridge.G7Tests.tA.pubTyped,
 Cleap.Bridge.G7Tests.tA.graph_iff]
-/
#guard_msgs in
#logic_graph tA public x z
/--
info: #logic_graph Cleap.Bridge.G7Tests.tB: 2 public binder(s), in source order (step G7; the joint route): z (leading unknown 0, the number hole on [0], read by `numAt`), x (leading unknown 1, the number hole on [1], read by `numAt`)
private binder: one, the pair hole on [2] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G7Tests.tB.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G7Tests.tB.envReads`)
tB.graph_iff: at the input z, x, the result v is in the graph exactly when ∃ p₁ p₂, x + p₁ ≤ z ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
added: [Cleap.Bridge.G7Tests.tB.sel,
 Cleap.Bridge.G7Tests.tB.body,
 Cleap.Bridge.G7Tests.tB.opened,
 Cleap.Bridge.G7Tests.tB.iface,
 Cleap.Bridge.G7Tests.tB.env,
 Cleap.Bridge.G7Tests.tB.envReads,
 Cleap.Bridge.G7Tests.tB.graph,
 Cleap.Bridge.G7Tests.tB.pubTyped,
 Cleap.Bridge.G7Tests.tB.graph_iff]
-/
#guard_msgs in
#logic_graph tB public z x
#logic_graph_sound tA
#logic_graph_covers tA
#logic_graph_sound tB
#logic_graph_covers tB

/-- `tB`'s source is `tA`'s with its first two unknowns exchanged. -/
example : source% tB = .let_ .free (.let_ .free (tA.body.rename Cleap.Bridge.Graph.swapRen)) := rfl

/-- **T4, the permutation** (S7, as step G3's): `tB`'s graph at its source order `(z, x)` is `tA`'s
at `(x, z)`. Proved from `Fixed.exch_iff`, not by evaluating either graph. -/
theorem t4_perm (x z : Val .nat) (v : Val (.pair .nat .nat)) :
    selGraph tB.sel tB.body (z, x, ()) v ↔ selGraph tA.sel tA.body (x, z, ()) v := by
  exact (Cleap.Bridge.Graph.selGraph_iff_fixed tB.opened _ _).trans <|
    (and_congr_right fun _ =>
      Cleap.Bridge.Graph.Fixed.exch_iff [⟨0, .nat⟩, ⟨0, .nat⟩] (x, z, ()) .nil tA.body v).trans
    (Cleap.Bridge.Graph.selGraph_iff_fixed tA.opened _ _).symm

/-- At `x = 0`, `z = 1`: `0 + 1 ≤ 1`, so `(1, 5)` is in `tA`'s graph, hence covered. -/
theorem t4_pos : selGraph tA.sel tA.body (Val.ofNat 0, Val.ofNat 1, ()) (.pair (Val.ofNat 1) (Val.ofNat 5)) :=
  ⟨Total.pair (Total.ofNat 1) (Total.ofNat 5), Derives.let_ (u := .pair (Val.ofNat 1) (Val.ofNat 5)) .free
    (.guard (Derives.let_ (u := Val.ofNat 1) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.var (Le.refl _)))⟩

theorem t4_covered : ∃ σ, Dom tA.ctx tA.iface σ ∧ numAt σ [0] = Val.ofNat 0 ∧ numAt σ [1] = Val.ofNat 1 ∧
    LateRep tA.ctx defaultSchedule tA.L scalarView σ (.pair (Val.ofNat 1) (Val.ofNat 5)) :=
  tA.coversAt 0 1 _ t4_pos

/-- Read with the same coordinates `(0, 1)` (so `z = 0`, `x = 1`), `tB`'s graph is empty:
`1 + p.1 ≤ 0` fails for every `p`. -/
theorem t4_swapped_empty (v : Val (.pair .nat .nat)) :
    ¬ selGraph tB.sel tB.body (Val.ofNat 0, Val.ofNat 1, ()) v := by
  rintro ⟨hv, hd⟩
  obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
  rcases Derives.guard_iff.mp hw with h | ⟨hc, -⟩
  · exact hv.ne_bot h
  · obtain ⟨u, -, ha⟩ := Derives.let_iff.mp hc
    obtain ⟨s, hs, ht⟩ := Cleap.Source.Derives.atom_one_iff.mp ha
    simp only [linVal] at hs
    split at hs
    · rename_i n s' h1 h2
      cases hs
      -- The first operand is the number `1`, the third the number `0`, by evaluation.
      have e1 : some 1 = some n := h1
      cases e1
      replace h2 : (match u.num?, some ((-1 : Int) * (0 : Nat) + 0) with
        | some m, some s => some (1 * (m : Int) + s)
        | _, _ => none) = some s' := h2
      split at h2
      · rename_i m s'' _ hs''
        cases hs''; cases h2
        simp [Cleap.Source.Rel.test] at ht; omega
      · cases h2
    · cases hs

/-- **T4, the graphs differ at `(0, 1)`**: so the permutation is needed, never a silent swap. -/
theorem t4_differ :
    ¬ ∀ v, selGraph tB.sel tB.body (Val.ofNat 0, Val.ofNat 1, ()) v ↔
      selGraph tA.sel tA.body (Val.ofNat 0, Val.ofNat 1, ()) v :=
  fun h => t4_swapped_empty _ ((h _).mpr t4_pos)

/-! ## T5: a repeated operand and a zero coefficient across a public and a private binder -/

set_option linter.unusedVariables false in
/-- `x` twice (coefficients `1` and `-1`), `p.1` with coefficient `0`: nothing is simplified. -/
@[logic] def t5 : N × N := let x : N := free; let p : N × N := free; atom!(x + 0 * p.1 ≤ x + 4) &> p

/-- The lifted program posts the three operands, in source order, the zero included. -/
theorem t5_L (n : Nat) : t5.L n KicsLean.Supply.root =
    Prod.L.guard (.prog [2])
      (.atom ⟨[(.prog [0], 1), (.arg 0 (.prog [1]), 0), (.prog [0], -1)], -4, .le⟩)
      (KicsLean.NonDet.hole (.prog [1])) := by
  cases n <;> rfl

/-- The source operands, in the same order. -/
example : source% t5 = .let_ .free (.let_ .free (.guard
    (.let_ (.fst (.var .here)) (.atom .le [(1, .there (.there .here)), (0, .here),
      (-1, .there (.there .here))] (-4))) (.var .here))) := rfl

/--
info: Cleap.Bridge.G7Tests.t5.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G7Tests.t5.guard_shape; realisation: binding 1: free, the hole on [0], binding 2: free, the pair hole on [1]
guard: an atom of 3 terms (the number on [0], field 0, the number on [0]; fields of the pair on [1]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source t5
/--
info: #logic_graph Cleap.Bridge.G7Tests.t5: 1 public binder(s), in source order (step G7; the joint route): x (leading unknown 0, the number hole on [0], read by `numAt`)
private binder: one, the pair hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G7Tests.t5.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G7Tests.t5.envReads`)
t5.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, x ≤ x + 4 ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
added: [Cleap.Bridge.G7Tests.t5.sel,
 Cleap.Bridge.G7Tests.t5.body,
 Cleap.Bridge.G7Tests.t5.opened,
 Cleap.Bridge.G7Tests.t5.iface,
 Cleap.Bridge.G7Tests.t5.env,
 Cleap.Bridge.G7Tests.t5.envReads,
 Cleap.Bridge.G7Tests.t5.graph,
 Cleap.Bridge.G7Tests.t5.pubTyped,
 Cleap.Bridge.G7Tests.t5.graph_iff]
-/
#guard_msgs in
#logic_graph t5 public x

set_option linter.unusedVariables false in
@[logic] def t5m : N × N := let x : N := free; let p : N × N := free; atom!(x + 0 * p.1 ≤ x + 4) &> p

-- The mutant that drops cancelled operands is refused on the mixed path too (R3).
set_option logic.pairSource.mutantDropCancelled true in
/--
error: #logic_pair_source: the posted atom's terms are not the source operands in order (none merged or dropped, R3):
  []
-/
#guard_msgs in
#logic_pair_source t5m

/-! ## T6: a recognised joint request whose proof fails keeps its own error (H2) -/

set_option linter.unusedVariables false in
@[logic] def t6 : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (y, y)

#logic_pair_source t6
#logic_graph t6 public p
#logic_graph_sound t6

set_option cleap.test.injectAt "readers" in
/--
error: #logic_graph_covers: the coverage of `Cleap.Bridge.G7Tests.t6` from the joint readers (`Cleap.Bridge.G7Tests.t6.graphCovers`) failed:
  cleap.test: injected kernel failure: (kernel) declaration type mismatch, 'Cleap.Meta.Atomic.injected' has type
    True
  but it is expected to have type
    False
-/
#guard_msgs in
#logic_graph_covers t6

-- Nothing of it is left.
/-- info: [false, false] -/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let env ← Lean.getEnv
  return [`graphCovers, `coversAt].map fun n => env.contains (`Cleap.Bridge.G7Tests.t6 ++ n)

-- The rollback check at the injection point, then the retry succeeds.
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCovers`: the injected kernel failure at its checkpoint "readers" left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCovers at "readers" in
#logic_graph_covers t6

/-! ## Refusals by name -/

/-- Two private unknowns (H7). Refused by step G7; since step G8.3 (H5) read by the simultaneous
extension (the pin moved; `Cleap/Bridge/G8Privs.lean` requests the claims for this shape). -/
@[logic] def two : N × N :=
  let p : N × N := free; let y : N := free; let z : N := free; atom!(p.1 ≤ y) &> (z, y)

#logic_pair_source two
/--
info: #logic_graph Cleap.Bridge.G7Tests.two: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: two, independent (both `free`, distinct roots): the number hole on [1], the number hole on [2] (realised together by the simultaneous extension, `realises_privs`; step G8.3)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G7Tests.two.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G7Tests.two.envReads`)
two.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y z, p₁ ≤ y ∧ v = Val.pair (Val.ofNat z) (Val.ofNat y) (nested existentials in binding order, one per private binder: y, z; step G9.1)
added: [Cleap.Bridge.G7Tests.two.sel,
 Cleap.Bridge.G7Tests.two.body,
 Cleap.Bridge.G7Tests.two.opened,
 Cleap.Bridge.G7Tests.two.iface,
 Cleap.Bridge.G7Tests.two.env,
 Cleap.Bridge.G7Tests.two.envReads,
 Cleap.Bridge.G7Tests.two.graph,
 Cleap.Bridge.G7Tests.two.pubTyped,
 Cleap.Bridge.G7Tests.two.graph_iff]
-/
#guard_msgs in
#logic_graph two public p

set_option linter.unusedVariables false in
/-- A public binder after a private one. -/
@[logic] def late : N × N := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p

#logic_pair_source late
/--
error: #logic_graph: the public binders [p] are not the query's first leading unknowns: on the joint route (step G7) a public binder after a private one is not read
-/
#guard_msgs in
#logic_graph late public p

/-- Fields of two pairs in one atom. -/
@[logic] def twoP : N × N := let p : N × N := free; let r : N × N := free; atom!(p.1 ≤ r.1) &> p

/--
error: #logic_graph: the pair's joint readers (as for `#logic_pair_source`) refuse: an atom on fields of two pairs (the joint route reads one pair per atom)
-/
#guard_msgs in
#logic_graph twoP public p

/-! ## G7.1: the harness refuses a wrong target -/

/-- A wrong target: `t5`'s soundness stated at `mxr`. -/
theorem wrong : KicsLean.Graph.GraphSound mxr.graph (CandRep mxr.ctx mxr.L scalarView) :=
  mxr.graphSound

/--
error: #compare_target: the statement of `Cleap.Bridge.G7Tests.t6.graphSound` is not the hand target's `Cleap.Bridge.G7Tests.wrong`:
  KicsLean.Graph.GraphSound t6.graph (CandRep t6.ctx t6.L scalarView)
against
  KicsLean.Graph.GraphSound mxr.graph (CandRep mxr.ctx mxr.L scalarView)
-/
#guard_msgs in
#compare_target t6.graphSound wrong

-- A target without a proof (step I21, R2): it has no frontier, and two empty ones would be equal.
/-- error: #compare_target: `Nat` has no proof, so there is nothing to compare -/
#guard_msgs in
#compare_target Nat Nat

/-! ## Names of the generated binders (Codex on PR 242)

Public binders named like the statements' own binders (`σ`, `v`, `h0`) get primed names in the user's
statements instead of being shadowed by the valuation, the result or a hypothesis. -/

set_option linter.unusedVariables false in
@[logic] def clash : N × N :=
  let σ : N := free; let v : N × N := free; let h0 : N := free; atom!(σ + h0 ≤ v.1) &> v

#guard_msgs (drop info) in
#logic_pair_source clash
#guard_msgs (drop info) in
#logic_graph clash public σ v h0
#guard_msgs (drop info) in
#logic_graph_sound clash
#guard_msgs (drop info) in
#logic_graph_covers clash

example : type_of% @clash.soundAt = ∀ (σ' v₁ v₂ h0' : Nat) (σ : Valuation) (v : Val (.pair .nat .nat)),
    numAt σ [0] = Val.ofNat σ' → pairAt σ [1] = .pair (Val.ofNat v₁) (Val.ofNat v₂) →
      numAt σ [2] = Val.ofNat h0' → CandRep clash.ctx clash.L scalarView σ v →
        selGraph clash.sel clash.body
          (Val.ofNat σ', .pair (Val.ofNat v₁) (Val.ofNat v₂), Val.ofNat h0', ()) v := rfl

end Cleap.Bridge.G7Tests
