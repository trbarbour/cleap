import Cleap.Bridge.P11Mutants
import Cleap.Bridge.P11Alias
import Cleap.Meta.PairEnvEmit
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step V11 tests: the generated joint source theorem (doc/TASK-V11.md)

* **K1 nested**: the realisation law at a pair of a pair, by applying it twice (`hole_real_typed`
  types the inner root).
* **T1** (`i2`, the atom on the second field) and **T2** (`i3`, the atom on one free pair, the
  result another): the emitter generates each mutant's own joint source theorem; registered as the
  milestone query's `source`, each is refused, naming the parts that differ (for `i3` the context
  too: two roots).
* **T3** (`t3`, the root read twice): `let p := free; atom!(1 ≤ p.1) &> (p, p)`, the nearest form
  the surface accepts (a projection outside an atom is refused by the lifter). One root realises
  both occurrences: the generated theorem pairs the program with the source, and every represented
  value has its two pairs equal (`t3_diag`). The scratch run with two fresh holes in place of J1
  was not made (stop order; REPORT-V11).
* **K6**: P11's alias queries open the pair with `match`, a choice at the pair's root, which
  step G15.1 reads; each has a `=:=` behind its guard and is refused for that, pinned. P11's hand facts stay their reference.
* **T4** (J7): below.
* **T5**: V9's queries (`PairEnvGenTests`) keep their pins; V9's rule is now derived from the core.

The milestone query itself (K4, K5) is emitted in its fresh client, `Cleap.Bridge.B8Client`.
-/

namespace Cleap.Bridge.V11Tests

open KicsLean Cleap.Bridge
open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Std (val)
open KicsLean (num)

/-! ## K1 at a nested pair -/

theorem nested_real {σ : Valuation} (hc : Coherent σ) {i : ID}
    (ht : matchesTypeCode (.prod (.prod .nat .nat) .nat) (σ i) = true) (v : (Nat × Nat) × Nat) :
    BranchTerm.semA σ (NonDet.hole i : Prod.L (Prod.L KicsLean.N.L KicsLean.N.L) KicsLean.N.L) = .value v ↔
      (BranchTerm.semA σ (NonDet.hole (.arg 0 (.arg 0 i)) : KicsLean.N.L) = .value v.1.1 ∧
        BranchTerm.semA σ (NonDet.hole (.arg 1 (.arg 0 i)) : KicsLean.N.L) = .value v.1.2) ∧
      BranchTerm.semA σ (NonDet.hole (.arg 1 i) : KicsLean.N.L) = .value v.2 := by
  rw [Cleap.Std.ProdProjSem.hole_real hc ht,
    Cleap.Std.ProdProjSem.hole_real hc (Cleap.Std.ProdProjSem.hole_real_typed hc ht).1]

/-! ## T1, T2: the mutants -/

/--
info: Cleap.Bridge.P11Mutants.i2.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.P11Mutants.i2.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source Cleap.Bridge.P11Mutants.i2

/--
info: Cleap.Bridge.P11Mutants.i3.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.P11Mutants.i3.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the pair hole on [1]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source Cleap.Bridge.P11Mutants.i3

/--
error: logic: `Cleap.Bridge.P11Mutants.i2.sourceA` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA P11Query.qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc P11Query.qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the reading, the program
the reading, in the theorem's type:
  Source.Tm.free.let_
    (((Source.Tm.var Source.Var.here).snd.let_
          (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Source.Tm.var Source.Var.here))
and rebuilt here:
  Source.Tm.free.let_
    (((Source.Tm.var Source.Var.here).fst.let_
          (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Source.Tm.var Source.Var.here))
the program, in the theorem's type:
  P11Mutants.i2.L
and rebuilt here:
  P11Query.qa.L
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.P11Query.qa source] Cleap.Bridge.P11Mutants.i2.sourceA

/--
error: logic: `Cleap.Bridge.P11Mutants.i3.sourceA` does not state the capability `source` of `Cleap.Bridge.P11Query.qa`: the statement is fixed, with the context `Cleap.Bridge.P11Query.qa.ctx`, the term `source% Cleap.Bridge.P11Query.qa` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA P11Query.qa.ctx
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
    Faithful.enc P11Query.qa.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.P11Query.qa` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the context, the reading, the program
the context, in the theorem's type:
  P11Mutants.i3.ctx
and rebuilt here:
  P11Query.qa.ctx
the reading, in the theorem's type:
  Source.Tm.free.let_
    (Source.Tm.free.let_
      (((Source.Tm.var Source.Var.here.there).fst.let_
            (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        (Source.Tm.var Source.Var.here)))
and rebuilt here:
  Source.Tm.free.let_
    (((Source.Tm.var Source.Var.here).fst.let_
          (Source.Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      (Source.Tm.var Source.Var.here))
the program, in the theorem's type:
  P11Mutants.i3.L
and rebuilt here:
  P11Query.qa.L
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.P11Query.qa source] Cleap.Bridge.P11Mutants.i3.sourceA

@[logic] def t3 : (N × N) × (N × N) :=
  let p : N × N := free
  atom!(1 ≤ p.1) &> (p, p)

/--
info: Cleap.Bridge.V11Tests.t3.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V11Tests.t3.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source t3

/-- **T3, the root read twice**: every represented value of `t3` has its two pairs equal (one root
realises both occurrences of `p`, J1). -/
theorem t3_diag (w : (N × N) × (N × N)) (h : answersA t3.ctx t3.L w) : w.1 = w.2 := by
  obtain ⟨n, σ, -, -, hv⟩ := h
  rw [t3.guard_shape n] at hv
  obtain ⟨-, hi⟩ := (Cleap.Bridge.PairEnvAtom.guard_atom_value σ _ _
    (Cleap.Std.ProdBranch.NoAtom.mk (BranchTerm.noAtom_hole _) (BranchTerm.noAtom_hole _)) w).mp hv
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨h₁, h₂⟩ := (Cleap.Std.ProdJoint.joint_instance σ _ _ w₁ w₂).1 hi
  unfold Instance at h₁ h₂
  rw [h₁] at h₂
  cases h₂; rfl

/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source Cleap.Bridge.P11Alias.m6
/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source Cleap.Bridge.P11Alias.m7
/--
error: #logic_pair_source: a `=:=` behind a guard, the guard on [2]: the joint route reads atoms there, and a `=:=` gives an unknown a value instead of posting one (step G16)
-/
#guard_msgs in #logic_pair_source Cleap.Bridge.P11Alias.m8

/-! ## T4 (J7): simplifying an atom keeps the last demand on a scrutinee

The pair is opened by `match`, and the only field the guard reads is `a`, with coefficient `0`.
The reader accepts the `match` only if the body demands a field first (`headDemands`); the atom
`0 * a ≤ 1` is that demand. Were the zero term simplified away, `headDemands` would see no demand
and the reader would refuse; the pinned term keeps `(0, x)`. -/

@[logic] def j7 : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => atom!(0 * a ≤ 1) &> (b, b)

/--
info: Source.Tm.free.let_
  ((Source.Tm.var Source.Var.here).let_
    (((Source.Tm.var Source.Var.here).fst.let_
          (Source.Tm.atom Source.Rel.le [(Int.ofNat 0, Source.Var.here)] (Int.negSucc 0))).guard
      ((Source.Tm.var Source.Var.here).snd.pair (Source.Tm.var Source.Var.here).snd)))
-/
#guard_msgs in #reduce source% j7

end Cleap.Bridge.V11Tests
