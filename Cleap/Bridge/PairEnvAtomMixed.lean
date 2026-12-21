import Cleap.Bridge.PairEnvAtom
library_module bridge

/-!
# Cleap.Bridge.PairEnvAtomMixed: an atom on a projection and a scalar unknown (step G5.4)

doc/TASK-G5.md G5.4, B3; Fable's ruling on G5 (iii): the reader of `Cleap.Bridge.PairEnvAtom`
(step V14.2) reads atoms whose operands are projections of **one** pair variable. The query of
G5.4, `let p := free; let y := free; atom!(p.1 ≤ y) &> (y, y)`, has an operand that is a number
variable of the outer context, realised by a number hole on its own root. This module is the mixed
reader. Since step G8.2 (doc/TASK-G8.md C2) it is the **only** operand path: the emitter generates
`GSAm`/`GCAm` for every atom guard, and the pair-only readers `GSA`, `GCA`, `GSAs`, `GCAs` (names
of `Cleap.Bridge.PairEnvAtom`) are its corollaries with no outer variable, stated below.

* `postedTermsM q outer ks ops`: the posted terms of the source operands, a projection on the
  field ID of the pair root `q`, an outer variable on the ID `outer` gives it; `none` where an
  operand is neither. Whole: nothing merged or dropped (R3).
* `atom_readerM`: by induction on the projections and the operands, at one shared valuation, with
  the outer variables read through `outer` (`ho`).
* `scalar_read`: under an OK valuation, a number hole on a root of type `nat` reads, in the source,
  the number its ID decodes to (the owner's laws `gr_onto` and `AtomField.read_gr`).
* `GSAm`, `GCAm`: the reader pair (soundness, completeness keeping the valuation).
-/

namespace Cleap.Bridge.PairEnvAtomMixed

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var Rel linVal)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvKit
open Cleap.Bridge.PairEnvAtom

/-- **The key side, mixed**: a projection posts the field ID of the pair root `q`; an outer number
variable posts the ID `outer` assigns it; anything else has no posted term. -/
def postedTermsM {Γ : Ctx} (q : List Nat) (outer : Var Γ .nat → Option ID) (ks : List Proj) :
    List (Int × Var (extCtx Γ ks) .nat) → Option (List (ID × Int))
  | [] => some []
  | (c, v) :: ops => match fieldOf ks v, postedTermsM q outer ks ops with
    | .inl k, some ts => some ((.arg k.idx (.prog q), c) :: ts)
    | .inr u, some ts => (outer u).map fun i => (i, c) :: ts
    | _, none => none

/-- **Subsumption** (step G7, H3; Fable's ruling A): with no outer variable posting anything, the
mixed key side is the pair-only one of step V14. So the one operand representation (binder and path)
needs one key function; the two proof paths differ only in which reader closes the guard. -/
theorem postedTermsM_none {Γ : Ctx} (q : List Nat) (ks : List Proj) :
    ∀ ops : List (Int × Var (extCtx Γ ks) .nat),
      postedTermsM q (fun _ => none) ks ops = postedTerms q ks ops
  | [] => rfl
  | (c, v) :: ops => by
    simp only [postedTermsM, postedTerms, postedTermsM_none q ks ops]
    split <;> simp_all

/-- **The outer variables by position** (step G7, H3): the ID the variable at de Bruijn position
`i` posts is `l[i]`, `none` past the end. A library function, so a generated reader names a table,
not a pattern match of its own (Fable's ruling A; `checkNoOrphanMatcher`). -/
def outerL : {Γ : Ctx} → {a : Ty} → List (Option ID) → Var Γ a → Option ID
  | _, _, l, .here => l.headD none
  | _, _, l, .there v => outerL l.tail v

/-- **The operand list, mixed**: where each field reads as its ID decodes and each outer variable
as the ID `outer` gives it decodes, the source sum is the runtime sum of the posted terms. -/
theorem linVal_eq_sumReadM {σ : Valuation} {q : List Nat} {w₁ w₂ : Val .nat}
    (hk : ∀ k : Proj, (k.val w₁ w₂).num? = KicsLean.N.L.decode (σ (.arg k.idx (.prog q))))
    {Γ : Ctx} {outer : Var Γ .nat → Option ID} {ρ : Env Γ}
    (ho : ∀ u i, outer u = some i → (ρ.get u).num? = KicsLean.N.L.decode (σ i)) (ks : List Proj) :
    ∀ (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)},
      postedTermsM q outer ks ops = some ts →
        linVal (extEnv w₁ w₂ ks ρ) ops = LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts
  | [], ts, h => by cases h; rfl
  | (c, v) :: ops, ts, h => by
    simp only [postedTermsM] at h
    split at h
    · rename_i k ts' hf ht
      cases h
      simp only [linVal, LinAtom.sumRead, get_extEnv_field w₁ w₂ ks ρ hf, hk k,
        linVal_eq_sumReadM hk ho ks ops ht]
      rfl
    · rename_i u ts' hf ht
      cases hu : outer u with
      | none => rw [hu] at h; cases h
      | some i =>
        rw [hu] at h
        cases h
        have hg : (extEnv w₁ w₂ ks ρ).get v = ρ.get u := by rw [get_extEnv, hf]
        simp only [linVal, LinAtom.sumRead, hg, ho u i hu, linVal_eq_sumReadM hk ho ks ops ht]
        rfl
    · cases h

/-- **The mixed reader**: the source guard derives success exactly when the posted atom is true. -/
theorem atom_readerM {σ : Valuation} {q : List Nat} {w₁ w₂ : Val .nat}
    (hk : ∀ k : Proj, (k.val w₁ w₂).num? = KicsLean.N.L.decode (σ (.arg k.idx (.prog q))))
    {Γ : Ctx} {outer : Var Γ .nat → Option ID} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)}
    (hx : ρ.get x = .pair w₁ w₂)
    (ho : ∀ u i, outer u = some i → (ρ.get u).num? = KicsLean.N.L.decode (σ i))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTermsM q outer ks ops = some ts) (r : Rel) (d : Int) :
    Derives ρ (letProj ks x (.atom r ops d)) .one ↔ (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true := by
  rw [letProj_iff ks x ρ hx, Derives.atom_one_iff, linVal_eq_sumReadM hk ho ks ops hts]
  simp only [LinAtom.truth, LinAtom.truthR]
  cases LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts with
  | none => simp
  | some s => simp [relHolds_relOf]

section Owner

variable {S : TypingCtx}

/-- **A scalar hole reads its root** (owner's laws): under an OK valuation, the source value of a
number hole on a root of type `nat` reads as the number its ID decodes to. -/
theorem scalar_read {σ : Valuation} (hσ : OK S σ) {r : List Nat}
    (hr : S r = some (.data .nat)) :
    (valOf (a := .nat) σ (HoleScalar.hole (α := Cleap.Std.N.L) (.prog r))).num? =
      KicsLean.N.L.decode (σ (.prog r)) := by
  have ht : matchesTypeCode .nat (σ (.prog r)) = true :=
    hσ.2 (.prog r) _ (by simp only [typeCodeOf, hr])
  obtain ⟨u, hu⟩ := HoleScalar.gr_onto (α := Cleap.Std.N.L) _ ht
  rw [valOf_hole (α := Cleap.Std.N.L) hu, hu, AtomField.read_gr]

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]
  [Faithful β₁ .nat] [Faithful β₂ .nat] [HoleScalar α₁ β₁ .nat] [HoleScalar α₂ β₂ .nat]
  [AtomField α₁ β₁] [AtomField α₂ β₂]

variable {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ (.pair .nat .nat)} {q : List Nat}
  {outer : Var Γ .nat → Option ID}

/-- **Guard soundness, mixed** (`sG`). -/
theorem GSAm {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ho : ∀ u i, outer u = some i → ((E σ).get u).num? = KicsLean.N.L.decode (σ i))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTermsM q outer ks ops = some ts) (r : Rel) (d : Int)
    (ht : (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true) :
    Derives (E σ) (letProj ks x (.atom r ops d)) .one := by
  obtain ⟨u₁, u₂, e₀, e₁, hv⟩ := pair_rootF (α₁ := α₁) (α₂ := α₂) hσ hq
  rw [hv] at he
  exact (atom_readerM (fields_read (α₁ := α₁) (α₂ := α₂) e₀ e₁) he ho ks ops hts r d).mpr ht

/-- **Guard completeness, mixed, keeping the valuation**. -/
theorem GCAm {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ho : ∀ u i, outer u = some i → ((E σ).get u).num? = KicsLean.N.L.decode (σ i))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTermsM q outer ks ops = some ts) (r : Rel) (d : Int)
    (hd : Derives (E σ) (letProj ks x (.atom r ops d)) .one) :
    (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true := by
  obtain ⟨u₁, u₂, e₀, e₁, hv⟩ := pair_rootF (α₁ := α₁) (α₂ := α₂) hσ hq
  rw [hv] at he
  exact (atom_readerM (fields_read (α₁ := α₁) (α₂ := α₂) e₀ e₁) he ho ks ops hts r d).mp hd

/-! ### The pair-only readers as corollaries (step G8.2, doc/TASK-G8.md C2)

The readers of steps V11 (`GSA`, `GCA`, one term) and V14 (`GSAs`, `GCAs`, several terms) are the
mixed pair with no outer variable: `outer := fun _ => none`, so `ho` holds vacuously and the key
side is `postedTerms` (`postedTermsM_none`). Their names and statements are kept, in the namespace
they were introduced in; their inductive proofs are gone (one operand path). -/

/-- **Guard soundness, several terms** (`sG` of `env_core`): the case of `GSAm` with no outer
variable. -/
theorem _root_.Cleap.Bridge.PairEnvAtom.GSAs {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTerms q ks ops = some ts) (r : Rel) (d : Int)
    (ht : (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true) :
    Derives (E σ) (letProj ks x (.atom r ops d)) .one :=
  GSAm (outer := fun _ => none) hσ hq he (fun _ _ h => nomatch h) ks ops
    (by rw [postedTermsM_none]; exact hts) r d ht

/-- **Guard completeness, several terms, keeping the valuation** (`Completes.of_keep`): the case
of `GCAm` with no outer variable. -/
theorem _root_.Cleap.Bridge.PairEnvAtom.GCAs {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTerms q ks ops = some ts) (r : Rel) (d : Int)
    (hd : Derives (E σ) (letProj ks x (.atom r ops d)) .one) :
    (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true :=
  GCAm (outer := fun _ => none) hσ hq he (fun _ _ h => nomatch h) ks ops
    (by rw [postedTermsM_none]; exact hts) r d hd

end Owner

section Single

variable {S : TypingCtx} {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ (.pair .nat .nat)}
  {q : List Nat}

/-- **Guard soundness** (`sG` of `env_core`): where the posted atom is true, the source guard
derives success in the realisation. The single-term case of `GSAs`. -/
theorem _root_.Cleap.Bridge.PairEnvAtom.GSA {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (k : Proj) (c d : Int) (r : Rel) (ht : (postedAtom q k c d r).truth σ = true) :
    Derives (E σ) (srcGuard x k c d r) .one :=
  PairEnvAtom.GSAs (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) hσ hq he [k] [(c, .here)] rfl r d ht

/-- **Guard completeness, keeping the valuation** (`Completes.of_keep`): where the source guard
derives success in the realisation, the posted atom is true at the same valuation. The single-term
case of `GCAs`. -/
theorem _root_.Cleap.Bridge.PairEnvAtom.GCA {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (k : Proj) (c d : Int) (r : Rel) (hd : Derives (E σ) (srcGuard x k c d r) .one) :
    (postedAtom q k c d r).truth σ = true :=
  PairEnvAtom.GCAs (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) hσ hq he [k] [(c, .here)] rfl r d hd

end Single

/-! ## A number result (step G7, H1: a pair input with a number result)

The joint meaning of a number guard of an atom: the body's, where the atom is true (the number
language's counterpart of `PairEnvAtom.guard_atom_value`). Lets `#logic_pair_source` read a query
whose program at the root is `N.L.guard g (.atom a) t` (Fable's ruling B on G7). -/

theorem guard_atom_value_n (σ : Valuation) (g : ID) (a : LinAtom) {t : Cleap.Std.N.L}
    (ht : BranchTerm.NoAtom t) (w : Cleap.Std.N) :
    JointSem.semA σ (Cleap.Std.N.L.guard g (.atom a) t) = .value w ↔
      a.truth σ = true ∧ Instance σ t w := by
  show BranchTerm.semA σ (NonDet.guard g (.atom a) t) = _ ↔ _
  rw [BranchTerm.semA_guard, BranchTerm.noAtom_semA σ ht]
  unfold Instance
  split <;> simp_all

end Cleap.Bridge.PairEnvAtomMixed

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.PairEnvAtomMixed.atom_readerM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtomMixed.atom_readerM
/--
info: 'Cleap.Bridge.PairEnvAtomMixed.GSAm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtomMixed.GSAm
/--
info: 'Cleap.Bridge.PairEnvAtomMixed.GCAm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtomMixed.GCAm
/--
info: 'Cleap.Bridge.PairEnvAtomMixed.postedTermsM_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtomMixed.postedTermsM_none
/--
info: 'Cleap.Bridge.PairEnvAtomMixed.guard_atom_value_n' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtomMixed.guard_atom_value_n
/--
info: 'Cleap.Bridge.PairEnvAtom.GSA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtom.GSA
/--
info: 'Cleap.Bridge.PairEnvAtom.GCA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairEnvAtom.GCA
