import Cleap.Std.ProdProjSem
import Cleap.Std.ProdBranch
import Cleap.Bridge.PairEnvKit
import Cleap.Bridge.PairEnvJoint
import Cleap.Bridge.PairRoute

/-!
# Cleap.Bridge.PairEnvAtom: an atom guard on a projection of a free pair, as a reader (step V11.2)

doc/TASK-V11.md J2, J3, K2; Fable's ruling 1 on V11 (items 3, 4). The guard of the milestone
query, `atom!(1 ≤ p.1) &> …`, is read as `let x := p.1; atom le [(-1, x)] 1` (P11's ruling 2b),
and posted by the lift as the atom `⟨[(.arg 0 (.prog q), -1)], 1, .le⟩` on the first field's ID of
the pair hole on the root `q`. Its truth is the atom's truth at the valuation (the joint meaning).

**J3: key and truth apart.** Which ID the lift allocated for the guard (`.prog k` in
`guard (.prog k) (.atom a) T`) is a proved equation about the lifted program, emitted per query
(`q.guard_shape`, by `cases n <;> rfl`). Which locations decide the truth is `truth_congr`: the
atom's truth depends only on the IDs of its terms. Neither is derived from the other.

**The reader pair** (`GSA`, `GCA` below): where `x` is realised by the pair hole on `q`, and `q` is a
root of type `nat × nat`, the source guard derives success in the realisation **exactly** when the
atom is true at the valuation. Stated for one term with any coefficient, constant and relation, on
either field (`Proj.fst`, `Proj.snd`).

**Several terms** (step V14.2, doc/TASK-V14.md R2–R4): the reader's term binds each projection the
atom reads once, in order (`letProj`), and the operands name them. `atom_reader` goes by induction:
on the projections (`letProj_iff`, monotonicity in the environment) and on the operand list
(`linVal_eq_sumRead`), at one shared valuation. The key side is a computed correspondence,
`postedTerms`, the posted terms of the source operands, none merged or dropped (R3), checked by the
emitter and used by the proof by `rfl`. The fields are decoded through the owner's laws: `gr_onto`
(`pair_rootF`) and `AtomField.read_gr`, the law that the runtime's reading of a value's ground term
is the source numeral of its encoding (R4). `GSAs`/`GCAs` are the reader pair; V11's `GSA`/`GCA`
are their single-term case. No lemma per number of terms.

**Projections in the result** (T3): `FS.proj` / `FC.proj`, a projection of the pair variable
against the field hole `.arg k (.prog q)`.
-/

namespace Cleap.Bridge.PairEnvAtom

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var Rel linVal)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvKit
open Cleap.Tests (N)

/-! ## The truth of an atom depends only on its terms' IDs (J3, the second lemma) -/

theorem sumRead_congr {r₁ r₂ : ID → Option Nat} :
    ∀ (ts : List (ID × Int)), (∀ i ∈ ts.map Prod.fst, r₁ i = r₂ i) →
      LinAtom.sumRead r₁ ts = LinAtom.sumRead r₂ ts
  | [], _ => rfl
  | (x, c) :: ts, h => by
    have hx : r₁ x = r₂ x := h x (List.mem_cons_self ..)
    have ht := sumRead_congr ts (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [LinAtom.sumRead, hx, ht]

/-- **`truth_congr`**: two valuations that agree on an atom's IDs give it the same truth. -/
theorem truth_congr (a : LinAtom) {σ₁ σ₂ : Valuation}
    (h : ∀ i ∈ a.terms.map Prod.fst, σ₁ i = σ₂ i) : a.truth σ₁ = a.truth σ₂ := by
  unfold LinAtom.truth LinAtom.truthR
  rw [sumRead_congr a.terms (fun i hi => by rw [h i hi])]

/-! ## The source atom and the posted atom -/

/-- The posted relation of a source relation. -/
def relOf : Rel → LinRel
  | .le => .le
  | .eq => .eq

theorem relHolds_relOf (r : Rel) (s : Int) : LinAtom.relHolds (relOf r) s = r.test s := by
  cases r <;> rfl

/-- Which field of a pair. -/
inductive Proj where
  | fst
  | snd
  deriving DecidableEq, Repr

/-- The field index (`.arg k`) of a projection. -/
def Proj.idx : Proj → Nat
  | .fst => 0
  | .snd => 1

/-- The source projection. -/
def Proj.tm {Γ : Ctx} {a : Ty} : Proj → Tm Γ (.pair a a) → Tm Γ a
  | .fst, e => .fst e
  | .snd, e => .snd e

/-- The single-term atom on field `k` of the pair on root `q`, as the lift posts it. -/
def postedAtom (q : List Nat) (k : Proj) (c d : Int) (r : Rel) : LinAtom :=
  ⟨[(.arg k.idx (.prog q), c)], d, relOf r⟩

/-- The source guard: `let x := p.k; atom r [(c, x)] d`. -/
def srcGuard {Γ : Ctx} (x : Var Γ (.pair .nat .nat)) (k : Proj) (c d : Int) (r : Rel) :
    Tm Γ .bit :=
  .let_ (k.tm (.var x)) (.atom r [(c, .here)] d)

theorem posted_truth (σ : Valuation) (q : List Nat) (k : Proj) (c d : Int) (r : Rel) :
    (postedAtom q k c d r).truth σ = true ↔
      ∃ m, KicsLean.N.L.decode (σ (.arg k.idx (.prog q))) = some m ∧ r.test (c * m + d) = true := by
  simp only [LinAtom.truth, LinAtom.truthR, postedAtom, LinAtom.sumRead]
  cases hd : KicsLean.N.L.decode (σ (.arg k.idx (.prog q))) with
  | none => simp
  | some m => simp [relHolds_relOf]

/-! ## Atoms of several terms (step V14.2) -/

/-- The context after binding one number per projection of `ks`, innermost last. -/
def extCtx : Ctx → List Proj → Ctx
  | Γ, [] => Γ
  | Γ, _ :: ks => extCtx (.nat :: Γ) ks

/-- `let y₁ := x.k₁; …; let yₙ := x.kₙ; b`: the projections an atom reads, bound in order. -/
def letProj : {Γ : Ctx} → (ks : List Proj) → Var Γ (.pair .nat .nat) → Tm (extCtx Γ ks) .bit →
    Tm Γ .bit
  | _, [], _, b => b
  | _, k :: ks, x, b => .let_ (k.tm (.var x)) (letProj ks x.there b)

/-- The field of a pair value. -/
def Proj.val (k : Proj) (w₁ w₂ : Val .nat) : Val .nat := match k with | .fst => w₁ | .snd => w₂

/-- The environment after the projections, the pair's fields being `w₁`, `w₂`. -/
def extEnv (w₁ w₂ : Val .nat) : {Γ : Ctx} → (ks : List Proj) → Env Γ → Env (extCtx Γ ks)
  | _, [], ρ => ρ
  | _, k :: ks, ρ => extEnv w₁ w₂ ks (.cons (k.val w₁ w₂) ρ)

/-- Which projection a variable of the extended context names, or the variable of the outer
context. -/
def fieldOf : {Γ : Ctx} → (ks : List Proj) → Var (extCtx Γ ks) .nat → Proj ⊕ Var Γ .nat
  | _, [], v => .inr v
  | _, k :: ks, v => match fieldOf ks v with
    | .inl k' => .inl k'
    | .inr .here => .inl k
    | .inr (.there w) => .inr w

/-- The value of a variable after the projections: its projection's field, or its outer value. -/
theorem get_extEnv (w₁ w₂ : Val .nat) : ∀ {Γ : Ctx} (ks : List Proj) (ρ : Env Γ)
    (v : Var (extCtx Γ ks) .nat), (extEnv w₁ w₂ ks ρ).get v =
      match fieldOf ks v with
      | .inl k => k.val w₁ w₂
      | .inr u => ρ.get u
  | _, [], _, _ => rfl
  | _, k₀ :: ks, ρ, v => by
    show (extEnv w₁ w₂ ks (.cons (k₀.val w₁ w₂) ρ)).get v = _
    rw [get_extEnv w₁ w₂ ks _ v]
    simp only [fieldOf]
    rcases fieldOf ks v with k' | u
    · rfl
    · cases u <;> rfl

theorem get_extEnv_field (w₁ w₂ : Val .nat) {Γ : Ctx} (ks : List Proj) (ρ : Env Γ)
    {v : Var (extCtx Γ ks) .nat} {k : Proj} (h : fieldOf ks v = .inl k) :
    (extEnv w₁ w₂ ks ρ).get v = k.val w₁ w₂ := by
  rw [get_extEnv, h]

/-- **The key side (J3)**: the terms the lift posts for the source operands `ops`, each operand a
projection of the pair on root `q` with its coefficient, in order; `none` where an operand is not
a projection. Kept whole: no operand is merged or dropped, also where coefficients cancel or are
zero (R3). -/
def postedTerms {Γ : Ctx} (q : List Nat) (ks : List Proj) :
    List (Int × Var (extCtx Γ ks) .nat) → Option (List (ID × Int))
  | [] => some []
  | (c, v) :: ops => match fieldOf ks v, postedTerms q ks ops with
    | .inl k, some ts => some ((.arg k.idx (.prog q), c) :: ts)
    | _, _ => none

/-- **The operand list, by induction** (R2): at one valuation, where each field's source value
reads as the number its ID decodes to, the source sum of the operands is the runtime sum of the
posted terms. -/
theorem linVal_eq_sumRead {σ : Valuation} {q : List Nat} {w₁ w₂ : Val .nat}
    (hk : ∀ k : Proj, (k.val w₁ w₂).num? = KicsLean.N.L.decode (σ (.arg k.idx (.prog q))))
    {Γ : Ctx} (ks : List Proj) (ρ : Env Γ) :
    ∀ (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)},
      postedTerms q ks ops = some ts →
        linVal (extEnv w₁ w₂ ks ρ) ops = LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts
  | [], ts, h => by cases h; rfl
  | (c, v) :: ops, ts, h => by
    simp only [postedTerms] at h
    split at h
    · rename_i k ts' hf ht
      cases h
      simp only [linVal, LinAtom.sumRead, get_extEnv_field w₁ w₂ ks ρ hf, hk k,
        linVal_eq_sumRead hk ks ρ ops ht]
      rfl
    · cases h

/-- **The projections, by induction**: under a pair `x` with fields `w₁`, `w₂`, the bound
projections derive a value exactly when the body derives it after binding the fields. -/
theorem letProj_iff {w₁ w₂ : Val .nat} : ∀ {Γ : Ctx} (ks : List Proj) (x : Var Γ (.pair .nat .nat))
    (ρ : Env Γ), ρ.get x = .pair w₁ w₂ → ∀ (b : Tm (extCtx Γ ks) .bit) (v : Val .bit),
      Derives ρ (letProj ks x b) v ↔ Derives (extEnv w₁ w₂ ks ρ) b v
  | _, [], _, _, _, _, _ => Iff.rfl
  | _, k :: ks, x, ρ, hx, b, v => by
    have hfield : ∀ u, Derives ρ (k.tm (.var x)) u ↔ u ⊑ k.val w₁ w₂ := by
      intro u
      cases k with
      | fst =>
        show Derives ρ (.fst (.var x)) u ↔ _
        rw [Derives.fst_iff, Derives.var_iff, hx]
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h with | pair h₁ _ => exact h₁
        · intro h; exact .inr (.pair h .bot)
      | snd =>
        show Derives ρ (.snd (.var x)) u ↔ _
        rw [Derives.snd_iff, Derives.var_iff, hx]
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h with | pair _ h₂ => exact h₂
        · intro h; exact .inr (.pair .bot h)
    have ih := letProj_iff (w₁ := w₁) (w₂ := w₂) ks x.there (.cons (k.val w₁ w₂) ρ) hx b v
    show Derives ρ (.let_ (k.tm (.var x)) (letProj ks x.there b)) v ↔ _
    rw [Derives.let_iff]
    constructor
    · rintro ⟨u, hu, hb⟩
      have hb' : Derives (.cons (k.val w₁ w₂) ρ) (letProj ks x.there b) v :=
        hb.env_mono (Cleap.Source.Env.Le.cons ((hfield u).mp hu) (fun _ _ => Cleap.Source.Le.refl _))
      exact ih.mp hb'
    · intro hb
      exact ⟨k.val w₁ w₂, (hfield _).mpr (Cleap.Source.Le.refl _), ih.mpr hb⟩

/-- **The reader for an operand list** (D2): under a pair `x` whose fields read as the numbers
the field IDs of root `q` decode to, the source guard of an atom of any number of terms derives
success exactly when the posted atom is true. One valuation; the key equation stays apart. -/
theorem atom_reader {σ : Valuation} {q : List Nat} {w₁ w₂ : Val .nat}
    (hk : ∀ k : Proj, (k.val w₁ w₂).num? = KicsLean.N.L.decode (σ (.arg k.idx (.prog q))))
    {Γ : Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} (hx : ρ.get x = .pair w₁ w₂)
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTerms q ks ops = some ts) (r : Rel) (d : Int) :
    Derives ρ (letProj ks x (.atom r ops d)) .one ↔ (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true := by
  rw [letProj_iff ks x ρ hx, Derives.atom_one_iff, linVal_eq_sumRead hk ks ρ ops hts]
  simp only [LinAtom.truth, LinAtom.truthR]
  cases LinAtom.sumRead (fun i => KicsLean.N.L.decode (σ i)) ts with
  | none => simp
  | some s => simp [relHolds_relOf]

/-! ## Field decoding through the owner's laws (step V14.3, R4) -/

/-- **A field the atom can read**: the runtime's reading of a value's ground term is the source
numeral of its encoding. A type whose holes realise every value (`HoleScalar`) is not assumed to
have this; an atom on a field whose type has no instance is refused by name. -/
class AtomField (α : Type) (β : outParam Type) [Semantics α β] [Faithful β .nat]
    [HoleScalar α β .nat] : Prop where
  read_gr : ∀ u : β, KicsLean.N.L.decode (HoleScalar.gr (α := α) u) = (Faithful.enc u).num?

instance : AtomField Cleap.Std.N.L N where
  read_gr u := by
    show KicsLean.N.L.decode (KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal u)) = _
    rw [KicsLean.N.L.decode_num]
    conv => rhs; rw [← Cleap.Std.N.L.ofVal_toVal u]
    rw [PairRoute.enc_ofVal, PairSound.num?_ofNat]

section Owner2

variable {S : TypingCtx} {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]
  [Faithful β₁ .nat] [Faithful β₂ .nat] [HoleScalar α₁ β₁ .nat] [HoleScalar α₂ β₂ .nat]

/-- Under an OK valuation, a pair root holds the ground terms of two values, the field IDs hold
them, and the realisation of the pair hole is the pair of their encodings (the owners' laws
`gr_onto`; no number-specific lemma). -/
theorem pair_rootF {σ : Valuation} (hσ : OK S σ) {q : List Nat}
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂)))) :
    ∃ (u₁ : β₁) (u₂ : β₂), σ (.arg 0 (.prog q)) = HoleScalar.gr (α := α₁) u₁ ∧
      σ (.arg 1 (.prog q)) = HoleScalar.gr (α := α₂) u₂ ∧
      valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂) =
        .pair (Faithful.enc u₁) (Faithful.enc u₂) := by
  have ht : matchesTypeCode (.prod (HoleScalar.code α₁) (HoleScalar.code α₂)) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, h₁, h₂⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  obtain ⟨e₀, e₁⟩ := Cleap.Std.ProdProjSem.children_eq hσ.1 hs
  obtain ⟨u₁, rfl⟩ := HoleScalar.gr_onto (α := α₁) g₁ h₁
  obtain ⟨u₂, rfl⟩ := HoleScalar.gr_onto (α := α₂) g₂ h₂
  refine ⟨u₁, u₂, e₀, e₁, ?_⟩
  have hv := valOf_hole (α := Prod.L α₁ α₂) (a := .pair .nat .nat) (u := (u₁, u₂)) hs
  exact hv.trans (enc_pair u₁ u₂)

variable [AtomField α₁ β₁] [AtomField α₂ β₂]

theorem fields_read {σ : Valuation} {q : List Nat} {u₁ : β₁} {u₂ : β₂}
    (e₀ : σ (.arg 0 (.prog q)) = HoleScalar.gr (α := α₁) u₁)
    (e₁ : σ (.arg 1 (.prog q)) = HoleScalar.gr (α := α₂) u₂) (k : Proj) :
    (k.val (Faithful.enc u₁) (Faithful.enc u₂)).num? = KicsLean.N.L.decode (σ (.arg k.idx (.prog q))) := by
  cases k
  · show _ = KicsLean.N.L.decode (σ (.arg 0 (.prog q)))
    rw [e₀, AtomField.read_gr]; rfl
  · show _ = KicsLean.N.L.decode (σ (.arg 1 (.prog q)))
    rw [e₁, AtomField.read_gr]; rfl

variable {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ (.pair .nat .nat)} {q : List Nat}

/-- **Guard soundness, several terms** (`sG` of `env_core`). -/
theorem GSAs {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTerms q ks ops = some ts) (r : Rel) (d : Int)
    (ht : (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true) :
    Derives (E σ) (letProj ks x (.atom r ops d)) .one := by
  obtain ⟨u₁, u₂, e₀, e₁, hv⟩ := pair_rootF (α₁ := α₁) (α₂ := α₂) hσ hq
  rw [hv] at he
  exact (atom_reader (fields_read (α₁ := α₁) (α₂ := α₂) e₀ e₁) he ks ops hts r d).mpr ht

/-- **Guard completeness, several terms, keeping the valuation** (`Completes.of_keep`). -/
theorem GCAs {σ : Valuation} (hσ : OK S σ)
    (hq : S q = some (.data (.prod (HoleScalar.code α₁) (HoleScalar.code α₂))))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L α₁ α₂))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTerms q ks ops = some ts) (r : Rel) (d : Int)
    (hd : Derives (E σ) (letProj ks x (.atom r ops d)) .one) :
    (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true := by
  obtain ⟨u₁, u₂, e₀, e₁, hv⟩ := pair_rootF (α₁ := α₁) (α₂ := α₂) hσ hq
  rw [hv] at he
  exact (atom_reader (fields_read (α₁ := α₁) (α₂ := α₂) e₀ e₁) he ks ops hts r d).mp hd

end Owner2

/-! ## A pair root of numbers under an OK valuation -/

variable {S : TypingCtx}

theorem decode_num' : ∀ m, KicsLean.N.L.decode (KicsLean.Tests.Milestone.num m) = some m :=
  KicsLean.N.L.decode_num

/-- Under an OK valuation, a root of type `nat × nat` holds two numerals, the fields' IDs hold them,
and the realisation of the pair hole is the pair of their numerals. -/
theorem pair_root {σ : Valuation} (hσ : OK S σ) {q : List Nat}
    (hq : S q = some (.data (.prod .nat .nat))) :
    ∃ m₁ m₂, σ (.arg 0 (.prog q)) = KicsLean.Tests.Milestone.num m₁ ∧
      σ (.arg 1 (.prog q)) = KicsLean.Tests.Milestone.num m₂ ∧
      valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L) =
        .pair (Val.ofNat m₁) (Val.ofNat m₂) := by
  have ht : matchesTypeCode (.prod .nat .nat) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, h₁, h₂⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  obtain ⟨e₀, e₁⟩ := Cleap.Std.ProdProjSem.children_eq hσ.1 hs
  obtain ⟨m₁, rfl⟩ := num_onto g₁ h₁
  obtain ⟨m₂, rfl⟩ := num_onto g₂ h₂
  refine ⟨m₁, m₂, e₀, e₁, ?_⟩
  have hg : σ (.prog q) = HoleScalar.gr (α := Prod.L Cleap.Std.N.L Cleap.Std.N.L)
      (Cleap.Std.N.L.ofVal m₁, Cleap.Std.N.L.ofVal m₂) := by
    rw [hs]
    show _ = GTerm.app 0 [KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal (Cleap.Std.N.L.ofVal m₁)),
      KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal (Cleap.Std.N.L.ofVal m₂))]
    rw [Cleap.Std.N.L.toVal_ofVal, Cleap.Std.N.L.toVal_ofVal]
  have hv := valOf_hole (α := Prod.L Cleap.Std.N.L Cleap.Std.N.L) (a := .pair .nat .nat) hg
  refine hv.trans ?_
  rw [enc_pair, PairRoute.enc_ofVal, PairRoute.enc_ofVal]

/-- The projected field of the realisation. -/
theorem proj_derives_iff {Γ : Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} {m₁ m₂ : Nat}
    (hx : ρ.get x = .pair (Val.ofNat m₁) (Val.ofNat m₂)) (k : Proj) (w : Val .nat) :
    Derives ρ (k.tm (.var x)) w ↔ w ⊑ (match k with | .fst => Val.ofNat m₁ | .snd => Val.ofNat m₂) := by
  cases k with
  | fst =>
    show Derives ρ (.fst (.var x)) w ↔ _
    rw [Derives.fst_iff, Derives.var_iff, hx]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · cases h with | pair h₁ _ => exact h₁
    · intro h; exact .inr (.pair h .bot)
  | snd =>
    show Derives ρ (.snd (.var x)) w ↔ _
    rw [Derives.snd_iff, Derives.var_iff, hx]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · cases h with | pair _ h₂ => exact h₂
    · intro h; exact .inr (.pair .bot h)

/-! ## The guard reader (K2) -/

section Reader

variable {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ (.pair .nat .nat)} {q : List Nat}

/-- The field's numeral, by projection. -/
def pick (k : Proj) (m₁ m₂ : Nat) : Nat := match k with | .fst => m₁ | .snd => m₂

theorem pick_val (k : Proj) (m₁ m₂ : Nat) :
    (match k with | .fst => Val.ofNat m₁ | .snd => Val.ofNat m₂) = Val.ofNat (pick k m₁ m₂) := by
  cases k <;> rfl

theorem pick_id (k : Proj) {σ : Valuation} {m₁ m₂ : Nat}
    (e₀ : σ (.arg 0 (.prog q)) = KicsLean.Tests.Milestone.num m₁)
    (e₁ : σ (.arg 1 (.prog q)) = KicsLean.Tests.Milestone.num m₂) :
    σ (.arg k.idx (.prog q)) = KicsLean.Tests.Milestone.num (pick k m₁ m₂) := by
  cases k
  · exact e₀
  · exact e₁

/-- **Guard soundness** (`sG` of `env_core`): where the posted atom is true, the source guard
derives success in the realisation. Since step V14 the single-term case of `GSAs`. -/
theorem GSA {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (k : Proj) (c d : Int) (r : Rel) (ht : (postedAtom q k c d r).truth σ = true) :
    Derives (E σ) (srcGuard x k c d r) .one :=
  GSAs (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) hσ hq he [k] [(c, .here)] rfl r d ht

/-- **Guard completeness, keeping the valuation** (`Completes.of_keep`): where the source guard
derives success in the realisation, the posted atom is true at the same valuation. Since step V14
the single-term case of `GCAs`. -/
theorem GCA {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (k : Proj) (c d : Int) (r : Rel) (hd : Derives (E σ) (srcGuard x k c d r) .one) :
    (postedAtom q k c d r).truth σ = true :=
  GCAs (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) hσ hq he [k] [(c, .here)] rfl r d hd

/-! ## A projection of the pair in the result (T3) -/

/-- **Rule `proj`**, soundness: `p.k` against the field hole `.arg k (.prog q)`. -/
theorem FS.proj (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) (k : Proj) :
    FS (β := N) S E (k.tm (.var x)) (Cleap.Std.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ u hσ i
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  have hx := he σ
  rw [hv] at hx
  have hu : u = Cleap.Std.N.L.ofVal (pick k m₁ m₂) := by
    have i' := HoleScalar.inst_hole (α := Cleap.Std.N.L) σ (.arg k.idx (.prog q))
      (Cleap.Std.N.L.ofVal (pick k m₁ m₂))
      (by rw [pick_id k e₀ e₁]; show _ = KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal _)
          rw [Cleap.Std.N.L.toVal_ofVal])
    unfold Instance at i i'
    have := i.symm.trans i'
    cases this; rfl
  subst hu
  rw [proj_derives_iff hx, pick_val, PairRoute.enc_ofVal]
  exact Cleap.Source.Le.refl _

/-- **Rule `proj`**, completeness, keeping the valuation. -/
theorem FC.proj (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) (k : Proj) :
    FC (β := N) S E (k.tm (.var x)) (Cleap.Std.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ u hσ d
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  have hx := he σ
  rw [hv] at hx
  rw [proj_derives_iff hx, pick_val] at d
  have hu : Faithful.enc u = Val.ofNat (pick k m₁ m₂) := (Faithful.total u).le_eq d
  have hu' : u = Cleap.Std.N.L.ofVal (pick k m₁ m₂) := by
    apply Faithful.injective
    rw [hu, PairRoute.enc_ofVal]
  subst hu'
  exact HoleScalar.inst_hole (α := Cleap.Std.N.L) σ _ _
    (by rw [pick_id k e₀ e₁]; show _ = KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal _)
        rw [Cleap.Std.N.L.toVal_ofVal])

/-! ### The open projection in the result (step G8.1)

`(p.1, y)` lifts the projection in the result to the owner's open projection `Prod.L.fstO`, which
narrows the pair's sole constructor at its root and returns the field hole under the decision: the
target `choice (.prog q) [2] (fun _ => hole (.arg k (.prog q)))`. Every well-typed valuation decides
the root as the pair constructor (`pair_root`), so the choice takes its one alternative and the rule
is `proj` behind one step (Fable's ruling on G8). -/

/-- A well-typed valuation takes the one alternative of the sole constructor's choice at a pair
root. -/
theorem sem_sole_choice {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (t : Cleap.Std.N.L) :
    Semantics.sem σ (Cleap.Std.N.L.choice (.prog q) [2] fun _ => t) = Semantics.sem σ t := by
  have ht : matchesTypeCode (.prod .nat .nat) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, -, -⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  have hch : choose σ (.prog q) [2] = some 0 := by unfold choose; rw [hs]; rfl
  show Sem.map _ (KicsLean.N.L.sem σ (Cleap.Std.N.L.toRef _)) =
    Sem.map _ (KicsLean.N.L.sem σ (Cleap.Std.N.L.toRef _))
  simp only [Cleap.Std.N.L.toRef]
  rw [KicsLean.N.L.sem.eq_3, hch]

/-- The sole constructor's choice of a field hole has no atom guard (the result reader's no-atom
part). -/
theorem noAtom_sole_choice (i j : ID) :
    BranchTerm.NoAtom (Cleap.Std.N.L.choice i [2] fun _ => Cleap.Std.N.L.hole j) := by
  show KicsLean.N.L.NoAtom (Cleap.Std.N.L.toRef _)
  simp only [Cleap.Std.N.L.toRef]
  exact .choice fun _ => .hole

/-- **Rule `projO`**, soundness: `p.k` against the open projection of the pair root. -/
theorem FS.projO (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) (k : Proj) :
    FS (β := N) S E (k.tm (.var x))
      (Cleap.Std.N.L.choice (.prog q) [2] fun _ => Cleap.Std.N.L.hole (.arg k.idx (.prog q))) :=
  fun σ u hσ i => FS.proj hq he k σ u hσ (by
    unfold Instance at i ⊢; rwa [sem_sole_choice hσ hq] at i)

/-- **Rule `projO`**, completeness, keeping the valuation. -/
theorem FC.projO (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) (k : Proj) :
    FC (β := N) S E (k.tm (.var x))
      (Cleap.Std.N.L.choice (.prog q) [2] fun _ => Cleap.Std.N.L.hole (.arg k.idx (.prog q))) :=
  fun σ u hσ d => by
    have i := FC.proj hq he k σ u hσ d
    unfold Instance at i ⊢; rwa [sem_sole_choice hσ hq]

end Reader

/-! ## The program side: a guard of an atom, per owner (J3, beside the key equation) -/

section Owner

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β] [Semantics β β']
  [Simulates β β'] [TermTyping β β'] [BranchTerm β β']

/-- The joint meaning of a guard of an atom on a pair: the body's, where the atom is true; failure
elsewhere. Any key `g`. -/
theorem guard_atom_semA (σ : Valuation) (g : ID) (a : LinAtom) (t : Prod.L α β) :
    JointSem.semA σ (Prod.L.guard g (.atom a) t) =
      if a.truth σ = true then JointSem.semA σ t else Sem.fail := rfl

/-- Where the atom is true and the body has no atom, the guard means `w` exactly when the body is
an instance of `w`. -/
theorem guard_atom_value (σ : Valuation) (g : ID) (a : LinAtom) {t : Prod.L α β}
    (ht : BranchTerm.NoAtom t) (w : α' × β') :
    JointSem.semA σ (Prod.L.guard g (.atom a) t) = .value w ↔
      a.truth σ = true ∧ Instance σ t w := by
  rw [guard_atom_semA]
  show (if a.truth σ = true then BranchTerm.semA σ t else Sem.fail) = _ ↔ _
  rw [BranchTerm.noAtom_semA σ ht]
  unfold Instance
  split <;> simp_all

end Owner

end Cleap.Bridge.PairEnvAtom

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.PairEnvAtom.GSA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GSA
/--
info: 'Cleap.Bridge.PairEnvAtom.GCA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GCA
