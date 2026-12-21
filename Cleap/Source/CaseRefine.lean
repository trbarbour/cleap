import Cleap.Source.Renaming
theorem CleapLibraryModule.Cleap.Source.CaseRefine.source : True := trivial

/-!
# Cleap.Source.CaseRefine: a case on a variable, refined in its branches (step A5, Z5, H2)

doc/TASK-A5.md A5.4. A case `caseNat (var x) z f` decides the value of `x`: in `z` it is zero, in
`f` the successor of the bound predecessor. **Refining** the case binds that value again inside each
branch and reads `x` through the new binder (`refineCase`): the zero branch becomes
`let y := 0; z[x ↦ y]` and the successor branch `let y := succ #0; f[x ↦ y]`. A renaming, not a
substitution, so atoms (whose operands are variables) are covered. `refineCase_iff` (H2, part 2):
refining preserves `Derives` at every environment.

This is what the lifter does to a `match` on a local (its case-tree recovery reads the scrutinee
as the constructor inside the branch), while `source%` keeps the variable; so a program whose branch
reads its scrutinee has no generated pairing (`findLimit`, the typed reason `PairingLimit`, refused
before prediction by `#logic_pairing`). Both readings have one graph, by this theorem.

* `Var.idx`, `Tm.readsIdx`: whether a term reads the variable of a given de Bruijn index.
* `findLimit`: the first case on a variable whose branch reads it, with the case's path (child
  numbers innermost first, as `#logic_pairing` prints paths) and the branch.
* `Var.point`, `point_agree`: the renaming that reads `x` through a new innermost binder.
-/

namespace Cleap.Source

/-! ## Reading a variable -/

/-- The de Bruijn index of a variable. -/
def Var.idx : {Γ : Ctx} → {a : Ty} → Var Γ a → Nat
  | _, _, .here => 0
  | _, _, .there x => x.idx + 1

/-- Whether a term reads the variable of index `i` (under binders, the index shifts). -/
def Tm.readsIdx : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat → Bool
  | _, _, .var x, i => x.idx == i
  | _, _, .let_ e b, i => e.readsIdx i || b.readsIdx (i + 1)
  | _, _, .choice a b, i => a.readsIdx i || b.readsIdx i
  | _, _, .failed, _ => false
  | _, _, .zero, _ => false
  | _, _, .one, _ => false
  | _, _, .pair a b, i => a.readsIdx i || b.readsIdx i
  | _, _, .fst e, i => e.readsIdx i
  | _, _, .snd e, i => e.readsIdx i
  | _, _, .caseBit s t f, i => s.readsIdx i || t.readsIdx i || f.readsIdx i
  | _, _, .nzero, _ => false
  | _, _, .succ e, i => e.readsIdx i
  | _, _, .caseNat s z f, i => s.readsIdx i || z.readsIdx i || f.readsIdx (i + 1)
  | _, _, .free, _ => false
  | _, _, .eq a b, i => a.readsIdx i || b.readsIdx i
  | _, _, .guard c e, i => c.readsIdx i || e.readsIdx i
  | _, _, .atom _ ts _, i => ts.any (·.2.idx == i)
  | _, _, .recNat s z f, i => s.readsIdx i || z.readsIdx i || f.readsIdx (i + 2)
  | _, _, .checked _ x y, i => x.idx == i || y.idx == i

/-! ## The typed reason -/

/-- A branch of a case on a number. -/
inductive CaseBranch where
  | zero
  | succ
  deriving DecidableEq, Repr

/-- **Why a program has no generated pairing** (Z5, typed). `scrutineeInBranch path b`: the case at
`path` inspects a variable that its branch `b` reads; the lifter reads the scrutinee there as the
constructor, the source term as the variable (`refineCase_iff`: one graph). -/
inductive PairingLimit where
  | scrutineeInBranch (path : List Nat) (branch : CaseBranch)
  deriving DecidableEq, Repr

/-- **The first case on a variable whose branch reads it**, depth first, the zero branch before the
successor branch; `path` is the position of the term (child numbers, innermost first). -/
def findLimit : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat → Option PairingLimit
  | _, _, .var _, _ => none
  | _, _, .let_ e b, p => (findLimit e (0 :: p)).orElse fun _ => findLimit b (1 :: p)
  | _, _, .choice a b, p => (findLimit a (0 :: p)).orElse fun _ => findLimit b (1 :: p)
  | _, _, .failed, _ => none
  | _, _, .zero, _ => none
  | _, _, .one, _ => none
  | _, _, .pair a b, p => (findLimit a (0 :: p)).orElse fun _ => findLimit b (1 :: p)
  | _, _, .fst e, p => findLimit e (0 :: p)
  | _, _, .snd e, p => findLimit e (0 :: p)
  | _, _, .caseBit s t f, p =>
    ((findLimit s (0 :: p)).orElse fun _ => findLimit t (1 :: p)).orElse fun _ => findLimit f (2 :: p)
  | _, _, .nzero, _ => none
  | _, _, .succ e, p => findLimit e (0 :: p)
  | _, _, .caseNat s z f, p =>
    let here : Option PairingLimit := match s with
      | .var x =>
        if z.readsIdx x.idx then some (.scrutineeInBranch p .zero)
        else if f.readsIdx (x.idx + 1) then some (.scrutineeInBranch p .succ)
        else none
      | _ => none
    ((here.orElse fun _ => findLimit s (0 :: p)).orElse fun _ => findLimit z (1 :: p)).orElse
      fun _ => findLimit f (2 :: p)
  | _, _, .free, _ => none
  | _, _, .eq a b, p => (findLimit a (0 :: p)).orElse fun _ => findLimit b (1 :: p)
  | _, _, .guard c e, p => (findLimit c (0 :: p)).orElse fun _ => findLimit e (1 :: p)
  | _, _, .atom _ _ _, _ => none
  | _, _, .recNat s z f, p =>
    ((findLimit s (0 :: p)).orElse fun _ => findLimit z (1 :: p)).orElse fun _ => findLimit f (2 :: p)
  | _, _, .checked _ _ _, _ => none

/-! ## The refinement and its law (H2, part 2) -/

/-- Under one more outer binder: the new innermost binder stays innermost. -/
def Var.under {Γ : Ctx} {b : Ty} : {a : Ty} → Var (.nat :: Γ) a → Var (.nat :: b :: Γ) a
  | _, .here => .here
  | _, .there z => .there (.there z)

theorem Var.under_get {Γ : Ctx} {b : Ty} {u : Val b} {w : Val .nat} {ρ : Env Γ} :
    {a : Ty} → (y : Var (.nat :: Γ) a) → (Env.cons w (.cons u ρ)).get y.under = (Env.cons w ρ).get y
  | _, .here => rfl
  | _, .there _ => rfl

/-- **The renaming that reads `x` through a new innermost binder**: `x` goes to the new binder, every
other variable keeps its place. -/
def Var.point : {Γ : Ctx} → Var Γ .nat → Ren Γ (.nat :: Γ)
  | _, .here => fun _ y => match y with
    | .here => .here
    | .there y => .there (.there y)
  | _, .there x => fun _ y => match y with
    | .here => .there .here
    | .there y => (Var.point x _ y).under

/-- Read against an environment that binds `x`'s value again, the renaming keeps every value. -/
theorem point_agree : {Γ : Ctx} → (x : Var Γ .nat) → (ρ : Env Γ) →
    Env.Agree x.point ρ (.cons (ρ.get x) ρ)
  | _, .here, .cons _ _, _, .here => rfl
  | _, .here, .cons _ _, _, .there _ => rfl
  | _, .there _, .cons _ _, _, .here => rfl
  | _, .there x, .cons _ ρ, a, .there y =>
    (Var.under_get (Var.point x a y)).trans (point_agree x ρ a y)

/-- **The case refined in its branches**: the zero branch reads `x` as a binder of `0`, the successor
branch as a binder of the successor of the predecessor. -/
def refineCase {Γ : Ctx} {c : Ty} (x : Var Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : Tm Γ c :=
  .caseNat (.var x) (.let_ .nzero (z.rename x.point))
    (.let_ (.succ (.var .here)) (f.rename (Var.there x).point))

/-- The value of a variable above a successor is a successor above it. -/
theorem le_succ_get {u w : Val .nat} (h : Val.succ u ⊑ w) : ∃ u', w = .succ u' ∧ u ⊑ u' := by
  cases h with
  | succ h => exact ⟨_, rfl, h⟩

/-- **H2, part 2: refining a case on a variable preserves its meaning**, at every environment and
value. -/
theorem refineCase_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} (x : Var Γ .nat) (z : Tm Γ c)
    (f : Tm (.nat :: Γ) c) {v : Val c} :
    Derives ρ (.caseNat (.var x) z f) v ↔ Derives ρ (refineCase x z f) v := by
  unfold refineCase
  rw [Derives.caseNat_iff, Derives.caseNat_iff]
  constructor
  · rintro (h | ⟨hs, hz⟩ | ⟨u, hs, hf⟩)
    · exact .inl h
    · refine .inr (.inl ⟨hs, ?_⟩)
      have hx : ρ.get x = .nzero := (Total.le_eq .nzero (Derives.var_iff.mp hs)).symm
      refine Derives.let_iff.mpr ⟨.nzero, Derives.nzero_iff.mpr (Le.refl _), ?_⟩
      have := (Derives.rename_iff z (point_agree x ρ)).mpr hz
      rw [hx] at this; exact this
    · obtain ⟨u', hx, hu⟩ := le_succ_get (Derives.var_iff.mp hs)
      refine .inr (.inr ⟨u', Derives.var_iff.mpr (hx ▸ Le.refl _), ?_⟩)
      have hf' : Derives (.cons u' ρ) f v := hf.env_mono (Env.Le.cons hu (fun _ _ => Le.refl _))
      refine Derives.let_iff.mpr ⟨.succ u', Derives.succ_succ_iff.mpr (Derives.var_iff.mpr (Le.refl _)), ?_⟩
      have := (Derives.rename_iff f (point_agree (Var.there x) (.cons u' ρ))).mpr hf'
      have hg : (Env.cons u' ρ).get (Var.there x) = .succ u' := hx
      rw [hg] at this; exact this
  · rintro (h | ⟨hs, hz⟩ | ⟨u, hs, hf⟩)
    · exact .inl h
    · refine .inr (.inl ⟨hs, ?_⟩)
      have hx : ρ.get x = .nzero := (Total.le_eq .nzero (Derives.var_iff.mp hs)).symm
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hz
      have hb' : Derives (.cons (ρ.get x) ρ) (z.rename x.point) v :=
        hb.env_mono (Env.Le.cons (hx ▸ Derives.nzero_iff.mp hw) (fun _ _ => Le.refl _))
      exact (Derives.rename_iff z (point_agree x ρ)).mp hb'
    · obtain ⟨u', hx, hu⟩ := le_succ_get (Derives.var_iff.mp hs)
      refine .inr (.inr ⟨u', Derives.var_iff.mpr (hx ▸ Le.refl _), ?_⟩)
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hf
      have hwle : w ⊑ .succ u' := by
        rcases Derives.succ_iff.mp hw with rfl | ⟨w', rfl, hw'⟩
        · exact .bot
        · exact .succ ((Derives.var_iff.mp hw').trans hu)
      have hg : (Env.cons u' ρ).get (Var.there x) = .succ u' := hx
      have hb' : Derives (.cons ((Env.cons u' ρ).get (Var.there x)) (.cons u' ρ))
          (f.rename (Var.there x).point) v := by
        rw [hg]
        exact hb.env_mono (Env.Le.cons hwle (Env.Le.cons hu (fun _ _ => Le.refl _)))
      exact (Derives.rename_iff f (point_agree (Var.there x) (.cons u' ρ))).mp hb'

end Cleap.Source
