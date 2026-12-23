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
as the constructor inside the branch), while `source%` keeps the variable. Both readings have one
graph, by this theorem, so `#logic_pairing` predicts such a program (found by `findLimit`) from the
term with every such case refined (`refineAll`, step A6) and carries each claim back.

* `Var.idx`, `Tm.readsIdx`: whether a term reads the variable of a given de Bruijn index.
* `findLimit`: the first case on a variable whose branch reads it, with the case's path (child
  numbers innermost first, as `#logic_pairing` prints paths) and the branch.
* `Var.point`, `point_agree`: the renaming that reads `x` through a new innermost binder.
* `refineAll`, `refineAll_iff`, `refineAll_eq_self`: a whole term refined (step A6, H1).
* `originOf`, `originOf_head`: a position of the refined term, as a position of the original.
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

/-- **What a prediction from the plain source term cannot serve** (Z5 of step A5, typed).
`scrutineeInBranch path b`: the case at `path` inspects a variable that its branch `b` reads; the
lifter reads the scrutinee there as the constructor, the source term as the variable
(`refineCase_iff`: one graph). Since step A6 it is the reason a prediction is made from the
refined term, not a refusal. -/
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

/-! ## A6.1: the refinement of a whole term (step A6, H1)

doc/TASK-A6.md Z3, Z4, Z6. `refineAll` refines a case on a variable that one of its branches reads
(`refineCase`), and leaves every other construct as it is, so a program with no such case is
unchanged (`refineAll_eq_self`). Inside a refined branch the variable stands for the introduced
binding, a known constructor, and a further case on it is not refined again (Z4): the outermost
case decides, as in the lifter, whose branches read the constructor the first case put in place.
`Known` carries those variables. The brief's prototype refined the inner case too; its prediction
then differs from the program (Z6; doc/reports/REPORT-A6.md).

`refineAll_iff` (H1): the refined term derives what the original derives, at every environment and
value. `source%` never emits the refined term (Z1); pairing predicts from it, and every claim is
carried back to the original by this theorem (Z2). -/

/-- Which variables an enclosing refined case has already put in place, by de Bruijn index. -/
abbrev Known := Nat → Bool

/-- Under one more binder, itself not known. -/
def Known.under (k : Known) : Known
  | 0 => false
  | i + 1 => k i

/-- With the variable of index `i` known too. -/
def Known.with (k : Known) (i : Nat) : Known := fun j => j == i || k j

/-- Whether a case on `s` with these branches is refined: `s` is a variable not yet known that a
branch reads. -/
def refines {Γ : Ctx} {c : Ty} (k : Known) (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : Bool :=
  match s with
  | .var x => !k x.idx && (z.readsIdx x.idx || f.readsIdx (x.idx + 1))
  | _ => false

/-- What is known inside the branches of a case on `s`. -/
def knownIn {Γ : Ctx} {c : Ty} (k : Known) (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : Known :=
  match s with
  | .var x => if refines k s z f then k.with x.idx else k
  | _ => k

/-- A case with its parts refined, itself refined when `r`. -/
def caseOf {Γ : Ctx} {c : Ty} (r : Bool) (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : Tm Γ c :=
  match r, s with
  | true, .var x => refineCase x z f
  | _, s => .caseNat s z f

/-- Refinement of a term under known variables, by recursion on the original term. -/
def refineWith : {Γ : Ctx} → {a : Ty} → Tm Γ a → Known → Tm Γ a
  | _, _, .var x, _ => .var x
  | _, _, .let_ e b, k => .let_ (refineWith e k) (refineWith b k.under)
  | _, _, .choice a b, k => .choice (refineWith a k) (refineWith b k)
  | _, _, .failed, _ => .failed
  | _, _, .zero, _ => .zero
  | _, _, .one, _ => .one
  | _, _, .pair a b, k => .pair (refineWith a k) (refineWith b k)
  | _, _, .fst e, k => .fst (refineWith e k)
  | _, _, .snd e, k => .snd (refineWith e k)
  | _, _, .caseBit s t f, k => .caseBit (refineWith s k) (refineWith t k) (refineWith f k)
  | _, _, .nzero, _ => .nzero
  | _, _, .succ e, k => .succ (refineWith e k)
  | _, _, .caseNat s z f, k => caseOf (refines k s z f) (refineWith s k)
      (refineWith z (knownIn k s z f)) (refineWith f (knownIn k s z f).under)
  | _, _, .free, _ => .free
  | _, _, .eq a b, k => .eq (refineWith a k) (refineWith b k)
  | _, _, .guard c e, k => .guard (refineWith c k) (refineWith e k)
  | _, _, .atom r ts c, _ => .atom r ts c
  | _, _, .recNat s z f, k => .recNat (refineWith s k) (refineWith z k) (refineWith f k.under.under)
  | _, _, .checked o x y, _ => .checked o x y

/-- **Whole-term refinement** (A6.1): nothing is known at the start. -/
def refineAll {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := refineWith e fun _ => false

/-- Two terms with one meaning: the same values at every environment. -/
def Same {Γ : Ctx} {a : Ty} (e e' : Tm Γ a) : Prop := ∀ (ρ : Env Γ) (v : Val a), Derives ρ e v ↔ Derives ρ e' v

theorem iter_same {Γ : Ctx} {c : Ty} {z z' : Tm Γ c} {f f' : Tm (c :: .nat :: Γ) c} (hz : Same z z') (hf : Same f f') {ρ : Env Γ} {n v} (h : Iter ρ z f n v) : Iter ρ z' f' n v := by
  induction h with
  | bot => exact .bot
  | zero h => exact .zero ((hz _ _).mp h)
  | succ _ h ih => exact .succ ih ((hf _ _).mp h)
theorem Same.symm {Γ : Ctx} {a : Ty} {e e' : Tm Γ a} (h : Same e e') : Same e' e := fun ρ v => (h ρ v).symm
theorem caseNat_same {Γ : Ctx} {c : Ty} {s s' : Tm Γ .nat} {z z' : Tm Γ c} {f f' : Tm (.nat :: Γ) c} (hs : Same s s') (hz : Same z z') (hf : Same f f') : Same (.caseNat s z f) (.caseNat s' z' f') := by
  intro ρ v; simp only [Derives.caseNat_iff, hs _ _, hz _ _, hf _ _]

/-- A case keeps its meaning whether or not it is refined. -/
theorem caseOf_same {Γ : Ctx} {c : Ty} (r : Bool) (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) :
    Same (.caseNat s z f) (caseOf r s z f) := by
  intro ρ v
  unfold caseOf
  split
  · exact refineCase_iff _ _ _
  · exact Iff.rfl

/-- Refinement preserves meaning, whatever is known. -/
theorem refineWith_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ k, Same e (refineWith e k) := by
  induction e with
  | var | failed | zero | one | nzero | free | atom | checked => intro _ ρ v; exact Iff.rfl
  | let_ _ _ h₁ h₂ => intro _ ρ v; simp only [refineWith, Derives.let_iff, ← h₁ _ _ _, ← h₂ _ _ _]
  | choice _ _ h₁ h₂ => intro _ ρ v; simp only [refineWith, Derives.choice_iff, ← h₁ _ _ _, ← h₂ _ _ _]
  | pair _ _ h₁ h₂ => intro _ ρ v; simp only [refineWith, Derives.pair_iff, ← h₁ _ _ _, ← h₂ _ _ _]
  | fst _ h => intro _ ρ v; simp only [refineWith, Derives.fst_iff, ← h _ _ _]
  | snd _ h => intro _ ρ v; simp only [refineWith, Derives.snd_iff, ← h _ _ _]
  | caseBit _ _ _ h₁ h₂ h₃ =>
    intro _ ρ v; simp only [refineWith, Derives.caseBit_iff, ← h₁ _ _ _, ← h₂ _ _ _, ← h₃ _ _ _]
  | succ _ h => intro _ ρ v; simp only [refineWith, Derives.succ_iff, ← h _ _ _]
  | eq _ _ h₁ h₂ => intro _ ρ v; simp only [refineWith, Derives.eq_iff, ← h₁ _ _ _, ← h₂ _ _ _]
  | guard _ _ h₁ h₂ => intro _ ρ v; simp only [refineWith, Derives.guard_iff, ← h₁ _ _ _, ← h₂ _ _ _]
  | recNat _ _ _ h₁ h₂ h₃ =>
    intro k ρ v; simp only [refineWith, Derives.recNat_iff, ← h₁ _ _ _]
    exact ⟨fun ⟨n, a, b⟩ => ⟨n, a, iter_same (h₂ _) (h₃ _) b⟩,
      fun ⟨n, a, b⟩ => ⟨n, a, iter_same (h₂ _).symm (h₃ _).symm b⟩⟩
  | caseNat s z f h₁ h₂ h₃ =>
    intro k ρ v
    exact (caseNat_same (h₁ _) (h₂ _) (h₃ _) ρ v).trans (caseOf_same _ _ _ _ ρ v)

/-- **H1 of step A6: refining a whole term preserves its meaning**, at every environment and value. -/
theorem refineAll_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Same e (refineAll e) := refineWith_iff e _

theorem orElse_eq_none {α : Type} {a : Option α} {b : Unit → Option α} :
    a.orElse b = none ↔ a = none ∧ b () = none := by
  cases a <;> simp [Option.orElse]

theorem caseOf_false {Γ : Ctx} {c : Ty} (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) :
    caseOf false s z f = .caseNat s z f := rfl

/-- **Z3: a program with no case on a variable that a branch reads is unchanged**, whatever is
known: where `findLimit` finds nothing, refinement is the identity. -/
theorem refineWith_eq_self {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ p k, findLimit e p = none → refineWith e k = e := by
  induction e with
  | var | failed | zero | one | nzero | free | atom | checked => intro _ _ _; rfl
  | let_ _ _ h₁ h₂ | choice _ _ h₁ h₂ | pair _ _ h₁ h₂ | eq _ _ h₁ h₂ | guard _ _ h₁ h₂ =>
    intro p k h
    simp only [findLimit, orElse_eq_none] at h
    simp only [refineWith, h₁ _ _ h.1, h₂ _ _ h.2]
  | fst _ ih | snd _ ih | succ _ ih =>
    intro p k h
    simp only [findLimit] at h
    simp only [refineWith, ih _ _ h]
  | caseBit _ _ _ h₁ h₂ h₃ | recNat _ _ _ h₁ h₂ h₃ =>
    intro p k h
    simp only [findLimit, orElse_eq_none] at h
    simp only [refineWith, h₁ _ _ h.1.1, h₂ _ _ h.1.2, h₃ _ _ h.2]
  | caseNat s z f h₁ h₂ h₃ =>
    intro p k h
    simp only [findLimit, orElse_eq_none] at h
    obtain ⟨⟨⟨hh, hs⟩, hz⟩, hf⟩ := h
    have hr : refines k s z f = false := by
      cases s with
      | var x =>
        revert hh
        cases hzr : z.readsIdx x.idx <;> cases hfr : f.readsIdx (x.idx + 1) <;>
          simp [refines, hzr, hfr]
      | _ => rfl
    simp only [refineWith, hr, caseOf_false, h₁ _ _ hs, h₂ _ _ hz, h₃ _ _ hf]

theorem refineAll_eq_self {Γ : Ctx} {a : Ty} (e : Tm Γ a) (p : List Nat) (h : findLimit e p = none) :
    refineAll e = e := refineWith_eq_self e p _ h

/-! ## Positions (step A6, Z5)

A path in the refined term maps back to the original term by walking the two together. The refined
branch is the original one, weakened and renamed under an introduced `let`, so its positions are
the original's below that `let`; the `let` itself and the value it binds have no origin of their own. -/

/-- Where a position of the refined term comes from; paths innermost first. -/
inductive Origin where
  /-- The original's subterm at this path. -/
  | at (path : List Nat)
  /-- Introduced by refining the case at this path of the original. -/
  | introduced (casePath : List Nat)
  deriving DecidableEq, Repr

/-- **The origin of a position of `refineAll e`** (Z5): `p` outermost first, `acc` the original's path
so far, innermost first. `none`: the refined term has no such position. -/
def originFrom : {Γ : Ctx} → {a : Ty} → Tm Γ a → Known → List Nat → List Nat → Option Origin
  | _, _, _, _, [], acc => some (.at acc)
  | _, _, .let_ a b, k, i :: p, acc => match i with
    | 0 => originFrom a k p (0 :: acc)
    | 1 => originFrom b k.under p (1 :: acc)
    | _ => none
  | _, _, .choice a b, k, i :: p, acc | _, _, .pair a b, k, i :: p, acc
  | _, _, .eq a b, k, i :: p, acc | _, _, .guard a b, k, i :: p, acc => match i with
    | 0 => originFrom a k p (0 :: acc)
    | 1 => originFrom b k p (1 :: acc)
    | _ => none
  | _, _, .fst e, k, i :: p, acc | _, _, .snd e, k, i :: p, acc
  | _, _, .succ e, k, i :: p, acc => match i with
    | 0 => originFrom e k p (0 :: acc)
    | _ => none
  | _, _, .caseBit s t f, k, i :: p, acc => match i with
    | 0 => originFrom s k p (0 :: acc)
    | 1 => originFrom t k p (1 :: acc)
    | 2 => originFrom f k p (2 :: acc)
    | _ => none
  | _, _, .recNat s t f, k, i :: p, acc => match i with
    | 0 => originFrom s k p (0 :: acc)
    | 1 => originFrom t k p (1 :: acc)
    | 2 => originFrom f k.under.under p (2 :: acc)
    | _ => none
  | _, _, .caseNat s z f, k, i :: p, acc => match i with
    | 0 => originFrom s k p (0 :: acc)
    | 1 => if refines k s z f then match p with
        | 1 :: p => originFrom z (knownIn k s z f) p (1 :: acc)
        | _ => some (.introduced acc)
      else originFrom z (knownIn k s z f) p (1 :: acc)
    | 2 => if refines k s z f then match p with
        | 1 :: p => originFrom f (knownIn k s z f).under p (2 :: acc)
        | _ => some (.introduced acc)
      else originFrom f (knownIn k s z f).under p (2 :: acc)
    | _ => none
  | _, _, _, _, _ :: _, _ => none

/-- The origin of a position of `refineAll e`, given innermost first (as the generator's paths). -/
def originOf {Γ : Ctx} {a : Ty} (e : Tm Γ a) (path : List Nat) : Option Origin :=
  originFrom e (fun _ => false) path.reverse []

/-- The construct at the head of a term, by its number in the declaration of `Tm`. -/
def Tm.head : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ => 0 | _, _, .let_ _ _ => 1 | _, _, .choice _ _ => 2 | _, _, .failed => 3
  | _, _, .zero => 4 | _, _, .one => 5 | _, _, .pair _ _ => 6 | _, _, .fst _ => 7
  | _, _, .snd _ => 8 | _, _, .caseBit _ _ _ => 9 | _, _, .nzero => 10 | _, _, .succ _ => 11
  | _, _, .caseNat _ _ _ => 12 | _, _, .free => 13 | _, _, .eq _ _ => 14 | _, _, .guard _ _ => 15
  | _, _, .atom _ _ _ => 16 | _, _, .recNat _ _ _ => 17 | _, _, .checked _ _ _ => 18

/-- The construct at a position, outermost first. -/
def headAt : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat → Option Nat
  | _, _, e, [] => some e.head
  | _, _, .let_ a b, i :: p | _, _, .choice a b, i :: p | _, _, .pair a b, i :: p
  | _, _, .eq a b, i :: p | _, _, .guard a b, i :: p => match i with
    | 0 => headAt a p
    | 1 => headAt b p
    | _ => none
  | _, _, .fst e, i :: p | _, _, .snd e, i :: p | _, _, .succ e, i :: p => match i with
    | 0 => headAt e p
    | _ => none
  | _, _, .caseBit s t f, i :: p | _, _, .recNat s t f, i :: p | _, _, .caseNat s t f, i :: p =>
    match i with
    | 0 => headAt s p
    | 1 => headAt t p
    | 2 => headAt f p
    | _ => none
  | _, _, _, _ :: _ => none

theorem headAt_nil {Γ : Ctx} {a : Ty} (e : Tm Γ a) : headAt e [] = some e.head := by
  cases e <;> rfl

/-- Renaming keeps every construct where it is. -/
theorem headAt_rename {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ {Δ : Ctx} (r : Ren Γ Δ) (p : List Nat), headAt (e.rename r) p = headAt e p := by
  induction e with
  | var | failed | zero | one | nzero | free | atom | checked =>
    intro _ _ p; cases p <;> rfl
  | let_ _ _ h₁ h₂ | choice _ _ h₁ h₂ | pair _ _ h₁ h₂ | eq _ _ h₁ h₂ | guard _ _ h₁ h₂ =>
    intro _ _ p
    match p with
    | [] => rfl
    | 0 :: p => exact h₁ _ p
    | 1 :: p => exact h₂ _ p
    | (_ + 2) :: _ => rfl
  | fst _ h | snd _ h | succ _ h =>
    intro _ _ p
    match p with
    | [] => rfl
    | 0 :: p => exact h _ p
    | (_ + 1) :: _ => rfl
  | caseBit _ _ _ h₁ h₂ h₃ | recNat _ _ _ h₁ h₂ h₃ | caseNat _ _ _ h₁ h₂ h₃ =>
    intro _ _ p
    match p with
    | [] => rfl
    | 0 :: p => exact h₁ _ p
    | 1 :: p => exact h₂ _ p
    | 2 :: p => exact h₃ _ p
    | (_ + 3) :: _ => rfl

theorem refineWith_head {Γ : Ctx} {a : Ty} (e : Tm Γ a) (k : Known) : (refineWith e k).head = e.head := by
  cases e with
  | caseNat s z f => simp only [refineWith, caseOf]; split <;> rfl
  | _ => rfl

theorem refineWith_caseNat {Γ : Ctx} {c : Ty} (k : Known) (s : Tm Γ .nat) (z : Tm Γ c)
    (f : Tm (.nat :: Γ) c) :
    (refines k s z f = false ∧ refineWith (.caseNat s z f) k = .caseNat (refineWith s k)
      (refineWith z (knownIn k s z f)) (refineWith f (knownIn k s z f).under)) ∨
    (refines k s z f = true ∧ ∃ x, s = .var x ∧ refineWith (.caseNat s z f) k =
      refineCase x (refineWith z (knownIn k s z f)) (refineWith f (knownIn k s z f).under)) := by
  cases h : refines k s z f with
  | false => exact .inl ⟨rfl, by simp only [refineWith, h, caseOf_false]⟩
  | true => cases s with
    | var x => exact .inr ⟨rfl, x, rfl, by simp only [refineWith, h, caseOf]⟩
    | _ => cases h

/-- The law of the position map, whatever is known. -/
theorem originFrom_head {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ (k : Known) (p acc q : List Nat),
    originFrom e k p acc = some (.at q) →
      ∃ r, q = r.reverse ++ acc ∧ headAt (refineWith e k) p = headAt e r := by
  have nil : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (k : Known) (acc q : List Nat),
      originFrom e k [] acc = some (.at q) →
      ∃ r, q = r.reverse ++ acc ∧ headAt (refineWith e k) [] = headAt e r := by
    intro Γ a e k acc q h
    have hq : some (Origin.at acc) = some (.at q) := by cases e <;> exact h
    cases hq
    exact ⟨[], rfl, by rw [headAt_nil, headAt_nil, refineWith_head]⟩
  have step : ∀ {q r acc : List Nat} (i : Nat), q = r.reverse ++ (i :: acc) →
      q = (i :: r).reverse ++ acc := by
    intro q r acc i h; rw [h, List.reverse_cons, List.append_assoc]; rfl
  induction e with
  | var | failed | zero | one | nzero | free | atom | checked =>
    intro k p acc q h
    match p with
    | [] => exact nil _ _ _ _ h
    | _ :: _ => cases h
  | let_ _ _ h₁ h₂ | choice _ _ h₁ h₂ | pair _ _ h₁ h₂ | eq _ _ h₁ h₂ | guard _ _ h₁ h₂ =>
    intro k p acc q h
    match p with
    | [] => exact nil _ _ _ _ h
    | 0 :: p => obtain ⟨r, e, he⟩ := h₁ _ p _ q h; exact ⟨0 :: r, step 0 e, he⟩
    | 1 :: p => obtain ⟨r, e, he⟩ := h₂ _ p _ q h; exact ⟨1 :: r, step 1 e, he⟩
    | (_ + 2) :: _ => cases h
  | fst _ h₁ | snd _ h₁ | succ _ h₁ =>
    intro k p acc q h
    match p with
    | [] => exact nil _ _ _ _ h
    | 0 :: p => obtain ⟨r, e, he⟩ := h₁ _ p _ q h; exact ⟨0 :: r, step 0 e, he⟩
    | (_ + 1) :: _ => cases h
  | caseBit _ _ _ h₁ h₂ h₃ | recNat _ _ _ h₁ h₂ h₃ =>
    intro k p acc q h
    match p with
    | [] => exact nil _ _ _ _ h
    | 0 :: p => obtain ⟨r, e, he⟩ := h₁ _ p _ q h; exact ⟨0 :: r, step 0 e, he⟩
    | 1 :: p => obtain ⟨r, e, he⟩ := h₂ _ p _ q h; exact ⟨1 :: r, step 1 e, he⟩
    | 2 :: p => obtain ⟨r, e, he⟩ := h₃ _ p _ q h; exact ⟨2 :: r, step 2 e, he⟩
    | (_ + 3) :: _ => cases h
  | caseNat s z f h₁ h₂ h₃ =>
    intro k p acc q h
    rcases refineWith_caseNat k s z f with ⟨hr, e⟩ | ⟨hr, x, hs, e⟩
    · match p with
      | [] => exact nil _ _ _ _ h
      | 0 :: p => obtain ⟨r, e', he⟩ := h₁ _ p _ q h; exact ⟨0 :: r, step 0 e', e ▸ he⟩
      | 1 :: p =>
        simp only [originFrom, hr, Bool.false_eq_true, ite_false] at h
        obtain ⟨r, e', he⟩ := h₂ _ p _ q h; exact ⟨1 :: r, step 1 e', e ▸ he⟩
      | 2 :: p =>
        simp only [originFrom, hr, Bool.false_eq_true, ite_false] at h
        obtain ⟨r, e', he⟩ := h₃ _ p _ q h; exact ⟨2 :: r, step 2 e', e ▸ he⟩
      | (_ + 3) :: _ => cases h
    · match p with
      | [] => exact nil _ _ _ _ h
      | 0 :: p =>
        obtain ⟨r, e', he⟩ := h₁ _ p _ q h
        refine ⟨0 :: r, step 0 e', ?_⟩
        rw [e]; subst hs; exact he
      | 1 :: p =>
        simp only [originFrom, hr, ite_true] at h
        match p, h with
        | 1 :: p, h =>
          obtain ⟨r, e', he⟩ := h₂ _ p _ q h
          exact ⟨1 :: r, step 1 e', by rw [e]; exact (headAt_rename _ _ p).trans he⟩
      | 2 :: p =>
        simp only [originFrom, hr, ite_true] at h
        match p, h with
        | 1 :: p, h =>
          obtain ⟨r, e', he⟩ := h₃ _ p _ q h
          exact ⟨2 :: r, step 2 e', by rw [e]; exact (headAt_rename _ _ p).trans he⟩
      | (_ + 3) :: _ => cases h

/-- **The law of the position map** (Z5): where a position of the refined term has an origin, the
original has the same construct there. -/
theorem originOf_head {Γ : Ctx} {a : Ty} {e : Tm Γ a} {p q : List Nat} (h : originOf e p = some (.at q)) :
    headAt (refineAll e) p.reverse = headAt e q.reverse := by
  obtain ⟨r, hq, hr⟩ := originFrom_head e _ _ _ _ h
  rw [hq, List.append_nil, List.reverse_reverse]
  exact hr

end Cleap.Source
