import Cleap.Bridge.GraphRead
library_module bridge

/-!
# Cleap.Bridge.G12Read: a binding that always fails, and a demand inside a branch (steps G12.1, G12.2)

doc/TASK-G12.md Y1 to Y4, H1. The rules that the readable graph's generator
(`Cleap.Bridge.GraphGen`) composes where the body is not one chain of guards over a result:

* **`sread_undef`** (Y1): `let z := e; t`, where `e` derives only the undefined value `⊥`, is `t` at
  `z := ⊥`. There is **no quantifier**: over the numbers of `z` there are none, so `∃ z` would deny the
  results that don't read it. `Undef` is recognised by syntax (Y2): `failed` (`undef_failed`) and a
  choice of two recognised sides (`undef_choice`).
* **`sread_case`, `sread_choice`**: a case on a number and a choice in the body are a disjunction, one
  side for each branch. A demand of the undefined value in one branch removes that branch's
  results and no others, which is why the binding is not dropped as "unused" (Y3).
* **A reading without results**: a result that contains `⊥` is no total value (`sread_undef_leaf`), and
  an atom over `⊥` does not hold (`atom_undef`). The propositional rules below remove such a side from
  the statement, as `AltsRead.choiceFailL` does for an alternative that fails, so the statement says
  what the results are. A body without any is stated `… ↔ False` (Y4: "no result" is a claim, a
  refusal is none).
-/

namespace Cleap.Bridge.GraphRead

open Cleap.Source

/-! ## Y1, Y2: the undefined binding -/

/-- **A term that always fails**: every value it derives is `⊥`. -/
def Undef {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Prop := ∀ u, Derives ρ e u → u = .bot

/-- `failed` always fails. -/
theorem undef_failed {Γ : Ctx} {a : Ty} {ρ : Env Γ} : Undef ρ (.failed : Tm Γ a) :=
  fun _ => Derives.failed_iff.mp

/-- A variable bound to the undefined value always fails (step G13.3, T6). -/
theorem undef_var {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ a} (h : ρ.get x = .bot) :
    Undef ρ (.var x) :=
  fun _ d => Le.bot_iff.mp (h ▸ Derives.var_iff.mp d)

/-- A choice of two terms that always fail always fails. -/
theorem undef_choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {ea eb : Tm Γ a} (ha : Undef ρ ea)
    (hb : Undef ρ eb) : Undef ρ (.choice ea eb) :=
  fun u d => (Derives.choice_iff.mp d).elim (ha u) (hb u)

/-- **Y1 on derivations**: a binding that always fails is its body at the undefined value. -/
theorem derives_let_undef {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ a} (h : Undef ρ e)
    (t : Tm (a :: Γ) b) (v : Val b) :
    Derives ρ (.let_ e t) v ↔ Derives (.cons .bot ρ) t v := by
  rw [Derives.let_iff]
  constructor
  · rintro ⟨u, du, hu⟩
    exact h u du ▸ hu
  · exact fun d => ⟨.bot, .bot, d⟩

/-- **H1, the undefined binding read** (Y1): substituted by the undefined value, without a
quantifier. -/
theorem sread_undef {Γ : Ctx} {a b : Ty} {e : Tm Γ a} (δ : PEnv Γ) (h : Undef δ.enc e)
    (t : Tm (a :: Γ) b) (v : Val b) : SRead (.let_ e t) δ v ↔ SRead t (.cons .bot δ) v :=
  and_congr_right fun _ => derives_let_undef h t v

/-! ## A deterministic binding, a guard, a choice and a case, over any body -/

/-- A deterministic binding (steps G12.2, G12.5): its body at the bound term's approximant. -/
theorem sread_let_det {Γ : Ctx} {a b : Ty} (e : Tm Γ a) (t : Tm (a :: Γ) b) (he : Tm.det e = true)
    (δ : PEnv Γ) (v : Val b) : SRead (.let_ e t) δ v ↔ SRead t (.cons (dev e δ) δ) v := by
  show (Total v ∧ _) ↔ (Total v ∧ _)
  refine and_congr_right fun _ => ?_
  rw [Derives.let_iff]
  constructor
  · rintro ⟨u, du, hu⟩
    exact hu.env_mono (Env.Le.cons ((derives_iff_dev e he δ u).mp du) (fun _ _ => Le.refl _))
  · exact fun d => ⟨_, (derives_iff_dev e he δ _).mpr (Le.refl _), d⟩

/-- A guard with a deterministic condition, over any body. -/
theorem sread_guard {Γ : Ctx} {a : Ty} (c : Tm Γ .bit) (e : Tm Γ a) (hc : Tm.det c = true)
    (δ : PEnv Γ) (v : Val a) : SRead (.guard c e) δ v ↔ (dev c δ = .bit true ∧ SRead e δ v) := by
  show (Total v ∧ Derives δ.enc (.guard c e) v) ↔ (_ ∧ Total v ∧ Derives δ.enc e v)
  rw [Derives.guard_iff, derives_iff_dev c hc δ .one, one_le_enc]
  constructor
  · rintro ⟨hv, h | ⟨h, d⟩⟩
    · exact absurd h hv.ne_bot
    · exact ⟨h, hv, d⟩
  · rintro ⟨h, hv, d⟩
    exact ⟨hv, .inr ⟨h, d⟩⟩

/-- A choice in the body: the results of either side. -/
theorem sread_choice {Γ : Ctx} {a : Ty} (ea eb : Tm Γ a) (δ : PEnv Γ) (v : Val a) :
    SRead (.choice ea eb) δ v ↔ (SRead ea δ v ∨ SRead eb δ v) := by
  show (Total v ∧ Derives δ.enc (.choice ea eb) v) ↔ _
  rw [Derives.choice_iff]
  exact and_or_left

/-- A case on a number `n`: the zero branch when `n` is `0`, the successor branch at the predecessor
`m` when it is not. -/
theorem sread_case {Γ : Ctx} {a : Ty} (s : Tm Γ .nat) (z : Tm Γ a) (f : Tm (.nat :: Γ) a)
    (hs : Tm.det s = true) (δ : PEnv Γ) (v : Val a) (n m : Nat) (hn : dev s δ = .num n)
    (hm : m = n - 1) :
    SRead (.caseNat s z f) δ v ↔
      ((n = 0 ∧ SRead z δ v) ∨ (1 ≤ n ∧ SRead f (.cons (.num m) δ) v)) := by
  subst hm
  have hd : ∀ u, Derives δ.enc s u ↔ u ⊑ Val.ofNat n := fun u => by
    rw [derives_iff_dev s hs δ u, hn]; rfl
  show (Total v ∧ Derives δ.enc (.caseNat s z f) v) ↔ _
  rw [Derives.caseNat_iff]
  constructor
  · rintro ⟨hv, h | ⟨h, d⟩ | ⟨u, h, d⟩⟩
    · exact absurd h hv.ne_bot
    · cases n with
      | zero => exact .inl ⟨rfl, hv, d⟩
      | succ n => cases (hd _).mp h
    · cases n with
      | zero => cases (hd _).mp h
      | succ n =>
        cases (hd _).mp h with
        | succ h =>
          exact .inr ⟨Nat.succ_le_succ (Nat.zero_le _), hv,
            d.env_mono (Env.Le.cons h (fun _ _ => Le.refl _))⟩
  · rintro (⟨rfl, hv, d⟩ | ⟨h, hv, d⟩)
    · exact ⟨hv, .inr (.inl ⟨(hd _).mpr (Le.refl _), d⟩)⟩
    · cases n with
      | zero => cases h
      | succ n => exact ⟨hv, .inr (.inr ⟨_, (hd _).mpr (Le.refl _), d⟩)⟩

/-- A case on the undefined value has no result. -/
theorem sread_case_undef {Γ : Ctx} {a : Ty} (s : Tm Γ .nat) (z : Tm Γ a) (f : Tm (.nat :: Γ) a)
    (hs : Tm.det s = true) (δ : PEnv Γ) (v : Val a) (hn : dev s δ = .bot) :
    SRead (.caseNat s z f) δ v ↔ False := by
  have hd : ∀ u, Derives δ.enc s u → u = .bot := fun u d => by
    have h := (derives_iff_dev s hs δ u).mp d
    rw [hn] at h
    exact Le.bot_iff.mp h
  refine iff_of_false ?_ id
  rintro ⟨hv, d⟩
  rcases Derives.caseNat_iff.mp d with h | ⟨h, -⟩ | ⟨u, h, -⟩
  · exact hv.ne_bot h
  · cases hd _ h
  · cases hd _ h

/-- A case on a successor of an approximant that is not a number: the successor branch, which binds
that approximant and may not read it. -/
theorem sread_case_suc {Γ : Ctx} {a : Ty} (s : Tm Γ .nat) (z : Tm Γ a) (f : Tm (.nat :: Γ) a)
    (hs : Tm.det s = true) (δ : PEnv Γ) (v : Val a) (x : PD .nat) (hn : dev s δ = .suc x) :
    SRead (.caseNat s z f) δ v ↔ SRead f (.cons x δ) v := by
  have hd : ∀ u, Derives δ.enc s u ↔ u ⊑ Val.succ x.enc := fun u => by
    rw [derives_iff_dev s hs δ u, hn]; rfl
  show (Total v ∧ Derives δ.enc (.caseNat s z f) v) ↔ _
  rw [Derives.caseNat_iff]
  constructor
  · rintro ⟨hv, h | ⟨h, d⟩ | ⟨u, h, d⟩⟩
    · exact absurd h hv.ne_bot
    · cases (hd _).mp h
    · cases (hd _).mp h with
      | succ h => exact ⟨hv, d.env_mono (Env.Le.cons h (fun _ _ => Le.refl _))⟩
  · rintro ⟨hv, d⟩
    exact ⟨hv, .inr (.inr ⟨_, (hd _).mpr (Le.refl _), d⟩)⟩

/-! ## A reading without results -/

/-- An approximant below a total value from above is full: what a result with an undefined part is
not. -/
theorem PD.full_of_total_le : {a : Ty} → (x : PD a) → {v : Val a} → Total v → v ⊑ x.enc →
    x.full = true
  | _, .bot, _, hv, h => absurd (Le.bot_iff.mp h) hv.ne_bot
  | _, .bit _, _, _, _ => rfl
  | _, .num _, _, _, _ => rfl
  | _, .pair x y, _, hv, h => by
    cases h with
    | bot => exact absurd rfl hv.ne_bot
    | pair h₁ h₂ =>
      cases hv with
      | pair t₁ t₂ =>
        show (x.full && y.full) = true
        rw [PD.full_of_total_le x t₁ h₁, PD.full_of_total_le y t₂ h₂]; rfl
  | _, .suc x, _, hv, h => by
    cases h with
    | bot => exact absurd rfl hv.ne_bot
    | succ h => cases hv with | succ t => exact PD.full_of_total_le x t h

/-- **A result that demands the undefined value** is no result: no total value is below it. -/
theorem sread_undef_leaf {Γ : Ctx} {a : Ty} (r : Tm Γ a) (hr : Tm.det r = true) (δ : PEnv Γ)
    (hf : (dev r δ).full = false) (v : Val a) : SRead r δ v ↔ False := by
  refine iff_of_false (fun h => ?_) id
  obtain ⟨hv, hl⟩ := (sread_det r hr δ v).mp h
  rw [PD.full_of_total_le _ hv hl] at hf
  cases hf

/-- **An atom that demands the undefined value** does not hold. -/
theorem atom_undef {Γ : Ctx} (c : Tm Γ .bit) (δ : PEnv Γ) (h : dev c δ = .bot) :
    dev c δ = .bit true ↔ False :=
  iff_of_false (fun h' => by rw [h] at h'; cases h') id

/-! ## A side without results leaves the statement -/

theorem and_none_left {p q : Prop} (hp : p ↔ False) : p ∧ q ↔ False :=
  iff_of_false (fun h => hp.mp h.1) id

theorem and_none_right {p q : Prop} (hq : q ↔ False) : p ∧ q ↔ False :=
  iff_of_false (fun h => hq.mp h.2) id

theorem or_none_left {p q r : Prop} (hp : p ↔ False) (hq : q ↔ r) : p ∨ q ↔ r :=
  ⟨fun h => h.elim (fun h => (hp.mp h).elim) hq.mp, fun h => .inr (hq.mpr h)⟩

theorem or_none_right {p q r : Prop} (hp : p ↔ r) (hq : q ↔ False) : p ∨ q ↔ r :=
  ⟨fun h => h.elim hp.mp (fun h => (hq.mp h).elim), fun h => .inl (hp.mpr h)⟩

theorem exists_none {α : Sort _} {P : α → Prop} (h : ∀ x, P x ↔ False) : (∃ x, P x) ↔ False :=
  iff_of_false (fun ⟨x, hx⟩ => (h x).mp hx) id

end Cleap.Bridge.GraphRead
