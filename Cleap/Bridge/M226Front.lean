import Cleap.Bridge.M202Front

/-!
# Cleap.Bridge.M226Front: what a name has in front, also where only its constructor is needed (step M226)

doc/TASK-LEAN-AFTER-1702.md M226; doc/reports/REPORT-M226.md. Step M202's `front` moves the unknowns, guards and choices of a name in front of the query if the query needs a **total** value of the name. A `match` needs less: it looks at the constructor. With `succ failed` it goes
on. So `front` leaves a name alone that is only matched on.

* `uses t k x e`: a good result of `e` needs a good value of `x`. **Good is total for `true`, and "has a constructor" for `false`.** `t` is for the result and `k` for `x`.
* `lead t` moves with that. `lead_iff`: the same good results.
* A name whose value is `failed` makes the query `failed`, if the query looks at it.
-/

namespace Cleap.Bridge.M226Front

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Ren Iter)
open Cleap.Bridge.M202Front (same same_total atom_total)

/-- Total, or only not without a constructor. -/
def Good {a : Ty} (t : Bool) (v : Val a) : Prop := if t then Total v else v ≠ .bot

theorem Good.ne {a : Ty} {v : Val a} : ∀ {t : Bool}, Good t v → v ≠ .bot
  | true, h => by rintro rfl; cases h
  | false, h => h

theorem Good.of_total {a : Ty} {v : Val a} (h : Total v) : ∀ {t : Bool}, Good t v
  | true => h
  | false => fun hb => by rw [hb] at h; cases h

theorem Good.bit {v : Val .bit} (h : v ≠ .bot) : Total v := by
  cases v with
  | bot => exact (h rfl).elim
  | zero => exact .zero
  | one => exact .one

theorem same_ne {Γ : Ctx} {a b : Ty} (x : Var Γ a) (y : Var Γ b) : ∀ {ρ : Env Γ}, same x y = true → ρ.get y ≠ .bot → ρ.get x ≠ .bot := by
  induction x with
  | here => intro ρ h ht; cases y with
    | here => exact ht
    | there => cases h
  | there x ih => intro ρ h ht; cases y with
    | here => cases h
    | there y => cases ρ; exact ih y h ht

/-- Whether the recursion is a sum: one more successor in each step. -/
def isSum {Γ : Ctx} : {c : Ty} → Tm (c :: .nat :: Γ) c → Bool
  | .nat, .succ (.var .here) => true
  | _, _ => false

theorem sum_total {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {v : Val c} (h : isSum f = true) (hv : Total v) (hd : Derives ρ (.recNat s z f) v) :
    (∃ u, Total u ∧ Derives ρ s u) ∧ ∃ u, Total u ∧ Derives ρ z u := by
  unfold isSum at h
  split at h
  · obtain ⟨i, j, hi, hj, _⟩ := Cleap.Source.Recursion.add_total hd hv
    exact ⟨⟨_, Total.ofNat i, hi⟩, _, Total.ofNat j, hj⟩
  · cases h

/-- **Whether a good result of the query needs a good value of `x`.** `false` says nothing. -/
def uses : {Γ : Ctx} → {a b : Ty} → (t k : Bool) → Var Γ b → Tm Γ a → Bool
  | _, _, _, t, k, x, .var y => (t || !k) && same x y
  | _, _, _, _, _, x, .atom _ ts _ => ts.any fun t => same x t.2
  | _, _, _, _, _, _, .failed => true
  | _, _, _, t, k, x, .guard c e => uses true k x c || uses t k x e
  | _, _, _, t, k, x, .succ e => t && uses true k x e
  | _, _, _, t, k, x, .recNat s z f => uses false k x s || ((t && isSum f) && (uses true k x s || uses true k x z))
  | _, _, _, t, k, x, .caseNat s z f => uses false k x s || (uses t k x z && uses t k (.there x) f)
  | _, _, _, t, k, x, .caseBit s l r => uses true k x s || (uses t k x l && uses t k x r)
  | _, _, _, t, k, x, .let_ e body => uses t k (.there x) body || (uses t false .here body && (uses false k x e || (uses t true .here body && uses true k x e)))
  | _, _, _, _, _, _, _ => false

theorem uses_good {Γ : Ctx} {a b : Ty} (t k : Bool) (x : Var Γ b) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, uses t k x e = true → Good t v → Derives ρ e v → Good k (ρ.get x) := by
  fun_induction uses t k x e with
  | case1 _ _ t k y x =>
    intro ρ v h hv hd
    obtain ⟨h, hs⟩ := Bool.and_eq_true_iff.mp h
    have hl := Derives.var_iff.mp hd
    cases t with
    | true => cases Total.le_eq hv hl; exact .of_total (same_total x y hs hv)
    | false =>
      cases k with
      | true => cases h
      | false => exact same_ne x y hs fun h => hv (by rw [h] at hl; cases hl; rfl)
  | case2 _ _ t k x _ ts =>
    intro ρ v h hv hd
    cases v with
    | bot => exact (hv.ne rfl).elim
    | zero => rcases Derives.atom_iff.mp hd with h | ⟨h, _⟩ <;> cases h
    | one =>
      obtain ⟨s, hs, _⟩ := Derives.atom_one_iff.mp hd
      exact .of_total (atom_total _ hs h)
  | case3 => intro ρ v _ hv hd; exact (hv.ne (Derives.failed_iff.mp hd)).elim
  | case4 _ _ t k x c e hc he =>
    intro ρ v h hv hd
    obtain ⟨h1, h2⟩ := (Derives.guard_iff.mp hd).resolve_left hv.ne
    exact (Bool.or_eq_true_iff.mp h).elim (fun h => hc h Total.one h1) fun h => he h hv h2
  | case5 _ t k x e ih =>
    intro ρ v h hv hd
    obtain ⟨ht, h⟩ := Bool.and_eq_true_iff.mp h
    subst ht
    obtain ⟨w, rfl, hw⟩ := (Derives.succ_iff.mp hd).resolve_left hv.ne
    exact ih h (Total.succ_iff.mp hv) hw
  | case6 _ _ t k x s z f h1 h2 h3 =>
    intro ρ v h hv hd
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨n, hn, hi⟩ := Derives.recNat_iff.mp hd
      exact h1 h (fun h => by subst h; cases hi; exact hv.ne rfl) hn
    · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ht, h⟩ := Bool.and_eq_true_iff.mp h
      subst ht
      obtain ⟨⟨_, hi, hs⟩, _, hj, hz⟩ := sum_total h hv hd
      exact (Bool.or_eq_true_iff.mp h').elim (fun h => h2 h hi hs) fun h => h3 h hj hz
  | case7 _ _ t k x s z f h1 h2 h3 =>
    intro ρ v h hv hd
    rcases (Derives.caseNat_iff.mp hd).resolve_left hv.ne with ⟨hs, hd⟩ | ⟨u, hs, hd⟩
    · exact (Bool.or_eq_true_iff.mp h).elim (fun h => h1 h (fun h => by cases h) hs) fun h => h2 (Bool.and_eq_true_iff.mp h).1 hv hd
    · exact (Bool.or_eq_true_iff.mp h).elim (fun h => h1 h (fun h => by cases h) hs) fun h => h3 (ρ := .cons u ρ) (Bool.and_eq_true_iff.mp h).2 hv hd
  | case8 _ _ t k x s l r h1 h2 h3 =>
    intro ρ v h hv hd
    rcases (Derives.caseBit_iff.mp hd).resolve_left hv.ne with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact (Bool.or_eq_true_iff.mp h).elim (fun h => h1 h Total.zero hs) fun h => h2 (Bool.and_eq_true_iff.mp h).1 hv hd
    · exact (Bool.or_eq_true_iff.mp h).elim (fun h => h1 h Total.one hs) fun h => h3 (Bool.and_eq_true_iff.mp h).2 hv hd
  | case9 _ _ t k x _ e body h1 h2 h3 h4 h5 =>
    intro ρ v h hv hd
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp hd
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact h1 (ρ := .cons u ρ) h hv hb
    · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
      rcases Bool.or_eq_true_iff.mp h' with h' | h'
      · exact h3 h' (h2 (ρ := .cons u ρ) h hv hb) hu
      · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h'
        exact h5 h' (h4 (ρ := .cons u ρ) h hv hb) hu
  | case10 => intro _ _ h; cases h

/-! ## Moving -/

/-- **`let x := e; body`, with what stands before the value of `e` in front**, as `M202Front.over`, and `failed` if the value is. -/
def over : {Γ : Ctx} → {a b : Ty} → Tm Γ b → Tm (b :: Γ) a → Tm Γ a
  | _, _, _, .let_ e e', body => .let_ e (over e' (body.rename Ren.skip.lift))
  | _, _, _, .guard c e, body => .guard c (over e body)
  | _, _, _, .choice l r, body => .choice (over l body) (over r body)
  | _, _, _, .failed, _ => .failed
  | _, _, _, e, body => .let_ e body

/-- Whether nothing stands before the value of `e` that could be moved. -/
def still {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ .. | .guard .. | .choice .. | .failed => false
  | _ => true

/-- **The query with the unknowns, guards and choices of its names in front**, for each name that a good result uses. -/
def lead : {Γ : Ctx} → {a : Ty} → Bool → Tm Γ a → Tm Γ a
  | _, _, t, .let_ e body =>
    if !still e && uses t false .here body then over (lead (uses t true .here body) e) (lead t body) else .let_ e (lead t body)
  | _, _, t, .guard c e => .guard c (lead t e)
  | _, _, t, .choice l r => .choice (lead t l) (lead t r)
  | _, _, _, e => e

theorem over_iff {Γ : Ctx} {a b : Ty} (e : Tm Γ b) (body : Tm (b :: Γ) a) : ∀ {ρ : Env Γ} {v : Val a}, (∀ w, Derives (.cons w ρ) body v → w ≠ .bot) →
    (Derives ρ (over e body) v ↔ Derives ρ (.let_ e body) v) := by
  have bot {Γ : Ctx} {a b : Ty} {body : Tm (b :: Γ) a} {ρ : Env Γ} {v : Val a} (h : ∀ w, Derives (.cons w ρ) body v → w ≠ .bot) : v ≠ .bot := by
    rintro rfl
    exact h .bot .bot rfl
  fun_induction over e body with
  | case1 _ _ c e e' body ih =>
    intro ρ v h
    have move (u : Val c) (w) : Derives (.cons w (.cons u ρ)) (body.rename Ren.skip.lift) v ↔ Derives (.cons w ρ) body v := Derives.rename_iff body ((Source.Env.Agree.skip ρ u).lift w)
    constructor
    · intro hd
      obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp ((ih fun w hb => h w ((move u w).mp hb)).mp hd)
      exact .let_ (.let_ hu hw) ((move u w).mp hb)
    · intro hd
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hd
      obtain ⟨u, hu, hw⟩ := Derives.let_iff.mp hw
      exact .let_ hu ((ih fun w hb => h w ((move u w).mp hb)).mpr (.let_ hw ((move u w).mpr hb)))
  | case2 _ _ c e body ih =>
    intro ρ v h
    constructor
    · intro hd
      obtain ⟨hc, hd⟩ := (Derives.guard_iff.mp hd).resolve_left (bot h)
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp ((ih h).mp hd)
      exact .let_ (.guard hc hw) hb
    · intro hd
      obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hd
      obtain ⟨hc, hw⟩ := (Derives.guard_iff.mp hw).resolve_left (h w hb)
      exact .guard hc ((ih h).mpr (.let_ hw hb))
  | case3 _ _ l r body h1 h2 =>
    intro ρ v h
    rw [Derives.choice_iff, h1 h, h2 h, Derives.let_iff, Derives.let_iff, Derives.let_iff]
    constructor
    · rintro (⟨w, hw, hb⟩ | ⟨w, hw, hb⟩)
      · exact ⟨w, .choiceL hw, hb⟩
      · exact ⟨w, .choiceR hw, hb⟩
    · rintro ⟨w, hw, hb⟩
      exact (Derives.choice_iff.mp hw).elim (fun hw => .inl ⟨w, hw, hb⟩) fun hw => .inr ⟨w, hw, hb⟩
  | case4 =>
    intro ρ v h
    refine ⟨fun hd => (bot h (Derives.failed_iff.mp hd)).elim, fun hd => ?_⟩
    obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hd
    exact (h w hb (Derives.failed_iff.mp hw)).elim
  | case5 => exact fun _ => .rfl

/-- **The same good results.** -/
theorem lead_iff {Γ : Ctx} {a : Ty} (t : Bool) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Good t v → (Derives ρ (lead t e) v ↔ Derives ρ e v) := by
  fun_induction lead t e with
  | case1 _ _ t _ e body hn h1 h2 =>
    intro ρ v hv
    have hn := (Bool.and_eq_true_iff.mp hn).2
    have good (w) (hb : Derives (.cons w ρ) body v) : Good (uses t true .here body) w := by
      cases hu : uses t true .here body with
      | true => exact uses_good (ρ := .cons w ρ) t true .here body hu hv hb
      | false => exact uses_good (ρ := .cons w ρ) t false .here body hn hv hb
    rw [over_iff _ _ fun w hb => (good w ((h2 hv).mp hb)).ne, Derives.let_iff, Derives.let_iff]
    constructor
    · rintro ⟨w, hw, hb⟩
      have hb := (h2 hv).mp hb
      exact ⟨w, (h1 (good w hb)).mp hw, hb⟩
    · rintro ⟨w, hw, hb⟩
      exact ⟨w, (h1 (good w hb)).mpr hw, (h2 hv).mpr hb⟩
  | case2 _ _ t _ e body _ ih => intro ρ v hv; simp only [Derives.let_iff, ih hv]
  | case3 _ _ t c e ih => intro ρ v hv; simp only [Derives.guard_iff, ih hv]
  | case4 _ _ t l r h1 h2 => intro ρ v hv; rw [Derives.choice_iff, Derives.choice_iff, h1 hv, h2 hv]
  | case5 => exact fun _ => .rfl

/-- The query with everything in front that a total result needs. -/
def front {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := lead true e

theorem front_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (front e) v ↔ Derives ρ e v := lead_iff true e hv

end Cleap.Bridge.M226Front
