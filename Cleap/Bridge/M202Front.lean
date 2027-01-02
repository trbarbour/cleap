import Cleap.Bridge.M179Ways

/-!
# Cleap.Bridge.M202Front: unknowns that are bound inside the value of a name, moved to the front (step M202)

doc/TASK-LEAN-AFTER-1508.md M202; doc/reports/REPORT-M202.md. `let y := (let z := free; z ≤ 7 &> z + z); y + y` has an unknown that belongs to the value of `y`. The readers of steps M163 and M170 take a query whose unknowns and guards are its own. So
`front` moves what stands before the value of a name in front of the name: `let z := free; z ≤ 7 &> let y := z + z; y + y`.

* **Scope**: the rest of the query was written without `z` in sight, so its variables skip the new binding (`Ren.skip.lift`). As variables are positions, no spelling can be captured, and `let z := …` may stand beside another `z`.
* **Freshness**: each binding that is written gives one unknown. A name is bound once, so all uses of `y` share its `z`, and two names with a `z` of their own have two.
* **A guard may be moved only if the name is needed.** The semantics is lazy: a query that never asks for `y` has a result even where the guards of `y` fail. `needs` is a test for that, and `needs_total` says that it is right. A name without it stays as it is.
* `front_iff`: **the query has the same total results before and after**, for every query. `yes_iff`: so what is asked for is there in one exactly where it is in the other.
* `count_front`: the number of alternatives is the same. They keep their order, so alternative `i` is the one that the text shows.

**Nothing here is trusted beyond the kernel.** `#logic_neg_find` reads a query so where it can't read it as it was written (`NegFind.front`, step M202A; each alternative by itself since step M211A, `M211Each.each`).
-/

namespace Cleap.Bridge.M202Front

open Cleap.Source (Ctx Ty Tm Var Val Env Ren Total Derives linVal)
open Cleap.Bridge.M33First (Ask Yes)
open Cleap.Bridge.M178Ways (ways count)

/-- Whether the variable stands there. -/
def same : {Γ : Ctx} → {a b : Ty} → Var Γ a → Var Γ b → Bool
  | _, _, _, .here, .here => true
  | _, _, _, .there x, .there y => same x y
  | _, _, _, _, _ => false

theorem same_total {Γ : Ctx} {a b : Ty} (x : Var Γ a) (y : Var Γ b) : ∀ {ρ : Env Γ}, same x y = true → Total (ρ.get y) → Total (ρ.get x) := by
  induction x with
  | here => intro ρ h ht; cases y with
    | here => exact ht
    | there => cases h
  | there x ih => intro ρ h ht; cases y with
    | here => cases h
    | there y => cases ρ; exact ih y h ht

/-- **Whether a total result of the query needs a total value of `x`.** `false` says nothing. -/
def needs : {Γ : Ctx} → {a b : Ty} → Var Γ b → Tm Γ a → Bool
  | _, _, _, x, .var y => same x y
  | _, _, _, x, .atom _ ts _ => ts.any fun t => same x t.2
  | _, _, _, x, .guard c e => needs x c || needs x e
  | _, _, _, x, .succ e => needs x e
  | _, _, _, x, .recNat e z (.succ (.var .here)) => needs x e || needs x z
  | _, _, _, x, .let_ e body => needs (.there x) body || (needs .here body && needs x e)
  | _, _, _, _, _ => false

theorem atom_total {Γ : Ctx} {ρ : Env Γ} {b : Ty} (x : Var Γ b) : ∀ {ts : List (Int × Var Γ .nat)} {s : Int}, linVal ρ ts = some s → (ts.any fun t => same x t.2) = true → Total (ρ.get x)
  | [], _, _, h => by cases h
  | (c, y) :: ts, s, hs, h => by
    obtain ⟨n, r, hn, hr, _⟩ := M154Named.linVal_cons.mp hs
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact same_total x y h (by rw [hn]; exact Total.ofNat n)
    · exact atom_total x hr h

theorem needs_total {Γ : Ctx} {a b : Ty} (x : Var Γ b) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, needs x e = true → Total v → Derives ρ e v → Total (ρ.get x) := by
  fun_induction needs x e with
  | case1 _ _ y x =>
    intro ρ v h hv hd
    cases hv.le_eq (Derives.var_iff.mp hd)
    exact same_total x y h hv
  | case2 =>
    intro ρ v h hv hd
    cases v with
    | bot => cases hv
    | zero => rcases Derives.atom_iff.mp hd with h | ⟨h, _⟩ <;> cases h
    | one =>
      obtain ⟨s, hs, _⟩ := Derives.atom_one_iff.mp hd
      exact atom_total _ hs h
  | case3 _ _ x c e hc he =>
    intro ρ v h hv hd
    obtain ⟨h1, h2⟩ := (Derives.guard_iff.mp hd).resolve_left (by rintro rfl; cases hv)
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hc h .one h1
    · exact he h hv h2
  | case4 _ x e ih =>
    intro ρ v h hv hd
    rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
    · cases hv
    · exact ih h (Total.succ_iff.mp hv) hw
  | case5 _ x e z he hz =>
    intro ρ v h hv hd
    obtain ⟨i, j, hi, hj, _⟩ := Cleap.Source.Recursion.add_total hd hv
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact he h (Total.ofNat i) hi
    · exact hz h (Total.ofNat j) hj
  | case6 _ _ x _ e body h1 h2 h3 =>
    intro ρ v h hv hd
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp hd
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact h1 h hv hb
    · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
      exact h3 h' (h2 h hv hb) hu
  | case7 => intro _ _ h; cases h

/-! ## Moving -/

/-- **`let x := e; body`, with what stands before the value of `e` in front.** -/
def over : {Γ : Ctx} → {a b : Ty} → Tm Γ b → Tm (b :: Γ) a → Tm Γ a
  | _, _, _, .let_ e e', body => .let_ e (over e' (body.rename Ren.skip.lift))
  | _, _, _, .guard c e, body => .guard c (over e body)
  | _, _, _, .choice l r, body => .choice (over l body) (over r body)
  | _, _, _, e, body => .let_ e body

/-- Whether nothing stands before the value of `e` that could be moved. -/
def still {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ .. | .guard .. | .choice .. => false
  | _ => true

/-- **The query with the unknowns, guards and choices of its names in front**, for each name that it needs. `needs` goes through the whole query, and the kernel works this out again in every proof. So it is asked only of a name whose value has something to move (step M217). -/
def front : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ e body => if !still e && needs .here body then over (front e) (front body) else .let_ e (front body)
  | _, _, .guard c e => .guard c (front e)
  | _, _, .choice l r => .choice (front l) (front r)
  | _, _, e => e

theorem over_iff {Γ : Ctx} {a b : Ty} (e : Tm Γ b) (body : Tm (b :: Γ) a) : ∀ {ρ : Env Γ} {v : Val a}, (∀ w, Derives (.cons w ρ) body v → Total w) →
    (Derives ρ (over e body) v ↔ Derives ρ (.let_ e body) v) := by
  have bot {Γ : Ctx} {a b : Ty} {body : Tm (b :: Γ) a} {ρ : Env Γ} {v : Val a} (h : ∀ w, Derives (.cons w ρ) body v → Total w) : v ≠ .bot := by
    rintro rfl
    cases h .bot .bot
  fun_induction over e body with
  | case1 _ _ c e e' body ih =>
    intro ρ v h
    have move (u : Val c) (w) : Derives (.cons w (.cons u ρ)) (body.rename Ren.skip.lift) v ↔ Derives (.cons w ρ) body v := Derives.rename_iff body ((Env.Agree.skip ρ u).lift w)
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
      obtain ⟨hc, hw⟩ := (Derives.guard_iff.mp hw).resolve_left (by rintro rfl; cases h _ hb)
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
  | case4 => exact fun _ => .rfl

/-- **The same total results.** -/
theorem front_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Total v → (Derives ρ (front e) v ↔ Derives ρ e v) := by
  fun_induction front e with
  | case1 _ _ _ e body hn h1 h2 =>
    intro ρ v hv
    have hn := (Bool.and_eq_true_iff.mp hn).2
    rw [over_iff _ _ fun w hb => needs_total (ρ := .cons w ρ) .here body hn hv ((h2 hv).mp hb), Derives.let_iff, Derives.let_iff]
    constructor
    · rintro ⟨w, hw, hb⟩
      have hb := (h2 hv).mp hb
      exact ⟨w, (h1 (needs_total (ρ := .cons w ρ) .here body hn hv hb)).mp hw, hb⟩
    · rintro ⟨w, hw, hb⟩
      exact ⟨w, (h1 (needs_total (ρ := .cons w ρ) .here body hn hv hb)).mpr hw, (h2 hv).mpr hb⟩
  | case2 _ _ _ e body _ ih =>
    intro ρ v hv
    simp only [Derives.let_iff, ih hv]
  | case3 _ _ c e ih =>
    intro ρ v hv
    simp only [Derives.guard_iff, ih hv]
  | case4 _ _ l r h1 h2 =>
    intro ρ v hv
    rw [Derives.choice_iff, Derives.choice_iff, h1 hv, h2 hv]
  | case5 => exact fun _ => .rfl

/-- **What is asked for, any result or one value, is there in one exactly where it is in the other.** -/
theorem yes_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : ∀ {q : Ask a}, Yes ρ (front e) q ↔ Yes ρ e q
  | .any => exists_congr fun _ => and_congr_right fun hv => front_iff e hv
  | .value _ hv => front_iff e hv

/-- **The two queries have the same total results.** What an answer about `e'` needs in order to be one about `e`. -/
def Same {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e e' : Tm Γ a) : Prop := ∀ v, Total v → (Derives ρ e' v ↔ Derives ρ e v)

theorem same_front {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Same ρ e (front e) := fun _ hv => front_iff e hv

/-! ## The alternatives -/

theorem count_rename {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {Δ : Ctx} (r : Ren Γ Δ), count (e.rename r) = count e := by
  fun_induction count e with
  | case1 _ _ l r h1 h2 => intro Δ s; show count (l.rename s) + count (r.rename s) = _; rw [h1, h2]
  | case2 _ _ c e ih => intro Δ s; exact ih s
  | case3 _ _ _ e body h1 h2 => intro Δ s; show count (e.rename s) * count (body.rename s.lift) = _; rw [h1, h2]
  | case4 _ _ e h1 h2 h3 => intro Δ s; cases e <;> first | rfl | exact (h1 _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ _ rfl).elim

theorem count_front {Γ : Ctx} {a : Ty} (e : Tm Γ a) : count (front e) = count e := by
  have step {Γ : Ctx} {a b : Ty} (e : Tm Γ b) (body : Tm (b :: Γ) a) : count (over e body) = count e * count body := by
    fun_induction over e body with
    | case1 _ _ _ e e' body ih => show count e * count (over e' _) = count e * count e' * _; rw [ih, count_rename, Nat.mul_assoc]
    | case2 _ _ c e body ih => exact ih
    | case3 _ _ l r body h1 h2 => show count (over l body) + count (over r body) = (count l + count r) * _; rw [h1, h2, Nat.add_mul]
    | case4 => rfl
  fun_induction front e with
  | case1 _ _ _ e body _ h1 h2 => rw [step, h1, h2]; rfl
  | case2 _ _ _ e body _ ih => show count e * count (front body) = _; rw [ih]; rfl
  | case3 _ _ c e ih => exact ih
  | case4 _ _ l r h1 h2 => show count (front l) + count (front r) = _; rw [h1, h2]; rfl
  | case5 => rfl

end Cleap.Bridge.M202Front
