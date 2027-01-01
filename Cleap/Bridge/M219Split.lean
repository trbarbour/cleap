import Cleap.Bridge.M211Each

/-!
# Cleap.Bridge.M219Split: a case for each value of a `Bool` unknown that the query matches on (step M219)

doc/TASK-LEAN-AFTER-1635.md M219; doc/reports/REPORT-M219.md. No reader of the "no result" proofs reads a `match`. Here an alternative that matches on a named unknown of type `Bool` is written out twice, once for each value of the name.

* **The name has its value, and every `match` on it is the branch of that value** (`pick`). The unknown is not drawn again for each `match`. `pick_iff`: that is the same query wherever the name has this value.
* `coin` writes the first such unknown as the choice of its two values, where it is bound, and `cases` goes on with the next one in each case. An unknown that the query doesn't match on stays as it is.
* **`split_iff`: the split query has a total value exactly where the query has it, in the same environment.** So an answer about the one is an answer about the other, and so is a changed input (`works_split`).
* `split` puts the unknowns, guards and choices of names in front too, as step M211's `each` does. Without a `match` to split it is that.
-/

namespace Cleap.Bridge.M219Split

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.M178Ways (ways count)
open Cleap.Bridge.M202Front (front front_iff needs Same)
open Cleap.Bridge.M211Each (gather)
open Cleap.Bridge.M198Gaps (Parts parts? parts_reading)

/-! ## A match on a name whose value is known -/

/-- The value `b`. -/
def bit (b : Bool) : Val .bit := if b then .one else .zero

/-- Whether the variable stands there, where both are of type `Bool`. -/
def isVar {Γ : Ctx} (x : Var Γ .bit) : Tm Γ .bit → Bool
  | .var y => decide (x = y)
  | _ => false

theorem isVar_eq {Γ : Ctx} {x : Var Γ .bit} {s : Tm Γ .bit} (h : isVar x s = true) : s = .var x := by
  unfold isVar at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

/-- **Each match on `x` is the branch of the value `b`**, in every place where `x` is in sight. So all of them have the same value. -/
def pick : {Γ : Ctx} → {a : Ty} → Var Γ .bit → Bool → Tm Γ a → Tm Γ a
  | _, _, x, b, .caseBit s t f => if isVar x s then (if b then pick x b f else pick x b t) else .caseBit s (pick x b t) (pick x b f)
  | _, _, x, b, .let_ e body => .let_ (pick x b e) (pick (.there x) b body)
  | _, _, x, b, .guard c e => .guard c (pick x b e)
  | _, _, x, b, .choice l r => .choice (pick x b l) (pick x b r)
  | _, _, x, b, .succ e => .succ (pick x b e)
  | _, _, _, _, e => e

theorem pick_iff {Γ : Ctx} {a : Ty} (x : Var Γ .bit) (b : Bool) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, ρ.get x = bit b → (Derives ρ (pick x b e) v ↔ Derives ρ e v) := by
  fun_induction pick x b e with
  | case1 _ _ x s t f hs ih =>
    intro ρ v h
    cases isVar_eq hs
    rw [ih h, Derives.caseBit_iff, Derives.var_iff, Derives.var_iff, h]
    constructor
    · exact fun hv => .inr (.inr ⟨.one, hv⟩)
    · rintro (rfl | ⟨h, _⟩ | ⟨_, hv⟩)
      · exact .bot
      · cases h
      · exact hv
  | case2 _ _ x b s t f hs hb ih =>
    intro ρ v h
    cases isVar_eq hs
    cases b with
    | true => exact (hb rfl).elim
    | false =>
      rw [ih h, Derives.caseBit_iff, Derives.var_iff, Derives.var_iff, h]
      constructor
      · exact fun hv => .inr (.inl ⟨.zero, hv⟩)
      · rintro (rfl | ⟨_, hv⟩ | ⟨h, _⟩)
        · exact .bot
        · exact hv
        · cases h
  | case3 _ _ x b s t f _ ih1 ih2 => intro ρ v h; rw [Derives.caseBit_iff, Derives.caseBit_iff, ih1 h, ih2 h]
  | case4 _ _ x b _ e body ih1 ih2 => intro ρ v h; simp only [Derives.let_iff, ih1 h]; exact exists_congr fun u => and_congr_right fun _ => ih2 (ρ := .cons u ρ) h
  | case5 _ _ x b c e ih => intro ρ v h; simp only [Derives.guard_iff, ih h]
  | case6 _ _ x b l r ih1 ih2 => intro ρ v h; rw [Derives.choice_iff, Derives.choice_iff, ih1 h, ih2 h]
  | case7 _ x b e ih => intro ρ v h; simp only [Derives.succ_iff, ih h]
  | case8 => exact fun _ => .rfl

/-- Whether there is a `match` on `x` in such a place. -/
def matched : {Γ : Ctx} → {a : Ty} → Var Γ .bit → Tm Γ a → Bool
  | _, _, x, .caseBit s t f => isVar x s || matched x t || matched x f
  | _, _, x, .let_ e body => matched x e || matched (.there x) body
  | _, _, x, .guard _ e => matched x e
  | _, _, x, .choice l r => matched x l || matched x r
  | _, _, x, .succ e => matched x e
  | _, _, _, _ => false

/-! ## One draw for each unknown -/

/-- Whether there is an unknown to write so. One in the value of a name counts only if the query needs that name: otherwise both cases would be the same. -/
def tossed : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .let_ (a := .bit) .free body => matched .here body || tossed body
  | _, _, .let_ e body => (tossed e && needs .here body) || tossed body
  | _, _, .guard _ e => tossed e
  | _, _, _ => false

/-- **The first `Bool` unknown that the query matches on, as the choice of its two values**, where it is bound. -/
def coin : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ (a := .bit) .free body => if matched .here body then .let_ (.choice .zero .one) body else .let_ .free (coin body)
  | _, _, .let_ e body => if tossed e && needs .here body then .let_ (coin e) body else .let_ e (coin body)
  | _, _, .guard c e => .guard c (coin e)
  | _, _, e => e

theorem free_bit {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.bit :: Γ) a} {v : Val a} : Derives ρ (.let_ .free body) v ↔ Derives ρ (.let_ (.choice .zero .one) body) v := by
  rw [Derives.let_iff, Derives.let_iff]
  constructor
  · rintro ⟨u, _, h⟩
    cases u with
    | bot => exact ⟨.bot, .bot, h⟩
    | zero => exact ⟨.zero, .choiceL .zero, h⟩
    | one => exact ⟨.one, .choiceR .one, h⟩
  · rintro ⟨u, _, h⟩; exact ⟨u, .free, h⟩

/-- **The same values**, total or not. -/
theorem coin_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (coin e) v ↔ Derives ρ e v := by
  fun_induction coin e with
  | case1 => exact free_bit.symm
  | case2 _ _ body _ ih => intro ρ v; simp only [Derives.let_iff, ih]
  | case3 _ _ _ e body _ _ ih => intro ρ v; simp only [Derives.let_iff, ih]
  | case4 _ _ _ e body _ _ ih => intro ρ v; simp only [Derives.let_iff, ih]
  | case5 _ _ c e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case6 => exact .rfl

/-! ## The names with a value -/

/-- **Each name whose value is `false` or `true`, with its matches resolved.** -/
def known : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ (a := .bit) .zero body => .let_ .zero (pick .here false (known body))
  | _, _, .let_ (a := .bit) .one body => .let_ .one (pick .here true (known body))
  | _, _, .let_ e body => .let_ (known e) (known body)
  | _, _, .guard c e => .guard c (known e)
  | _, _, .choice l r => .choice (known l) (known r)
  | _, _, e => e

/-- A name for a value may as well have it. -/
theorem let_value {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ b} {u : Val b} {body : Tm (b :: Γ) a} {v : Val a} (he : ∀ {w}, Derives ρ e w ↔ w ⊑ u) :
    Derives ρ (.let_ e body) v ↔ Derives (.cons u ρ) body v := by
  rw [Derives.let_iff]
  constructor
  · rintro ⟨w, hw, h⟩; exact Derives.env_mono h (.cons (he.mp hw) (fun _ _ => .refl _))
  · exact fun h => ⟨u, he.mpr (.refl u), h⟩

theorem known_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (known e) v ↔ Derives ρ e v := by
  fun_induction known e with
  | case1 _ _ body ih => intro ρ v; rw [let_value Derives.zero_iff, let_value Derives.zero_iff, pick_iff (ρ := .cons .zero ρ) .here false _ rfl, ih]
  | case2 _ _ body ih => intro ρ v; rw [let_value Derives.one_iff, let_value Derives.one_iff, pick_iff (ρ := .cons .one ρ) .here true _ rfl, ih]
  | case3 _ _ _ e body _ _ ih1 ih2 => intro ρ v; simp only [Derives.let_iff, ih1, ih2]
  | case4 _ _ c e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case5 _ _ l r ih1 ih2 => intro ρ v; rw [Derives.choice_iff, Derives.choice_iff, ih1, ih2]
  | case6 => exact .rfl

/-! ## The query with its cases -/

/-- **The cases of one alternative**: the alternative itself if it matches on no unknown. The unknowns are taken one after the other, from the outside. So one that matters only in a branch has cases only there, and a name that is used only in a branch is
looked into when that branch is chosen. A branch may have a choice, whose alternatives are cases too. `fuel` bounds how many unknowns are taken. -/
def cases {Γ : Ctx} {a : Ty} : Nat → Tm Γ a → List (Tm Γ a)
  | 0, b => [b]
  | fuel + 1, b => (ways (known b)).flatMap fun c => if tossed c then (ways (coin c)).flatMap (cases fuel) else [c]

theorem cases_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} : ∀ (fuel : Nat) (b : Tm Γ a), (∃ c ∈ cases fuel b, Derives ρ c v) ↔ Derives ρ b v
  | 0, b => by simp [cases]
  | fuel + 1, b => by
    rw [← known_iff b, M178Ways.derives_iff (known b)]
    have one (c : Tm Γ a) : (∃ d ∈ (if tossed c then (ways (coin c)).flatMap (cases fuel) else [c]), Derives ρ d v) ↔ Derives ρ c v := by
      split
      · rw [← coin_iff c, M178Ways.derives_iff (coin c)]
        constructor
        · rintro ⟨d, hd, h⟩
          obtain ⟨c', hc, hd⟩ := List.mem_flatMap.mp hd
          exact ⟨c', hc, (cases_iff fuel c').mp ⟨d, hd, h⟩⟩
        · rintro ⟨c', hc, h⟩
          obtain ⟨d, hd, h⟩ := (cases_iff fuel c').mpr h
          exact ⟨d, List.mem_flatMap.mpr ⟨c', hc, hd⟩, h⟩
      · simp
    constructor
    · rintro ⟨d, hd, h⟩
      obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
      exact ⟨c, hc, (one c).mp ⟨d, hd, h⟩⟩
    · rintro ⟨c, hc, h⟩
      obtain ⟨d, hd, h⟩ := (one c).mpr h
      exact ⟨d, List.mem_flatMap.mpr ⟨c, hc, hd⟩, h⟩

/-- Each unknown that is taken gives one more alternative at least, and the command searches eight (`M178Find.maxWays`). So more wouldn't help. -/
def most : Nat := 8

/-- **The query written out once for each alternative and each of its cases**, and in each one what the names have in front that it needs (step M211). -/
def split {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := match ((ways e).flatMap (cases most)).map front with
  | [] => e
  | b :: bs => gather b bs

theorem gather_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} : ∀ (bs : List (Tm Γ a)) (b : Tm Γ a), Derives ρ (gather b bs) v ↔ ∃ c ∈ b :: bs, Derives ρ c v
  | [], b => by simp [gather]
  | c :: cs, b => by rw [show gather b (c :: cs) = .choice b (gather c cs) from rfl, Derives.choice_iff, gather_iff cs c]; simp only [List.mem_cons, exists_eq_or_imp]

/-- **The same total values**, in the same environment: both directions. -/
theorem split_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (split e) v ↔ Derives ρ e v := by
  have h : (∃ c ∈ ((ways e).flatMap (cases most)).map front, Derives ρ c v) ↔ Derives ρ e v := by
    rw [M178Ways.derives_iff e]
    constructor
    · rintro ⟨_, hc, h⟩
      obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hm
      exact ⟨b, hb, (cases_iff most b).mp ⟨c, hc, (front_iff _ hv).mp h⟩⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨c, hc, h⟩ := (cases_iff most b).mpr h
      exact ⟨_, List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨b, hb, hc⟩, rfl⟩, (front_iff _ hv).mpr h⟩
  unfold split
  split
  · rfl
  · rename_i b bs hb
    rw [gather_iff, ← hb]
    exact h

theorem same_split {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Same ρ e (split e) := fun _ hv => split_iff e hv

/-! ## A changed input -/

section Change

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {i : Nat} {side : M98Source.Side}

/-- **A number of the input has a result with the cases exactly where it has one in the query as it was written.** -/
theorem works_split {m : Nat} : M167Repair.Works ρ (split e) i side m ↔ M167Repair.Works ρ e i side m :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun hv => split_iff e hv

/-- **What is said of a changed input**: what is excluded and the number that is enough, by the alternatives of the split query, and that a number has a result there exactly where the query has one. -/
def Means (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : M98Source.Side) (s : Parts) : Prop :=
  s.Means ρ (split e) i side ∧ ∀ m, M167Repair.Works ρ (split e) i side m ↔ M167Repair.Works ρ e i side m

/-- From the reading of the request, and evidence for the split query. -/
theorem split_reading {ns : M50Numbers.Nums Γ} {input : NegTable.Inp Γ} {ask : M33First.Ask .nat} {v : Option Nat} (h : NegFind.Reading input ask ns v) {fs : List (Option M167Repair.Found)}
    {plan : Option M180Nearest.Plan} {s : Parts} (hs : parts? ns (split e) i side fs plan = .ok s) : Means (NegTable.Inp.env input) e i side s :=
  ⟨parts_reading h hs, fun _ => works_split⟩

/-- **Asked again with the number that is enough, the query as it was written has a result**, whatever is still open. -/
theorem again {s : Parts} (h : Means ρ e i side s) {n w : Nat} (hp : s.plan = some (n, w)) : M33First.Yes (M157Reached.put ρ i n) e .any :=
  ((h.2 n).mp (M198Gaps.enough_works h.1 hp).2).2

/-- **And the requested value**, where one was asked for. -/
theorem again_for {m : Nat} {s : Parts} (h : Means ρ (M188Fixed.pin m e) i side s) {n w : Nat} (hp : s.plan = some (n, w)) :
    M33First.Yes (M157Reached.put ρ i n) e (.value (.ofNat m) (Total.ofNat m)) :=
  (M188Fixed.works_pin.mp ((h.2 n).mp (M198Gaps.enough_works h.1 hp).2)).2

/-- **Without gaps the number is the nearest one of the query as it was written.** -/
theorem nearest {s : Parts} (h : Means ρ e i side s) (h0 : ¬ M167Repair.Works ρ e i side ((M148Short.inputs ρ).getD i 0))
    (hg : ∀ g ∈ s.gaps side ((M148Short.inputs ρ).getD i 0), g = none) : M198Gaps.Least ρ e i side (s.plan.map (·.1)) := by
  have := M198Gaps.no_gap h.1 (fun hw => h0 ((h.2 _).mp hw)) hg
  cases hp : s.plan.map (·.1) with
  | none => rw [hp] at this; exact fun m hm => this m ((h.2 m).mpr hm)
  | some n => rw [hp] at this; exact fun m hm => this m ((h.2 m).mpr hm)

end Change

end Cleap.Bridge.M219Split
