import Cleap.Bridge.M98Source

/-!
# Cleap.Bridge.M122Source: rows traced back to a term with more guards (step M122, an experiment)

doc/TASK-LEAN-AFTER-976.md M122; doc/reports/REPORT-M122.md. Some guards of a term are left out. The others move up, and so do their rows, and an equation has two rows where an inequality has one. Which row of
the shorter term is which row of the original?

* `drop`: the term with the kept guards, in their order. `places`: for each of them its number in the original. `ahead`: the way there, and nothing for a guard that is left out.
* `tagged`: the rows of a request, each with its origin (step M98), about every value or about one.
* `tagged_drop`: **the rows of the shorter term are the kept rows of the original, in their order**, once each origin is traced back. The two sides of an equation keep their order. The equation of the value
  is a premise of its own: it is kept or left out by a flag.
* `rowPlaces`: the number in the original of each row. `lookup`, `rowPlaces_rises`, `rowPlaces_all`: the same coefficients and constant are found there, the order is the same, and every kept row is met.
* `tagged_rows`, `find_place`: these are the rows that a request is checked against, and step M23's check reads the same row at the new number.
* `Clear`: what `drop` needs. **A private number that is bound after the guards can move to the front when all guards are left out**, and then all unknowns have other numbers.

This is about rows and where they come from. No derivation is moved here, and nothing is shown to a user. No rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env)

namespace Cleap.Bridge.M122Source

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx afterLead)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M98Source

/-! ## Members of a list that are kept by number -/

/-- The members whose number is kept, where the first has the number `g`. -/
def keepFrom {α : Type} (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | g, a :: as => if keep g then a :: keepFrom keep (g + 1) as else keepFrom keep (g + 1) as

/-- The numbers that are kept, from `g` on, among `n`. -/
def placesFrom (keep : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | g, n + 1 => if keep g then g :: placesFrom keep (g + 1) n else placesFrom keep (g + 1) n

/-- How many are kept before number `g`. -/
def before (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | g + 1 => before keep g + (if keep g then 1 else 0)

/-- **Where a member goes.** One that is left out has no place. -/
def ahead (keep : Nat → Bool) (g : Nat) : Option Nat := if keep g then some (before keep g) else none

section Lists

variable {keep : Nat → Bool}

theorem mem_placesFrom {x : Nat} : ∀ {n g : Nat}, x ∈ placesFrom keep g n ↔ g ≤ x ∧ x < g + n ∧ keep x = true
  | 0, g => ⟨nofun, fun ⟨h1, h2, _⟩ => absurd h2 (by omega)⟩
  | n + 1, g => by
    unfold placesFrom
    split
    · rename_i hk
      rw [List.mem_cons, mem_placesFrom]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.le_refl _, by omega, hk⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact .inl h.symm
        · exact .inr ⟨h, by omega, h3⟩
    · rename_i hk
      rw [mem_placesFrom]
      constructor
      · exact fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact absurd (h ▸ h3) hk
        · exact ⟨h, by omega, h3⟩

/-- The order stays, and no number is there twice. -/
theorem placesFrom_rises : ∀ {n g : Nat}, (placesFrom keep g n).Pairwise (· < ·)
  | 0, _ => .nil
  | n + 1, g => by
    unfold placesFrom
    split
    · exact .cons (fun x hx => (mem_placesFrom.mp hx).1) placesFrom_rises
    · exact placesFrom_rises

theorem places_at : ∀ {n g i : Nat}, i < n → keep (g + i) = true → before keep g ≤ before keep (g + i) ∧ (placesFrom keep g n)[before keep (g + i) - before keep g]? = some (g + i)
  | n + 1, g, 0, _, hk => by
    rw [Nat.add_zero] at hk ⊢
    unfold placesFrom
    rw [Nat.sub_self, ite_eq_left hk]
    exact ⟨Nat.le_refl _, rfl⟩
  | n + 1, g, i + 1, hi, hk => by
    have e : g + (i + 1) = g + 1 + i := by omega
    rw [e] at hk ⊢
    obtain ⟨h1, h2⟩ := places_at (n := n) (g := g + 1) (i := i) (by omega) hk
    have hb : before keep (g + 1) = before keep g + (if keep g then 1 else 0) := rfl
    unfold placesFrom
    split
    · rename_i hg
      rw [ite_eq_left hg] at hb
      refine ⟨by omega, ?_⟩
      have : before keep (g + 1 + i) - before keep g = (before keep (g + 1 + i) - before keep (g + 1)) + 1 := by omega
      rw [this]; exact h2
    · rename_i hg
      have hb : before keep (g + 1) = before keep g := hb.trans (by rw [ite_eq_right hg]; rfl)
      exact ⟨by omega, by rw [← hb]; exact h2⟩

/-- **There and back**: the place of a kept member traces back to it. -/
theorem ahead_back {n g j : Nat} (hg : g < n) (h : ahead keep g = some j) : (placesFrom keep 0 n)[j]? = some g := by
  unfold ahead at h
  split at h
  · rename_i hk
    cases h
    have := (places_at (keep := keep) (n := n) (g := 0) (i := g) hg (by rw [Nat.zero_add]; exact hk)).2
    rw [Nat.zero_add] at this
    exact this
  · cases h

theorem keepFrom_at {α : Type} : ∀ {as : List α} {g j : Nat}, (keepFrom keep g as)[j]? = (placesFrom keep g as.length)[j]?.bind fun x => as[x - g]?
  | [], _, _ => rfl
  | a :: as, g, j => by
    have hs : ∀ j : Nat, ((placesFrom keep (g + 1) as.length)[j]?.bind fun x => (a :: as)[x - g]?) = (placesFrom keep (g + 1) as.length)[j]?.bind fun x => as[x - (g + 1)]? := fun j => by
      cases hx : (placesFrom keep (g + 1) as.length)[j]? with
      | none => rfl
      | some x =>
        have := (mem_placesFrom.mp (List.mem_of_getElem? hx)).1
        show (a :: as)[x - g]? = as[x - (g + 1)]?
        rw [show x - g = (x - (g + 1)) + 1 by omega, List.getElem?_cons_succ]
    show (if keep g then a :: keepFrom keep (g + 1) as else keepFrom keep (g + 1) as)[j]? =
      (if keep g then g :: placesFrom keep (g + 1) as.length else placesFrom keep (g + 1) as.length)[j]?.bind fun x => (a :: as)[x - g]?
    by_cases hk : keep g = true
    · rw [ite_eq_left hk, ite_eq_left hk]
      cases j with
      | zero => show some a = (a :: as)[g - g]?; rw [Nat.sub_self]; rfl
      | succ j => rw [List.getElem?_cons_succ, List.getElem?_cons_succ, hs]; exact keepFrom_at
    · rw [ite_eq_right hk, ite_eq_right hk, hs]; exact keepFrom_at

/-- Nothing passes. (Core's `List.filter_eq_nil_iff` uses the axiom of choice.) -/
theorem filter_none {α : Type} {p : α → Bool} : ∀ {as : List α}, (∀ a ∈ as, p a = false) → as.filter p = []
  | [], _ => rfl
  | a :: as, h => by
    rw [List.filter_cons, h a (.head _), ite_eq_right Bool.false_ne_true]
    exact filter_none fun b hb => h b (.tail _ hb)

/-- A filter keeps by number too. -/
theorem filter_keepFrom {α : Type} {p : α → Bool} : ∀ {as : List α} {g : Nat}, (∀ i, i < as.length → keep (g + i) = as[i]?.any p) → as.filter p = keepFrom keep g as
  | [], _, _ => rfl
  | a :: as, g, h => by
    have h0 : keep g = p a := h 0 (Nat.succ_pos _)
    have ih := filter_keepFrom (as := as) (g := g + 1) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [Nat.add_comm i 1, ← Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ] at this
    unfold keepFrom
    rw [h0, List.filter_cons, ih]

end Lists

/-! ## The term with fewer guards -/

/-- The leading guards from number `g` on, without those that aren't kept. -/
def dropFrom (keep : Nat → Bool) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Tm Δ c
  | g, _, _, .guard (.atom rel ts k) e => if keep g then .guard (.atom rel ts k) (dropFrom keep (g + 1) e) else dropFrom keep (g + 1) e
  | _, _, _, e => e

/-- **The term with the kept guards.** Its private unknowns and what stands after the guards stay. -/
def drop (keep : Nat → Bool) : {Δ : Ctx} → {c : Ty} → Tm Δ c → Tm Δ c
  | _, _, .let_ (a := .nat) .free body => .let_ .free (drop keep body)
  | _, _, e => dropFrom keep 0 e

/-- How many leading guards there are, after the private numbers. -/
def guardCount : {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat
  | _, _, .let_ (a := .nat) .free body => guardCount body
  | _, _, e => (leadAtoms e).length

/-- For each guard of the shorter term its number in the original. -/
def places (keep : Nat → Bool) {Δ : Ctx} {c : Ty} (e : Tm Δ c) : List Nat := placesFrom keep 0 (guardCount e)

/-- **No private number moves to the front.** That can happen where one is bound right after the guards and none of them is kept (`clear_of_kept`, `clear_of_after`). -/
def Clear (keep : Nat → Bool) : {Δ : Ctx} → {c : Ty} → Tm Δ c → Prop
  | _, _, .let_ (a := .nat) .free body => Clear keep body
  | _, _, e => ∀ body, dropFrom keep 0 e = .let_ (a := .nat) .free body → False

/-- What stands after the guards. -/
def after : {Δ : Ctx} → {c : Ty} → Tm Δ c → Σ Δ : Ctx, Tm Δ c
  | _, _, .let_ (a := .nat) .free body => after body
  | Δ, _, e => ⟨Δ, afterLead e⟩

section Terms

variable {keep : Nat → Bool}

theorem dropFrom_atoms {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : leadAtoms (dropFrom keep g e) = keepFrom keep g (leadAtoms e) := by
  fun_induction dropFrom keep g e with
  | case1 g Δ c rel ts k e hk ih =>
    show _ :: leadAtoms (dropFrom keep (g + 1) e) = if keep g then _ :: keepFrom keep (g + 1) (leadAtoms e) else keepFrom keep (g + 1) (leadAtoms e)
    rw [ih, ite_eq_left hk]
  | case2 g Δ c rel ts k e hk ih =>
    show leadAtoms (dropFrom keep (g + 1) e) = if keep g then _ :: keepFrom keep (g + 1) (leadAtoms e) else keepFrom keep (g + 1) (leadAtoms e)
    rw [ih, ite_eq_right hk]
  | case3 g Δ c e hne =>
    have : leadAtoms e = [] := by
      unfold leadAtoms
      split
      · exact (hne _ _ _ _ rfl).elim
      · rfl
    rw [this]; rfl

theorem dropFrom_after {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : afterLead (dropFrom keep g e) = afterLead e := by
  fun_induction dropFrom keep g e with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih
  | case2 _ _ _ _ _ _ _ _ ih => exact ih
  | case3 => rfl

/-- A private number at the front comes from after the guards, and then none was kept. -/
theorem dropFrom_front {g : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {body : Tm (.nat :: Δ) c} (h : dropFrom keep g e = .let_ .free body) :
    afterLead e = .let_ .free body ∧ ∀ i, i < (leadAtoms e).length → keep (g + i) = false := by
  fun_induction dropFrom keep g e with
  | case1 => cases h
  | case2 g Δ c rel ts k e hk ih =>
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨h1, fun i hi => ?_⟩
    cases i with
    | zero => exact Bool.eq_false_iff.mpr hk
    | succ i =>
      have := h2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this
  | case3 g Δ c e hne =>
    have : leadAtoms e = [] := by
      unfold leadAtoms
      split
      · exact (hne _ _ _ _ rfl).elim
      · rfl
    rw [this]
    subst h
    exact ⟨rfl, nofun⟩

/-- One kept guard is enough. -/
theorem clear_of_kept {Δ : Ctx} {c : Ty} {e : Tm Δ c} {g : Nat} (hg : g < guardCount e) (hk : keep g = true) : Clear keep e := by
  fun_induction guardCount e with
  | case1 _ _ _ ih => exact ih hg
  | case2 _ _ e hne =>
    unfold Clear
    split
    · exact (hne _ rfl).elim
    · intro body h
      have := (dropFrom_front h).2 g hg
      rw [Nat.zero_add, hk] at this
      cases this

/-- Or that something else stands after the guards. -/
theorem clear_of_after {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : ∀ body, (after e).2 = .let_ (a := .nat) .free body → False) : Clear keep e := by
  fun_induction after e with
  | case1 _ _ _ ih => exact ih h
  | case2 _ _ e hne =>
    unfold Clear
    split
    · exact (hne _ rfl).elim
    · exact fun body hb => h body (dropFrom_front hb).1

/-- Where the term is clear, both systems have the same unknowns, and the shorter one's rows are those of the kept guards. -/
theorem drop_system {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (hc : Clear keep e) : (system pub n (drop keep e)).1 = (system pub n e).1 := by
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih hc
  | case2 n _ _ e hne =>
    unfold Clear at hc
    unfold drop
    split at hc
    · exact (hne _ rfl).elim
    · unfold system
      split
      · rename_i h; exact (hc _ h).elim
      · rfl

theorem drop_equation {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (hc : Clear keep e) : equation pub n (drop keep e) = equation pub n e := by
  fun_induction equation pub n e with
  | case1 _ _ _ _ ih => exact ih hc
  | case2 n _ _ e hne =>
    unfold Clear at hc
    unfold drop
    split at hc
    · exact (hne _ rfl).elim
    · unfold equation
      split
      · rename_i h; exact (hc _ h).elim
      · rw [dropFrom_after]

end Terms

/-! ## Rows with their origins -/

/-- A constraint without its guard's number, as step M23 reads it. The number changes when guards are left out. -/
def bare (c : Con) : Row := (c.cs, c.k)

/-- The rows of the guards, with their origins. -/
def guardRows (pub : Nat → Int) (n : Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c) : List (Origin × Row) := (guardOrigins e).zip ((system pub n e).2.map bare)

/-- The rows of the value's equation, with theirs. -/
def valueRows {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (v : Val c) : List (Origin × Row) := [Origin.result .atMost, .result .atLeast].zip ((valueCons ρ e v).map bare)

/-- **The rows of a request**: about every value, or about the one that is given. -/
def tagged {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Val c) → List (Origin × Row)
  | none => guardRows (numIx ρ) 0 e
  | some v => guardRows (numIx ρ) 0 e ++ valueRows ρ e v

/-- The original of an origin. A guard that isn't in the list has none. -/
def back (ps : List Nat) : Origin → Option Origin
  | .guard j s => ps[j]?.map (.guard · s)
  | .result s => some (.result s)

/-- The origins that are kept. The value's equation has a flag of its own. -/
def kept (keep : Nat → Bool) (value : Bool) : Origin → Bool
  | .guard g _ => keep g
  | .result _ => value

section Rows

variable {keep : Nat → Bool}

theorem atomRows_drop {Δ : Ctx} {n : Nat} {pub : Nat → Int} {value : Bool} {ps : List Nat} : ∀ {as : List (Atom Δ)} {g j b b' : Nat}, (∀ i, ps[j + i]? = (placesFrom keep g as.length)[i]?) →
    ((atomOrigins j (keepFrom keep g as)).zip ((atomsCons n pub b' (keepFrom keep g as)).map bare)).map (fun t => (back ps t.1, t.2)) =
      (((atomOrigins g as).zip ((atomsCons n pub b as).map bare)).filter fun t => kept keep value t.1).map fun t => (some t.1, t.2)
  | [], _, _, _, _, _ => rfl
  | a :: as, g, j, b, b', h => by
    have hz : ∀ (g b b' : Nat), ((sides a.rel).map (Origin.guard g)).zip ((atomCons n pub b a).map bare) = ((sides a.rel).map (Origin.guard g)).zip ((atomCons n pub b' a).map bare) := by
      intro g b b'; unfold atomCons; cases a.rel <;> rfl
    have hl : ∀ (g b : Nat), ((sides a.rel).map (Origin.guard g)).length = ((atomCons n pub b a).map bare).length := by
      intro g b; rw [List.length_map, List.length_map, atomCons_sides, List.length_map]
    have h : ∀ i, ps[j + i]? = (if keep g then g :: placesFrom keep (g + 1) as.length else placesFrom keep (g + 1) as.length)[i]? := h
    unfold keepFrom
    have hr : (atomOrigins g (a :: as)).zip ((atomsCons n pub b (a :: as)).map bare) =
        ((sides a.rel).map (Origin.guard g)).zip ((atomCons n pub b a).map bare) ++ (atomOrigins (g + 1) as).zip ((atomsCons n pub (b + 1) as).map bare) := by
      show ((sides a.rel).map _ ++ _).zip ((atomCons n pub b a ++ _).map bare) = _
      rw [List.map_append, List.zip_append (hl g b)]
    rw [hr, List.filter_append, List.map_append]
    by_cases hk : keep g = true
    · rw [ite_eq_left hk] at h ⊢
      have hn : (atomOrigins j (a :: keepFrom keep (g + 1) as)).zip ((atomsCons n pub b' (a :: keepFrom keep (g + 1) as)).map bare) =
          ((sides a.rel).map (Origin.guard j)).zip ((atomCons n pub b' a).map bare) ++ (atomOrigins (j + 1) (keepFrom keep (g + 1) as)).zip ((atomsCons n pub (b' + 1) (keepFrom keep (g + 1) as)).map bare) := by
        show ((sides a.rel).map _ ++ _).zip ((atomCons n pub b' a ++ _).map bare) = _
        rw [List.map_append, List.zip_append (hl j b')]
      rw [hn, List.map_append, atomRows_drop (as := as) (g := g + 1) (j := j + 1) (b := b + 1) (b' := b' + 1) (value := value) fun i => by
        have := h (i + 1); rwa [List.getElem?_cons_succ, Nat.add_comm i 1, ← Nat.add_assoc] at this]
      refine congrArg (· ++ _) ?_
      have h0 : ps[j]? = some g := h 0
      rw [hz j b' b]
      unfold atomCons sides
      cases a.rel <;> simp [back, kept, h0, hk]
    · rw [ite_eq_right hk] at h ⊢
      rw [atomRows_drop (as := as) (g := g + 1) (j := j) (b := b + 1) (b' := b') (value := value) h]
      have : (((sides a.rel).map (Origin.guard g)).zip ((atomCons n pub b a).map bare)).filter (fun t => kept keep value t.1) = [] := by
        unfold atomCons sides
        cases a.rel <;> simp [kept, hk]
      rw [this]; rfl

theorem origins_flat {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : ∀ body, e = .let_ (a := .nat) .free body → False) : guardOrigins e = atomOrigins 0 (leadAtoms e) := by
  unfold guardOrigins
  split
  · exact (h _ rfl).elim
  · rfl

theorem system_flat {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : ∀ body, e = .let_ (a := .nat) .free body → False) : system pub n e = (n, atomsCons n pub 1 (leadAtoms e)) := by
  unfold system
  split
  · exact (h _ rfl).elim
  · rfl

theorem guardRows_drop {pub : Nat → Int} {value : Bool} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (hc : Clear keep e) :
    (guardRows pub n (drop keep e)).map (fun t => (back (places keep e) t.1, t.2)) = ((guardRows pub n e).filter fun t => kept keep value t.1).map fun t => (some t.1, t.2) := by
  unfold guardRows
  fun_induction system pub n e with
  | case1 _ _ _ _ ih => exact ih hc
  | case2 n _ _ e hne =>
    unfold Clear at hc
    unfold drop places guardCount
    split at hc
    · exact (hne _ rfl).elim
    · rw [origins_flat hne, origins_flat hc, system_flat hc, dropFrom_atoms]
      exact atomRows_drop fun i => by rw [Nat.zero_add]

variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c}

theorem valueRows_drop (hc : Clear keep e) : valueRows ρ (drop keep e) v = valueRows ρ e v := by
  unfold valueRows; rw [valueCons_eq, valueCons_eq, drop_equation hc]

theorem mem_zip_result {rs : List Row} : ∀ t ∈ [Origin.result .atMost, .result .atLeast].zip rs, ∃ s, t.1 = .result s := by
  intro t ht
  have := (List.of_mem_zip (a := t.1) (b := t.2) ht).1
  rcases List.mem_cons.mp this with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, List.mem_singleton.mp h⟩

/-- **The rows of the shorter term are the kept rows of the original, in their order**, with the same coefficients and constants. For a request about one value the equation of the value is kept. -/
theorem tagged_drop (hc : Clear keep e) (v? : Option (Val c)) :
    (tagged ρ (drop keep e) v?).map (fun t => (back (places keep e) t.1, t.2)) = ((tagged ρ e v?).filter fun t => kept keep true t.1).map fun t => (some t.1, t.2) := by
  cases v? with
  | none => exact guardRows_drop hc
  | some v =>
    show List.map _ (_ ++ _) = List.map _ (List.filter _ (_ ++ _))
    rw [List.map_append, List.filter_append, List.map_append, guardRows_drop hc (value := true), valueRows_drop hc]
    refine congrArg (_ ++ ·) ?_
    have hk : (valueRows ρ e v).filter (fun t => kept keep true t.1) = valueRows ρ e v := List.filter_eq_self.mpr fun t ht => by
      obtain ⟨s, hs⟩ := mem_zip_result t ht; rw [hs]; rfl
    rw [hk]
    exact List.map_congr_left fun t ht => by obtain ⟨s, hs⟩ := mem_zip_result t ht; rw [hs]; rfl

/-- **The value's equation as a premise of its own**: a request about every value for the shorter term has the kept rows of the request about one, without the two of the equation. -/
theorem tagged_drop_value (hc : Clear keep e) :
    (tagged ρ (drop keep e) none).map (fun t => (back (places keep e) t.1, t.2)) = ((tagged ρ e (some v)).filter fun t => kept keep false t.1).map fun t => (some t.1, t.2) := by
  show _ = List.map _ (List.filter _ (_ ++ _))
  have hk : (valueRows ρ e v).filter (fun t => kept keep false t.1) = [] := filter_none fun t ht => by
    obtain ⟨s, hs⟩ := mem_zip_result t ht; rw [hs]; rfl
  rw [List.filter_append, hk, List.append_nil]
  exact guardRows_drop hc

/-! ## The number of each row -/

/-- **For each row of the shorter term its number in the original.** It is read from the original alone. -/
def rowPlaces (keep : Nat → Bool) (value : Bool) (ts : List (Origin × Row)) : List Nat := placesFrom (fun i => ts[i]?.any fun t => kept keep value t.1) 0 ts.length

/-- The order stays, and no row is met twice. -/
theorem rowPlaces_rises {value : Bool} {ts : List (Origin × Row)} : (rowPlaces keep value ts).Pairwise (· < ·) := placesFrom_rises

/-- **Exactly the kept rows are met.** -/
theorem rowPlaces_all {value : Bool} {ts : List (Origin × Row)} {i : Nat} : i ∈ rowPlaces keep value ts ↔ ∃ t, ts[i]? = some t ∧ kept keep value t.1 = true := by
  unfold rowPlaces
  rw [mem_placesFrom, Option.any_eq_true]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨t, h, hk⟩
    exact ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp h).1, t, h, hk⟩

/-- Rows that are the kept ones, with traced origins, are found at `rowPlaces`. -/
theorem lookup_of {value : Bool} {ps : List Nat} {ts us : List (Origin × Row)} (h : us.map (fun t => (back ps t.1, t.2)) = (ts.filter fun t => kept keep value t.1).map fun t => (some t.1, t.2)) (j : Nat) :
    us[j]?.map (fun t => (back ps t.1, t.2)) = ((rowPlaces keep value ts)[j]?.bind (ts[·]?)).map fun t => (some t.1, t.2) := by
  rw [← List.getElem?_map, h, List.getElem?_map, filter_keepFrom (keep := fun i => ts[i]?.any fun t => kept keep value t.1) (g := 0) fun i _ => by rw [Nat.zero_add], keepFrom_at]
  rfl

/-- **Each row is found in the original**, at its number there, with the same coefficients and constant and with the origin that its own traces back to. Where the shorter term has no row, `rowPlaces` has no
number. -/
theorem lookup (hc : Clear keep e) (v? : Option (Val c)) (j : Nat) :
    (tagged ρ (drop keep e) v?)[j]?.map (fun t => (back (places keep e) t.1, t.2)) = ((rowPlaces keep true (tagged ρ e v?))[j]?.bind ((tagged ρ e v?)[·]?)).map fun t => (some t.1, t.2) :=
  lookup_of (tagged_drop hc v?) j

/-- The same where the value's equation is left out. -/
theorem lookup_value (hc : Clear keep e) (v : Val c) (j : Nat) :
    (tagged ρ (drop keep e) none)[j]?.map (fun t => (back (places keep e) t.1, t.2)) = ((rowPlaces keep false (tagged ρ e (some v)))[j]?.bind ((tagged ρ e (some v))[·]?)).map fun t => (some t.1, t.2) :=
  lookup_of (tagged_drop_value hc) j

/-! ## The command's own rows -/

/-- What a request is checked against: the number of unknowns and the rows (step M23). -/
def request {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Val c) → Nat × List Con
  | none => system (numIx ρ) 0 e
  | some v => valueSystem ρ e v

theorem guardRows_bare {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : (guardRows pub n e).map (·.2) = (system pub n e).2.map bare :=
  List.map_snd_zip (by rw [List.length_map, guardOrigins_length]; exact Nat.le_refl _)

/-- **`tagged` has the rows of the request**, all of them and in their order. -/
theorem tagged_rows (v? : Option (Val c)) : (tagged ρ e v?).map (·.2) = (request ρ e v?).2.map bare := by
  cases v? with
  | none => exact guardRows_bare
  | some v =>
    show List.map _ (_ ++ _) = List.map _ (_ ++ _)
    rw [List.map_append, List.map_append, guardRows_bare]
    refine congrArg (_ ++ ·) (List.map_snd_zip ?_)
    rw [valueCons_eq, List.length_map]
    unfold equationRows
    split
    · split
      · split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem request_drop (hc : Clear keep e) (v? : Option (Val c)) : (request ρ (drop keep e) v?).1 = (request ρ e v?).1 := by
  cases v? <;> exact drop_system hc

/-- What reading a row takes: it is there and has a coefficient for each unknown. -/
theorem find_row {n : Nat} {gs : List Con} {ls : List Line} {b i : Nat} {r : Row} : find n gs ls b (.row i) = .ok r ↔ gs[i]?.map bare = some r ∧ r.1.length = n := by
  unfold find
  simp only
  cases gs[i]? with
  | none => exact ⟨nofun, fun h => nomatch h.1⟩
  | some c =>
    show (if c.cs.length = n then Except.ok (bare c) else _) = _ ↔ some (bare c) = some r ∧ _
    split
    · rename_i hw
      exact ⟨fun h => by cases h; exact ⟨rfl, hw⟩, fun h => congrArg _ (Option.some.inj h.1)⟩
    · rename_i hw
      exact ⟨nofun, fun ⟨h1, h2⟩ => absurd (by cases Option.some.inj h1; exact h2) hw⟩

/-- **A derivation's row reads the same**: step M23's `find` gives for row `j` of the shorter request what it gives for its number in the original. (A refusal names the row by its number, so it isn't the same.) -/
theorem find_place {ls : List Line} {b i j : Nat} {r : Row} (hc : Clear keep e) (v? : Option (Val c)) (h : (rowPlaces keep true (tagged ρ e v?))[j]? = some i) :
    find (request ρ (drop keep e) v?).1 (request ρ (drop keep e) v?).2 ls b (.row j) = .ok r ↔ find (request ρ e v?).1 (request ρ e v?).2 ls b (.row i) = .ok r := by
  have hl := congrArg (Option.map Prod.snd) (lookup hc v? j (ρ := ρ))
  rw [h] at hl
  have hr : (request ρ (drop keep e) v?).2[j]?.map bare = (request ρ e v?).2[i]?.map bare := by
    rw [← List.getElem?_map, ← List.getElem?_map, ← tagged_rows, ← tagged_rows, List.getElem?_map, List.getElem?_map]
    rw [Option.map_map, Option.map_map] at hl
    exact hl
  rw [find_row, find_row, hr, request_drop hc]

end Rows

end Cleap.Bridge.M122Source
