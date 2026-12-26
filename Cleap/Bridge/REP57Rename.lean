import Cleap.Bridge.REP57Normal

/-!
# Cleap.Bridge.REP57Rename: normal forms when the unknowns or the two bits change places (step REP57)

doc/TASK-LEAN-AFTER-754.md, "REP57"; doc/DESIGN.md D24, Q22. A renaming moves places, so the first place of a class can become
another one.

* `Ren Δ Δ'`: a renaming: each unknown goes to one of the same kind, and back, and the two bits of an unknown may change places.
  `Ren.pos`, `Ren.con`, `Ren.pat`: what it does with places, constraints and patterns.
* `sat_pull`, `fits_pat`: the constraints and the pattern follow the renaming of the inputs.
* **`normal_ren`**: the normal form of the renamed constraints is the renamed normal form, with the names chosen again.
* `commutes_iff`: without choosing again, exactly if each class still begins with its name. `commutes_all_iff`: for every
  list, exactly if the renaming keeps the order of the places.
* **`no_equivariant`**: no other choice of the names helps. No function that depends on the solutions alone, and gives a solved
  pattern for them, commutes with every renaming.
-/

namespace Cleap.REP57

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48

variable {Δ Δ' : List Kind}

/-- **A renaming of the unknowns**, which can also exchange the two bits of an unknown. -/
structure Ren (Δ Δ' : List Kind) where
  to : ∀ {κ : Kind}, Var Δ κ → Var Δ' κ
  back : ∀ {κ : Kind}, Var Δ' κ → Var Δ κ
  back_to : ∀ {κ : Kind} (x : Var Δ κ), back (to x) = x
  to_back : ∀ {κ : Kind} (y : Var Δ' κ), to (back y) = y
  flip : Var Δ .two → Bool

namespace Ren

variable (π : Ren Δ Δ')

def pos : Pos Δ → Pos Δ'
  | .bit x => .bit (π.to x)
  | .fst x => bif π.flip x then .snd (π.to x) else .fst (π.to x)
  | .snd x => bif π.flip x then .fst (π.to x) else .snd (π.to x)

def con : Con Δ → Con Δ'
  | .isNone x => .isNone (π.to x)
  | .isTwo x => .isTwo (π.to x)
  | .eq p q => .eq (π.pos p) (π.pos q)
  | .lit p b => .lit (π.pos p) b

/-- A value with its two bits exchanged, or not. -/
def turn : Bool → Two → Two
  | true, .two a b => .two b a
  | _, v => v

theorem turn_turn (f : Bool) (v : Two) : turn f (turn f v) = v := by cases f <;> cases v <;> rfl

/-- The inputs before the renaming. -/
def pull (ρ : Inputs Δ') : Inputs Δ := tabI fun {κ} => match κ with
  | .bit => fun x => ρ.get (π.to x)
  | .two => fun x => turn (π.flip x) (ρ.two (π.to x))

theorem pull_bit (ρ : Inputs Δ') (x : Var Δ .bit) : (π.pull ρ).get x = ρ.get (π.to x) := get_tabI _ x
theorem pull_two (ρ : Inputs Δ') (x : Var Δ .two) : (π.pull ρ).two x = turn (π.flip x) (ρ.two (π.to x)) := get_tabI _ x

theorem read_pull (ρ : Inputs Δ') (p : Pos Δ) : REP48.read (π.pull ρ) p = REP48.read ρ (π.pos p) := by
  cases p with
  | bit x => exact congrArg some (π.pull_bit ρ x)
  | fst x | snd x =>
    simp only [REP48.read, pull_two, pos]
    cases π.flip x <;> cases h : ρ.two (π.to x) <;> simp only [cond, turn, h]

/-- **A constraint holds before the renaming exactly if the renamed one holds after it.** -/
theorem sat_pull (ρ : Inputs Δ') (c : Con Δ) : sat (π.pull ρ) c = sat ρ (π.con c) := by
  cases c with
  | isNone x | isTwo x =>
    simp only [sat, con, pull_two]
    cases π.flip x <;> cases ρ.two (π.to x) <;> rfl
  | eq p q => simp only [sat, con, read_pull]
  | lit p b => simp only [sat, con, read_pull]

theorem all_pull (ρ : Inputs Δ') (cs : List (Con Δ)) : (cs.map π.con).all (sat ρ) = cs.all (sat (π.pull ρ)) := by
  rw [List.all_map]; exact congrArg (cs.all ·) (funext fun c => (π.sat_pull ρ c).symm)

/-- An entry with new names, and its two bits exchanged or not. -/
def entry (f : Bool) : {κ : Kind} → Entry Δ κ → Entry Δ' κ
  | _, .bit t => .bit (swapT π.pos t)
  | _, .open => .open
  | _, .none => .none
  | _, .two a b => bif f then .two (swapT π.pos b) (swapT π.pos a) else .two (swapT π.pos a) (swapT π.pos b)

/-- **The renamed pattern**: nothing but the places changes. -/
def pat (P : Pat Δ) : Pat Δ' := tab fun {κ} => match κ with
  | .bit => fun y => π.entry false (P.get (π.back y))
  | .two => fun y => π.entry (π.flip (π.back y)) (P.get (π.back y))

theorem pat_bit (P : Pat Δ) (x : Var Δ .bit) : (π.pat P).get (π.to x) = π.entry false (P.get x) :=
  (get_tab _ (π.to x)).trans (by simp only [π.back_to])
theorem pat_two (P : Pat Δ) (x : Var Δ .two) : (π.pat P).get (π.to x) = π.entry (π.flip x) (P.get x) :=
  (get_tab _ (π.to x)).trans (by simp only [π.back_to])

theorem at_pat (P : Pat Δ) (p : Pos Δ) : (π.pat P).at (π.pos p) = (P.at p).map (swapT π.pos) := by
  cases p with
  | bit x => simp only [pos, Row.at, pat_bit]; cases P.get x; rfl
  | fst x | snd x =>
    simp only [pos]
    cases hf : π.flip x <;> simp only [cond, Row.at, pat_two, hf] <;> cases P.get x <;> rfl

theorem pos_onto (q : Pos Δ') : ∃ p, π.pos p = q := by
  cases q with
  | bit y => exact ⟨.bit (π.back y), by simp only [pos, π.to_back]⟩
  | fst y => cases hf : π.flip (π.back y) with
    | false => exact ⟨.fst (π.back y), by simp only [pos, π.to_back, hf, cond]⟩
    | true => exact ⟨.snd (π.back y), by simp only [pos, π.to_back, hf, cond]⟩
  | snd y => cases hf : π.flip (π.back y) with
    | false => exact ⟨.snd (π.back y), by simp only [pos, π.to_back, hf, cond]⟩
    | true => exact ⟨.fst (π.back y), by simp only [pos, π.to_back, hf, cond]⟩

theorem pat_name {P : Pat Δ} {m : Pos Δ'} {q : Pos Δ} (h : (π.pat P).at (π.pos q) = some (.name m)) :
    ∃ p, P.at q = some (.name p) ∧ π.pos p = m := by
  rw [at_pat] at h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h
  cases t with
  | lit b => cases e
  | name p => cases e; exact ⟨p, ht, rfl⟩

theorem pat_solved {P : Pat Δ} (hP : Solved P) : Solved (π.pat P) := fun m q' h => by
  obtain ⟨q, rfl⟩ := π.pos_onto q'
  obtain ⟨p, hp, rfl⟩ := π.pat_name h
  rw [at_pat, hP p q hp]; rfl

theorem val_pull (ρ : Inputs Δ') (t : Term Δ) : (swapT π.pos t).val (envOf ρ) = t.val (envOf (π.pull ρ)) := by
  cases t with
  | lit b => rfl
  | name p => exact congrArg (·.getD false) (π.read_pull ρ p).symm

/-- **The renamed pattern fits exactly the inputs that the pattern fits before the renaming.** -/
theorem fits_pat (P : Pat Δ) (ρ : Inputs Δ') : Fits (π.pat P) ρ ↔ Fits P (π.pull ρ) := by
  have key : ∀ {κ : Kind} (x : Var Δ κ), ((π.pat P).get (π.to x)).Holds ρ (π.to x) ↔ (P.get x).Holds (π.pull ρ) x := by
    intro κ x
    unfold Entry.Holds
    cases κ with
    | bit =>
      rw [pat_bit, pull_bit]
      cases P.get x with
      | bit t => simp only [entry, Entry.val, val_pull]
    | two =>
      have hx : (π.pull ρ).get x = turn (π.flip x) (ρ.two (π.to x)) := π.pull_two ρ x
      rw [pat_two, hx]
      show ρ.two (π.to x) = _ ↔ _
      have hw : (envOf (π.pull ρ)).whole x = turn (π.flip x) (ρ.two (π.to x)) := π.pull_two ρ x
      cases P.get x with
      | «open» => simp only [entry, Entry.val, hw]; exact ⟨fun _ => trivial, fun _ => rfl⟩
      | none => simp only [entry, Entry.val]; cases π.flip x <;> cases ρ.two (π.to x) <;> simp only [turn, reduceCtorEq]
      | two a b =>
        cases π.flip x <;> cases ρ.two (π.to x) <;> simp only [entry, cond, Entry.val, val_pull, turn, reduceCtorEq,
            Two.two.injEq]
        exact And.comm
  exact ⟨fun h _ x => (key x).mp (h (π.to x)), fun h _ y => π.to_back y ▸ (key (π.back y)).mpr (h (π.back y))⟩

end Ren

/-! ## The normal form follows a renaming once the names are chosen again -/

/-- **Rename, then choose the names again.** -/
theorem normal_ren (π : Ren Δ Δ') (cs : List (Con Δ)) : normal (cs.map π.con) = (normal cs).map fun P => tidy (π.pat P) := by
  cases h : normal cs with
  | none => exact (normal_none_iff _).mpr fun ρ => (π.all_pull ρ cs).trans ((normal_none_iff cs).mp h _)
  | some P =>
    obtain ⟨hP, _, hf⟩ := normal_some h
    have hs := π.pat_solved hP
    refine normal_eq (tidy_solved _) (tidy_least _) fun ρ => ?_
    rw [π.all_pull, hf, tidy_fits hs, π.fits_pat]

/-- A normal form is a contradiction before a renaming exactly if it is after. -/
theorem none_ren (π : Ren Δ Δ') (cs : List (Con Δ)) : normal (cs.map π.con) = none ↔ normal cs = none := by
  rw [normal_ren]; exact Option.map_eq_none_iff

/-- **Without choosing again, the renamed normal form is right exactly if each class still begins with its name.** -/
theorem commutes_iff (π : Ren Δ Δ') {cs : List (Con Δ)} {P : Pat Δ} (h : normal cs = some P) :
    normal (cs.map π.con) = some (π.pat P) ↔ ∀ p q, P.at q = some (.name p) → (π.pos p).idx ≤ (π.pos q).idx := by
  have hs := π.pat_solved (normal_some h).1
  rw [normal_ren, h]
  constructor
  · intro e p q hq
    have hl : Least (π.pat P) := Option.some.inj e ▸ tidy_least (π.pat P)
    exact hl _ _ (by rw [π.at_pat, hq]; rfl)
  · intro hl
    refine congrArg some (tidy_same hs fun m q' hq => ?_)
    obtain ⟨q, rfl⟩ := π.pos_onto q'
    obtain ⟨p, hp, rfl⟩ := π.pat_name hq
    exact hl p q hp

/-- Inputs without `none`, from a bit for each place. -/
def fill (f : Pos Δ → Bool) : Inputs Δ := tabI fun {κ} => match κ with
  | .bit => fun x => f (.bit x)
  | .two => fun x => .two (f (.fst x)) (f (.snd x))

theorem read_fill (f : Pos Δ → Bool) (p : Pos Δ) : REP48.read (fill f) p = some (f p) := by
  cases p with
  | bit x => exact congrArg some (get_tabI _ x)
  | fst x | snd x =>
    have h : (fill f).two x = .two (f (.fst x)) (f (.snd x)) := get_tabI _ x
    simp only [REP48.read, h]

/-- The earlier of two places names the class of an equality between them. -/
theorem eq_name {p q : Pos Δ} (hpq : p.idx < q.idx) : ∃ P, normal [.eq p q] = some P ∧ P.at q = some (.name p) := by
  have hs : ∀ f : Pos Δ → Bool, f p = f q → ([Con.eq p q].all (sat (fill f))) = true := fun f hf => by
    simp only [List.all, sat, read_fill, hf, Bool.and_true]; cases f q <;> rfl
  cases h : normal [.eq p q] with
  | none => have := (normal_none_iff _).mp h (fill fun _ => true); rw [hs _ rfl] at this; cases this
  | some P =>
    refine ⟨P, rfl, ?_⟩
    obtain ⟨hP, hL, hf⟩ := normal_some h
    have eqs : ∀ ρ, Fits P ρ → ∃ v, REP48.read ρ p = some v ∧ REP48.read ρ q = some v := fun ρ hρ => by
      have := (hf ρ).mpr hρ
      simp only [List.all, sat, Bool.and_true] at this
      cases ha : REP48.read ρ p with
      | none => rw [ha] at this; cases this
      | some a => cases hb : REP48.read ρ q with
        | none => rw [ha, hb] at this; cases this
        | some b => rw [ha, hb] at this; exact ⟨a, rfl, congrArg some (eq_of_beq this).symm⟩
    obtain ⟨s, hsp⟩ := at_some hP (p := p) fun ρ hρ => (eqs ρ hρ).imp fun _ h => h.1
    obtain ⟨t, htq⟩ := at_some hP (p := q) fun ρ hρ => (eqs ρ hρ).imp fun _ h => h.2
    obtain rfl : s = t := class_eq hP hsp htq fun ρ hρ => by obtain ⟨v, h₁, h₂⟩ := eqs ρ hρ; rw [h₁, h₂]
    have get : ∀ f : Pos Δ → Bool, f p = f q → some (f p) = some (s.val (envOf (fill f))) := fun f hfq =>
      (read_fill f p).symm.trans (read_fits ((hf _).mp (hs f hfq)) hsp)
    cases s with
    | lit b =>
      have h₁ := get (fun _ => true) rfl
      have h₂ := get (fun _ => false) rfl
      exact Bool.noConfusion (Option.some.inj (h₁.trans h₂.symm))
    | name m =>
      have hm := get (fun r => decide (r = p) || decide (r = q)) (by simp only [decide_true, Bool.true_or, Bool.or_true])
      have hm : some _ = some ((REP48.read (fill _) m).getD false) := hm
      rw [read_fill, Option.getD_some, decide_eq_true rfl, Bool.true_or] at hm
      rcases Bool.or_eq_true_iff.mp (Option.some.inj hm).symm with e | e
      · rw [htq, of_decide_eq_true e]
      · rw [of_decide_eq_true e] at hsp
        exact absurd (hL q p hsp) (Nat.not_le_of_lt hpq)

/-- A renaming that keeps the order of the places commutes. -/
theorem commutes_mono (π : Ren Δ Δ') (hπ : ∀ p q, p.idx ≤ q.idx → (π.pos p).idx ≤ (π.pos q).idx) (cs : List (Con Δ)) :
    normal (cs.map π.con) = (normal cs).map π.pat := by
  cases h : normal cs with
  | none => exact (none_ren π cs).mpr h
  | some P => exact (commutes_iff π h).mpr fun p q hq => hπ p q ((normal_some h).2.1 p q hq)

/-- **And no other renaming does**: two places that change their order give a list that fails. -/
theorem commutes_all_iff (π : Ren Δ Δ') : (∀ cs : List (Con Δ), normal (cs.map π.con) = (normal cs).map π.pat)
    ↔ ∀ p q : Pos Δ, p.idx ≤ q.idx → (π.pos p).idx ≤ (π.pos q).idx := by
  refine ⟨fun h p q hpq => ?_, fun hπ cs => commutes_mono π hπ cs⟩
  rcases Nat.lt_or_eq_of_le hpq with hlt | he
  · obtain ⟨P, hn, hq⟩ := eq_name hlt
    exact (commutes_iff π hn).mp ((h _).trans (by rw [hn]; rfl)) p q hq
  · rw [idx_inj he]; exact Nat.le_refl _

/-! ## No choice of the names commutes with every renaming -/

/-- One unknown, whose two bits change places. -/
def exchange : Ren [.two] [.two] := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun _ => true⟩

/-- Its two bits are equal. -/
def twins : List (Con [.two]) := [.eq (.fst .here) (.snd .here)]

theorem twins_same (ρ : Inputs [.two]) : (twins.map exchange.con).all (sat ρ) = twins.all (sat ρ) := by
  match ρ with
  | .cons .none .nil => rfl
  | .cons (.two a b) .nil => cases a <;> cases b <;> rfl

/-- **The failure is not one of the order.** Take any function that gives lists with the same solutions the same result, and for
a list that something satisfies a solved pattern with its solutions. It doesn't commute with every renaming: both bits of `twins`
are one class, its name is one of the two, and the exchange moves it although the solutions stay. -/
theorem no_equivariant (nf : List (Con [.two]) → Option (Pat [.two]))
    (same : ∀ cs cs', (∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ)) → nf cs = nf cs')
    (right : ∀ cs, (∃ ρ, cs.all (sat ρ) = true) → ∃ P, nf cs = some P ∧ Solved P ∧ ∀ ρ, cs.all (sat ρ) = true ↔ Fits P ρ) :
    nf (twins.map exchange.con) ≠ (nf twins).map exchange.pat := by
  intro e
  obtain ⟨P, hn, hP, hf⟩ := right twins ⟨.cons (.two true true) .nil, rfl⟩
  rw [same _ _ twins_same, hn] at e
  have hs : P = exchange.pat P := Option.some.inj e
  have eqs : ∀ ρ, Fits P ρ → ∃ v, REP48.read ρ (.fst .here) = some v ∧ REP48.read ρ (.snd .here) = some v := fun ρ hρ => by
    have := (hf ρ).mpr hρ
    match ρ with
    | .cons .none .nil => cases this
    | .cons (.two a b) .nil => cases a <;> cases b <;> first | (cases this; done) | exact ⟨_, rfl, rfl⟩
  obtain ⟨s, hs₁⟩ := at_some hP (p := .fst .here) fun ρ hρ => (eqs ρ hρ).imp fun _ h => h.1
  obtain ⟨t, ht₁⟩ := at_some hP (p := .snd .here) fun ρ hρ => (eqs ρ hρ).imp fun _ h => h.2
  have hst : s = t := class_eq hP hs₁ ht₁ fun ρ hρ => by obtain ⟨v, h₁, h₂⟩ := eqs ρ hρ; rw [h₁, h₂]
  subst hst
  -- The exchange gives the first bit the term of the second one, renamed.
  have hx : P.at (.fst .here) = some (swapT exchange.pos s) := by
    have := exchange.at_pat P (.snd .here)
    rw [← hs, ht₁] at this; exact this
  rw [hs₁] at hx
  cases s with
  | name p => match p with
    | .fst .here | .snd .here => cases hx
  | lit b =>
    have : ∀ v, Fits P (.cons (.two v v) .nil) := fun v => (hf _).mp (by cases v <;> rfl)
    have h₂ := read_fits (this true) hs₁
    have h₃ := read_fits (this false) hs₁
    cases b
    · cases h₂
    · cases h₃

end Cleap.REP57
