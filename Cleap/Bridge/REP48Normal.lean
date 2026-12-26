import Cleap.Bridge.REP48Pattern

/-!
# Cleap.Bridge.REP48Normal: the pattern has exactly the solutions of the constraints, each once (step REP48)

doc/TASK-LEAN-AFTER-726.md, "REP48"; doc/DESIGN.md D24, Q22. For the normaliser of `REP48Pattern`:

* **`normalise_some`**: inputs satisfy the constraints exactly if some free assignment of the pattern gives them.
  **`normalise_none`**: a contradiction is returned exactly if no inputs satisfy them.
* **`inst_unique`**: two free assignments give the same inputs exactly if they agree on the names that occur and on the open
  unknowns.
* **`same_class`**: two places have the same term exactly if they have the same bit in every solution. So there is one name for
  each free class.
* **`count_normal`**: the number of solutions is `2 ^ bits * 5 ^ wholes`, with a 2 for each name and a 5 for each open unknown.
* `guard`: the constraints as a program of REP37's language. `ways_guard`: REP37's count of the inputs that pass it is this
  number.
-/

namespace Cleap.REP48

open Cleap.REP37 (Two Kind Inputs Var Src)
open Cleap.REP31 (push nobody)

variable {Δ : List Kind}

/-! ## One constraint, and a list of them -/

/-- If every solution has a bit at a place, then the pattern has a term there. -/
theorem at_some {P : Pat Δ} (hP : Solved P) {p : Pos Δ} (h : ∀ ρ, Fits P ρ → ∃ b, read ρ p = some b) : ∃ t, P.at p = some t := by
  have hf := h _ (inst_fits hP ⟨fun _ => false, fun _ => .none⟩)
  cases p with
  | bit x => simp only [Row.at]; cases P.get x; exact ⟨_, rfl⟩
  | fst x | snd x =>
    obtain ⟨b, hb⟩ := hf
    simp only [read, Inputs.two, get_inst] at hb
    simp only [Row.at]
    cases he : P.get x with
    | «open» | none => rw [he] at hb; cases hb
    | two s t => exact ⟨_, rfl⟩

theorem own {P : Pat Δ} (hP : Solved P) {p : Pos Δ} {s : Term Δ} (h : P.at p = some s) : ∀ m, s = .name m →
    P.at m = some (.name m) :=
  fun _ e => hP _ p (e ▸ h)

theorem step_adds {P : Pat Δ} (hP : Solved P) (c : Con Δ) : Adds P (fun ρ => sat ρ c = true) (step P c) := by
  cases c with
  | isNone x =>
    refine (toNone_adds hP x).congr fun ρ _ => ?_
    simp only [sat]
    cases ρ.two x with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | two a b => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | isTwo x =>
    refine (toTwo_adds hP x).congr fun ρ _ => ?_
    simp only [sat, Has]
    cases ρ.two x with
    | none => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun h => (nomatch h)⟩
    | two a b => exact ⟨fun _ => rfl, fun _ => ⟨a, b, rfl⟩⟩
  | lit p b =>
    have h₁ := toPos_adds hP p
    refine (h₁.bind (c' := fun ρ => read ρ p = some b) fun P₁ e hP₁ => ?_).congr fun ρ _ => ?_
    · rw [e] at h₁
      obtain ⟨s, hs⟩ := at_some hP₁ fun ρ hρ => ((h₁.2 ρ).mp hρ).2
      simp only [hs]
      refine (join_adds hP₁ (own hP₁ hs) fun m (h : Term.lit b = .name m) => nomatch h).congr fun ρ hρ => ?_
      rw [read_fits hρ hs]; exact ⟨congrArg some, Option.some.inj⟩
    · simp only [sat]
      cases read ρ p with
      | none => exact ⟨fun h => (nomatch h.2), fun h => (nomatch h)⟩
      | some a => exact ⟨fun h => beq_iff_eq.mpr (Option.some.inj h.2), fun h => ⟨⟨a, rfl⟩, congrArg some (beq_iff_eq.mp h)⟩⟩
  | eq p q =>
    have h₁ := toPos_adds hP p
    refine (h₁.bind (c' := fun ρ => (∃ b, read ρ q = some b) ∧ read ρ p = read ρ q) fun P₁ e hP₁ => ?_).congr fun ρ _ => ?_
    · rw [e] at h₁
      have h₂ := toPos_adds hP₁ q
      refine h₂.bind fun P₂ e hP₂ => ?_
      rw [e] at h₂
      obtain ⟨t, ht⟩ := at_some hP₂ fun ρ hρ => ((h₂.2 ρ).mp hρ).2
      obtain ⟨s, hs⟩ := at_some hP₂ fun ρ hρ => ((h₁.2 ρ).mp ((h₂.2 ρ).mp hρ).1).2
      simp only [hs, ht]
      refine (join_adds hP₂ (own hP₂ hs) (own hP₂ ht)).congr fun ρ hρ => ?_
      rw [read_fits hρ hs, read_fits hρ ht]; exact ⟨congrArg some, Option.some.inj⟩
    · simp only [sat]
      cases read ρ p with
      | none => exact ⟨fun ⟨⟨_, h⟩, _⟩ => (nomatch h), fun h => (nomatch h)⟩
      | some a => cases read ρ q with
        | none => exact ⟨fun ⟨_, ⟨_, h⟩, _⟩ => (nomatch h), fun h => (nomatch h)⟩
        | some b => exact ⟨fun h => beq_iff_eq.mpr (Option.some.inj h.2.2),
            fun h => ⟨⟨a, rfl⟩, ⟨b, rfl⟩, congrArg some (beq_iff_eq.mp h)⟩⟩

theorem steps_adds : ∀ (cs : List (Con Δ)) {P : Pat Δ}, Solved P → Adds P (fun ρ => cs.all (sat ρ) = true) (steps P cs)
  | [], _, hP => ⟨hP, fun _ => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩⟩
  | c :: cs, _, hP => ((step_adds hP c).bind fun _ _ h => steps_adds cs h).congr fun _ _ => by
      rw [List.all_cons, Bool.and_eq_true]

theorem get_start_bit (x : Var Δ .bit) : (start Δ).get x = .bit (.name (.bit x)) := get_tab _ x
theorem get_start_two (x : Var Δ .two) : (start Δ).get x = .open := get_tab _ x

theorem start_solved : Solved (start Δ) := by
  intro p q h
  cases q with
  | bit x => simp only [Row.at, get_start_bit] at h; cases h; simp only [Row.at, get_start_bit]
  | fst x | snd x => simp only [Row.at, get_start_two] at h; cases h

theorem start_fits (ρ : Inputs Δ) : Fits (start Δ) ρ := fun {κ} x => by
  cases κ with
  | bit => rw [get_start_bit]; exact rfl
  | two => rw [get_start_two]; exact rfl

/-! ## The normaliser is right -/

theorem normalise_solved {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) : Solved P := by
  have := steps_adds cs (start_solved (Δ := Δ))
  unfold normalise at h; rw [h] at this; exact this.1

theorem normalise_fits {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) (ρ : Inputs Δ) :
    cs.all (sat ρ) = true ↔ Fits P ρ := by
  have := steps_adds cs (start_solved (Δ := Δ))
  unfold normalise at h; rw [h] at this
  exact ⟨fun hc => (this.2 ρ).mpr ⟨start_fits ρ, hc⟩, fun hf => ((this.2 ρ).mp hf).2⟩

/-- **The inputs that satisfy the constraints are those that a free assignment gives.** -/
theorem normalise_some {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) (ρ : Inputs Δ) :
    cs.all (sat ρ) = true ↔ ∃ θ, P.inst θ = ρ :=
  (normalise_fits h ρ).trans ⟨fun hf => ⟨_, (fits_iff P ρ).mp hf⟩, fun ⟨θ, e⟩ => e ▸ inst_fits (normalise_solved h) θ⟩

/-- **A contradiction is returned exactly if no inputs satisfy the constraints.** -/
theorem normalise_none (cs : List (Con Δ)) : normalise cs = none ↔ ∀ ρ, cs.all (sat ρ) = false := by
  constructor
  · intro h ρ
    have := steps_adds cs (start_solved (Δ := Δ))
    unfold normalise at h; rw [h] at this
    exact Bool.eq_false_iff.mpr (this ρ (start_fits ρ))
  · intro h
    cases hn : normalise cs with
    | none => rfl
    | some P =>
      have := (normalise_some hn _).mpr ⟨⟨fun _ => false, fun _ => .none⟩, rfl⟩
      rw [h] at this; cases this

/-! ## One name for each free class -/

/-- A name that occurs. -/
def Uses (P : Pat Δ) (p : Pos Δ) : Prop := ∃ q, P.at q = some (.name p)

/-- **The free assignment is unique** on what occurs: two of them give the same inputs exactly if they agree on the names that
occur
and on the open unknowns. -/
theorem inst_unique (P : Pat Δ) (θ θ' : Env Δ) : P.inst θ = P.inst θ' ↔
    (∀ p, Uses P p → θ.bit p = θ'.bit p) ∧ ∀ x, P.get x = .open → θ.whole x = θ'.whole x := by
  constructor
  · intro h
    refine ⟨fun p ⟨q, hq⟩ => ?_, fun x hx => ?_⟩
    · have := read_inst P θ hq
      rw [h, read_inst P θ' hq] at this
      exact (Option.some.inj this).symm
    · have := congrArg (fun ρ : Inputs Δ => ρ.get x) h
      simp only [get_inst, hx] at this; exact this
  · intro ⟨hn, ho⟩
    have ht {q : Pos Δ} {t : Term Δ} (h : P.at q = some t) : t.val θ = t.val θ' := by
      cases t with
      | lit b => rfl
      | name p => exact hn p ⟨q, h⟩
    refine inputs_ext fun {κ} x => ?_
    rw [get_inst, get_inst]
    cases κ with
    | bit =>
      have h := @ht (.bit x)
      simp only [Row.at] at h
      cases he : P.get x with
      | bit t => rw [he] at h; exact h rfl
    | two =>
      have h := @ht (.fst x)
      have h' := @ht (.snd x)
      simp only [Row.at] at h h'
      cases he : P.get x with
      | «open» => exact ho x he
      | none => rfl
      | two a b => rw [he] at h h'; show Two.two _ _ = Two.two _ _; rw [h rfl, h' rfl]

/-- Two different terms can have different values. -/
theorem term_eq {s t : Term Δ} (h : ∀ θ : Env Δ, s.val θ = t.val θ) : s = t := by
  have no (b : Bool) (p : Pos Δ) (h : ∀ θ : Env Δ, b = θ.bit p) : False := by
    have := h ⟨fun _ => !b, fun _ => .none⟩
    cases b <;> cases this
  cases s with
  | lit a => cases t with
    | lit b => exact congrArg _ (h ⟨fun _ => false, fun _ => .none⟩)
    | name p => exact (no a p h).elim
  | name p => cases t with
    | lit b => exact (no b p fun θ => (h θ).symm).elim
    | name q =>
      have := h ⟨fun r => decide (r = p), fun _ => .none⟩
      have hp : decide (p = p) = decide (q = p) := this
      rw [decide_eq_true rfl] at hp
      exact congrArg _ (of_decide_eq_true hp.symm).symm

/-- **One name for each class**: two places have the same term exactly if every solution has the same bit at both. -/
theorem same_class {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) {p q : Pos Δ} {s t : Term Δ}
    (hs : P.at p = some s) (ht : P.at q = some t) : s = t ↔ ∀ ρ, cs.all (sat ρ) = true → read ρ p = read ρ q := by
  constructor
  · intro e ρ hρ
    have hf : Fits P ρ := (normalise_fits h ρ).mp hρ
    rw [read_fits hf hs, read_fits hf ht, e]
  · intro hr
    refine term_eq fun θ => ?_
    have := hr _ ((normalise_some h _).mpr ⟨θ, rfl⟩)
    rw [read_inst P θ hs, read_inst P θ ht] at this
    exact Option.some.inj this

/-- A place has a literal exactly if every solution has this bit there. -/
theorem fixed_iff {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) {p : Pos Δ} {s : Term Δ} (hs : P.at p = some s)
    (b : Bool) : s = .lit b ↔ ∀ ρ, cs.all (sat ρ) = true → read ρ p = some b := by
  constructor
  · intro e ρ hρ
    rw [read_fits ((normalise_fits h ρ).mp hρ) hs, e]; rfl
  · intro hr
    refine term_eq fun θ => ?_
    have := hr _ ((normalise_some h _).mpr ⟨θ, rfl⟩)
    rw [read_inst P θ hs] at this
    exact Option.some.inj this

/-! ## The count -/

/-- One of the listed values for each unknown. -/
def rows : {Δ : List Kind} → (∀ {κ : Kind}, Var Δ κ → List κ.Val) → List (Inputs Δ)
  | [], _ => [.nil]
  | _ :: _, f => (f .here).flatMap fun v => (rows fun x => f (.there x)).map (.cons v)

theorem mem_rows : ∀ {Δ : List Kind} {f : ∀ {κ : Kind}, Var Δ κ → List κ.Val} {ρ : Inputs Δ},
    ρ ∈ rows f ↔ ∀ {κ : Kind} (x : Var Δ κ), ρ.get x ∈ f x
  | [], _, .nil => ⟨fun _ _ x => (nomatch x), fun _ => List.mem_cons_self⟩
  | κ :: Δ, f, .cons v ρ => by
    constructor
    · intro h _ x
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      obtain ⟨ρ', hρ, e⟩ := List.mem_map.mp h
      cases e
      cases x with
      | here => exact hw
      | there x => exact (mem_rows (f := fun x => f (.there x))).mp hρ x
    · intro h
      exact List.mem_flatMap.mpr ⟨v, h .here, List.mem_map_of_mem ((mem_rows (f :=
          fun x => f (.there x))).mpr fun x => h (.there x))⟩

theorem rows_nodup : ∀ {Δ : List Kind} {f : ∀ {κ : Kind}, Var Δ κ → List κ.Val}, (∀ {κ : Kind} (x : Var Δ κ), (f x).Nodup) →
    (rows f).Nodup
  | [], _, _ => List.pairwise_singleton _ _
  | _ :: _, f, h => by
    refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, (h .here).imp fun hn x hx y hy e => hn ?_⟩
    · exact List.pairwise_map.mpr ((rows_nodup fun x => h (.there x)).imp fun hn e => hn (Inputs.cons.inj e).2)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact (Inputs.cons.inj e).1

/-- A sum over the unknowns. -/
def sum : {Δ : List Kind} → (∀ {κ : Kind}, Var Δ κ → Nat) → Nat
  | [], _ => 0
  | _ :: _, f => f .here + sum fun x => f (.there x)

theorem rows_length : ∀ {Δ : List Kind} {f : ∀ {κ : Kind}, Var Δ κ → List κ.Val} {g h : ∀ {κ : Kind}, Var Δ κ → Nat},
    (∀ {κ : Kind} (x : Var Δ κ), (f x).length = 2 ^ g x * 5 ^ h x) → (rows f).length = 2 ^ sum g * 5 ^ sum h
  | [], _, _, _, _ => rfl
  | _ :: _, f, g, h, hf => by
    simp only [rows, sum, List.length_flatMap, List.length_map, REP24.sum_const]
    rw [rows_length (g := fun x => g (.there x)) (h := fun x => h (.there x)) fun x => hf (.there x), hf .here, Nat.pow_add,
      Nat.pow_add, Nat.mul_mul_mul_comm]

/-- Whether a term is the name of its own place, and so a free class. -/
def Term.free (t : Term Δ) (p : Pos Δ) : Bool := decide (t = .name p)

/-- The free classes that have their name at an unknown. -/
def Entry.bits : {κ : Kind} → Var Δ κ → Entry Δ κ → Nat
  | _, x, .bit t => (t.free (.bit x)).toNat
  | _, _, .open => 0
  | _, _, .none => 0
  | _, x, .two a b => (a.free (.fst x)).toNat + (b.free (.snd x)).toNat

def Entry.wholes : {κ : Kind} → Entry Δ κ → Nat
  | _, .open => 1
  | _, _ => 0

/-- **The number of names.** Each is counted at its own place. -/
def Row.bits (P : Pat Δ) : Nat := sum fun x => (P.get x).bits x

/-- **The number of open unknowns.** -/
def Row.wholes (P : Pat Δ) : Nat := sum fun x => (P.get x).wholes

def choice : Bool → List Bool
  | true => [false, true]
  | false => [false]

theorem choice_length (b : Bool) : (choice b).length = 2 ^ b.toNat := by cases b <;> rfl
theorem choice_nodup (b : Bool) : (choice b).Nodup := by cases b <;> decide
theorem mem_choice (b v : Bool) : v ∈ choice b ↔ (b = false → v = false) := by cases b <;> cases v <;> decide

/-- The values that one unknown runs through: both bits for a name at its own place, every value if it is open, and one
otherwise. -/
def Entry.runs : {κ : Kind} → Var Δ κ → Entry Δ κ → List κ.Val
  | _, x, .bit t => choice (t.free (.bit x))
  | _, _, .open => Kind.two.values
  | _, _, .none => [Two.none]
  | _, x, .two a b => (choice (a.free (.fst x))).flatMap fun v => (choice (b.free (.snd x))).map (Two.two v)

theorem runs_length {κ : Kind} (x : Var Δ κ) (e : Entry Δ κ) : (e.runs x).length = 2 ^ e.bits x * 5 ^ e.wholes := by
  cases e with
  | bit t => exact (choice_length _).trans (Nat.mul_one _).symm
  | «open» | none => rfl
  | two a b =>
    simp only [Entry.runs, Entry.bits, Entry.wholes, List.length_flatMap, List.length_map, REP24.sum_const, choice_length,
      Nat.pow_add, Nat.pow_zero, Nat.mul_one]

theorem runs_nodup {κ : Kind} (x : Var Δ κ) (e : Entry Δ κ) : (e.runs x).Nodup := by
  cases e with
  | bit t => exact choice_nodup _
  | «open» => exact Kind.values_nodup .two
  | none => exact List.pairwise_singleton _ _
  | two a b =>
    refine List.pairwise_flatMap.mpr ⟨fun v _ => List.pairwise_map.mpr ((choice_nodup _).imp fun hn e => hn (Two.two.inj e).2),
      (choice_nodup _).imp fun hn x hx y hy e => hn ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact (Two.two.inj e).1

/-- The free assignments, one for each choice of the classes. -/
def Row.frees (P : Pat Δ) : List (Inputs Δ) := rows fun x => (P.get x).runs x

/-- A listing without repetitions is no longer than one that contains it. -/
theorem length_le_of_mem {α : Type} : ∀ {l l' : List α}, l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, l', hn, h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (h x List.mem_cons_self)
    have hn := List.nodup_cons.mp hn
    have := length_le_of_mem (l := l) (l' := a ++ b) hn.2 fun y hy => by
      rcases List.mem_append.mp (h y (List.mem_cons_of_mem _ hy)) with hm | hm
      · exact List.mem_append_left _ hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact (hn.1 hy).elim
        · exact List.mem_append_right _ hm
    simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- The listed row with the same free choices as some inputs. Whatever isn't free has the first value. -/
def Row.pick (P : Pat Δ) (ρ : Inputs Δ) : Inputs Δ := tabI fun {κ} => match κ with
  | .bit => fun x => match P.get x with
    | .bit t => t.free (.bit x) && ρ.get x
  | .two => fun x => match P.get x with
    | .open => ρ.two x
    | .none => .none
    | .two a b => .two (a.free (.fst x) && (read ρ (.fst x)).getD false) (b.free (.snd x) && (read ρ (.snd x)).getD false)

theorem mem_and (b v : Bool) : (b && v) ∈ choice b := by cases b <;> cases v <;> decide

theorem pick_mem (P : Pat Δ) (ρ : Inputs Δ) : P.pick ρ ∈ P.frees := by
  refine mem_rows.mpr fun {κ} x => ?_
  unfold Row.pick
  rw [get_tabI]
  cases κ with
  | bit => cases he : P.get x with
    | bit t => simp only [he]; exact mem_and _ _
  | two => cases he : P.get x with
    | «open» => simp only [he]; exact Kind.values_all .two _
    | none => simp only [he]; exact List.mem_cons_self
    | two a b => simp only [he]; exact List.mem_flatMap.mpr ⟨_, mem_and _ _, List.mem_map_of_mem (mem_and _ _)⟩

theorem free_iff (t : Term Δ) (p : Pos Δ) : t.free p = true ↔ t = .name p := decide_eq_true_iff

/-- The names and the open unknowns have the same values as before. -/
theorem pick_agrees {P : Pat Δ} (hP : Solved P) (ρ : Inputs Δ) : P.inst (envOf (P.pick ρ)) = P.inst (envOf ρ) := by
  refine (inst_unique P _ _).mpr ⟨fun p ⟨q, hq⟩ => ?_, fun x hx => ?_⟩
  · have hp := hP p q hq
    show (read (P.pick ρ) p).getD false = (read ρ p).getD false
    cases p with
    | bit x =>
      simp only [Row.at] at hp
      simp only [read, Row.pick, get_tabI]
      cases he : P.get x with
      | bit t => rw [he] at hp; cases hp; simp only [(free_iff _ _).mpr, Bool.true_and]
    | fst x | snd x =>
      simp only [Row.at] at hp
      have hg : (P.pick ρ).two x = _ := get_tabI _ x
      cases he : P.get x with
      | «open» | none => rw [he] at hp; cases hp
      | two a b =>
        rw [he] at hp; cases hp
        simp only [he] at hg
        generalize ρ = ρ₀ at hg ⊢
        simp only [read] at hg ⊢
        rw [hg]; simp only [(free_iff _ _).mpr, Bool.true_and, Option.getD_some]
  · show (P.pick ρ).get x = ρ.two x
    unfold Row.pick
    rw [get_tabI]; simp only [hx]

/-- Two listed rows that give the same inputs are the same. -/
theorem frees_inj {P : Pat Δ} {ρ ρ' : Inputs Δ} (h : ρ ∈ P.frees) (h' : ρ' ∈ P.frees)
    (e : P.inst (envOf ρ) = P.inst (envOf ρ')) : ρ = ρ' := by
  have ⟨hn, ho⟩ := (inst_unique P _ _).mp e
  refine inputs_ext fun {κ} x => ?_
  have hx := mem_rows.mp h x
  have hx' := mem_rows.mp h' x
  have pin {f : Bool} {v v' : Bool} (hv : v ∈ choice f) (hv' : v' ∈ choice f) (he : f = true → v = v') : v = v' := by
    cases f with
    | true => exact he rfl
    | false => rw [(mem_choice _ _).mp hv rfl, (mem_choice _ _).mp hv' rfl]
  cases κ with
  | bit => cases he : P.get x with
    | bit t =>
      rw [he] at hx hx'
      exact pin hx hx' fun hf => hn (.bit x) ⟨.bit x, by simp only [Row.at, he, (free_iff _ _).mp hf]⟩
  | two => cases he : P.get x with
    | «open» => exact ho x he
    | none => rw [he] at hx hx'; exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hx').symm
    | two a b =>
      rw [he] at hx hx'
      obtain ⟨a₁, ha₁, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨b₁, hb₁, hx⟩ := List.mem_map.mp hx
      obtain ⟨a₂, ha₂, hx'⟩ := List.mem_flatMap.mp hx'
      obtain ⟨b₂, hb₂, hx'⟩ := List.mem_map.mp hx'
      have r₁ : ρ.two x = .two a₁ b₁ := hx.symm
      have r₂ : ρ'.two x = .two a₂ b₂ := hx'.symm
      have ea := pin ha₁ ha₂ fun hf => by
        have := hn (.fst x) ⟨.fst x, by simp only [Row.at, he, (free_iff _ _).mp hf]⟩
        simp only [envOf, read, r₁, r₂] at this; exact this
      have eb := pin hb₁ hb₂ fun hf => by
        have := hn (.snd x) ⟨.snd x, by simp only [Row.at, he, (free_iff _ _).mp hf]⟩
        simp only [envOf, read, r₁, r₂] at this; exact this
      exact r₁.trans ((by rw [ea, eb] : Two.two a₁ b₁ = .two a₂ b₂).trans r₂.symm)

/-- **The number of solutions**: a factor 2 for each name, and 5 for each open unknown. -/
theorem count_normal {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) :
    ((Inputs.all Δ).countP fun ρ => cs.all (sat ρ)) = 2 ^ P.bits * 5 ^ P.wholes := by
  have hP := normalise_solved h
  have hl : P.frees.length = 2 ^ P.bits * 5 ^ P.wholes := rows_length fun x => runs_length x (P.get x)
  rw [← hl, List.countP_eq_length_filter, ← List.length_map (as := P.frees) (f := fun ρ => P.inst (envOf ρ))]
  refine Nat.le_antisymm (length_le_of_mem ((Inputs.all_nodup Δ).sublist List.filter_sublist) fun ρ hρ => ?_)
    (length_le_of_mem ?_ fun ρ hρ => ?_)
  · have hf := (fits_iff P ρ).mp ((normalise_fits h ρ).mp (List.mem_filter.mp hρ).2)
    exact List.mem_map.mpr ⟨P.pick ρ, pick_mem P ρ, (pick_agrees hP ρ).trans hf⟩
  · exact List.pairwise_map.mpr
      ((rows_nodup fun x => runs_nodup x (P.get x)).imp_of_mem fun ha hb hn e => hn (frees_inj ha hb e))
  · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hρ
    exact List.mem_filter.mpr ⟨Inputs.mem_all _, (normalise_some h _).mpr ⟨_, rfl⟩⟩

/-- And none for a contradiction. -/
theorem count_none {cs : List (Con Δ)} (h : normalise cs = none) : ((Inputs.all Δ).countP fun ρ => cs.all (sat ρ)) = 0 :=
  REP24.countP_zero fun ρ _ hρ => Bool.false_ne_true (((normalise_none cs).mp h ρ).symm.trans hρ)

/-! ## The constraints as a guard of REP37's language -/

/-- A program without a result. -/
def stop {Γ : Nat} : Src Δ Γ := .eq 0 (.lit true) (.lit false)

/-- The bit at a place. The program can name a bit of a `Two` only in the branch that has it. -/
def look {Γ : Nat} : Pos Δ → Src Δ Γ
  | .bit x => .unknown x
  | .fst x => .cases x stop (.var ⟨0, Nat.succ_pos _⟩)
  | .snd x => .cases x stop (.var ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)

def ask : Con Δ → Src Δ 0
  | .isNone x => .cases x (.lit true) stop
  | .isTwo x => .cases x stop (.lit true)
  | .eq p q => .eq 1 (look p) (look q)
  | .lit p b => .eq 1 (look p) (.lit b)

/-- **The constraints as a program**: `true` if they all hold, and no result otherwise. -/
def guard : List (Con Δ) → Src Δ 0
  | [] => .lit true
  | c :: cs => .post (ask c) (guard cs)

def passed : Bool → Option Bool
  | true => some true
  | false => none

theorem eval_look (ρ : Inputs Δ) {Γ : Nat} (env : Fin Γ → Option Bool) (p : Pos Δ) : (look p).eval ρ env = read ρ p := by
  cases p with
  | bit x => rfl
  | fst x | snd x => simp only [look, Src.eval, read]; cases ρ.two x <;> rfl

theorem eval_ask (ρ : Inputs Δ) (c : Con Δ) : (ask c).eval ρ nobody = passed (sat ρ c) := by
  have hb (a b : Bool) : (if a = b then some true else none) = passed (a == b) := by cases a <;> cases b <;> rfl
  cases c with
  | isNone x | isTwo x => simp only [ask, Src.eval, sat]; cases ρ.two x <;> rfl
  | eq p q =>
    simp only [ask, Src.eval, eval_look, sat]
    cases read ρ p with
    | none => rfl
    | some a => cases read ρ q with
      | none => rfl
      | some b => exact hb a b
  | lit p b =>
    simp only [ask, Src.eval, eval_look, sat]
    cases read ρ p with
    | none => rfl
    | some a => exact hb a b

theorem eval_guard (ρ : Inputs Δ) : ∀ cs : List (Con Δ), (guard cs).eval ρ nobody = passed (cs.all (sat ρ))
  | [] => rfl
  | c :: cs => by
    simp only [guard, Src.eval, eval_ask, eval_guard ρ cs, List.all_cons]
    cases sat ρ c <;> rfl

/-- **REP37 counts the same number**: the inputs for which the guard passes. -/
theorem ways_guard {cs : List (Con Δ)} {P : Pat Δ} (h : normalise cs = some P) : (guard cs).ways true = 2 ^ P.bits * 5 ^
    P.wholes := by
  rw [← count_normal h]
  refine List.countP_congr fun ρ _ => ?_
  rw [eval_guard]
  cases cs.all (sat ρ) <;> decide

end Cleap.REP48
