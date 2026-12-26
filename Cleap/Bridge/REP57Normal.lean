import Cleap.Bridge.REP48Normal

/-!
# Cleap.Bridge.REP57Normal: a normal form for constraints on bits that a client can compare (step REP57)

doc/TASK-LEAN-AFTER-754.md, "REP57"; doc/DESIGN.md D24, Q22. Step REP48 turns a list of constraints into one pattern, or a
contradiction. Which place gives its name to a class depends there on the order of the constraints. This module chooses the first
place of the class instead.

* `Pos.idx`: the order of the places: by unknown, and the first bit of an unknown before the second. `places Δ`: all of them.
* `tidy P`: every name is replaced by the first place that has it. `normal cs`: the pattern of `cs`, tidied, or none.
* `Least P`: no name stands at a place before its own.
* **`solved_unique`**: two solved patterns with least names and the same solutions are the same pattern.
* **`normal_iff`**: two lists of constraints have the same normal form exactly if they have the same solutions.
  `normal_none_iff`: the contradictions among them have none.
* `names`, `opens`: the free classes and the open unknowns, each in order. `count_names`: they give the number of solutions.
-/

namespace Cleap.REP57

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48

variable {Δ : List Kind}

/-! ## A pattern can be compared -/

deriving instance DecidableEq for Cleap.REP48.Entry

def decRow {Δ₀ : List Kind} : {Δ : List Kind} → (P P' : Row Δ₀ Δ) → Decidable (P = P')
  | [], .nil, .nil => .isTrue rfl
  | _ :: _, .cons e P, .cons e' P' => match decEq e e', decRow P P' with
    | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
    | .isFalse h, _ => .isFalse fun h' => h (by cases h'; rfl)
    | _, .isFalse h => .isFalse fun h' => h (by cases h'; rfl)

instance {Δ₀ Δ : List Kind} : DecidableEq (Row Δ₀ Δ) := decRow

theorem row_ext {Δ₀ : List Kind} : ∀ {Δ : List Kind} {P P' : Row Δ₀ Δ}, (∀ {κ : Kind} (x : Var Δ κ), P.get x = P'.get x) → P = P'
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons e P, .cons e' P', h => by
    have h₀ : e = e' := h .here
    rw [h₀, row_ext (P := P) (P' := P') fun x => h (.there x)]

/-! ## The order of the places -/

def varIdx : {Δ : List Kind} → {κ : Kind} → Var Δ κ → Nat
  | _, _, .here => 0
  | _, _, .there x => varIdx x + 1

theorem varIdx_inj : ∀ {Δ : List Kind} {κ κ' : Kind} (x : Var Δ κ) (y : Var Δ κ'), varIdx x = varIdx y → ∃ h : κ = κ', h ▸ x = y
  | _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _, _, _, .there x, .there y, h => by
    obtain ⟨rfl, h⟩ := varIdx_inj x y (Nat.succ.inj h)
    cases h; exact ⟨rfl, rfl⟩

/-- **The order of the places.** -/
def _root_.Cleap.REP48.Pos.idx : Pos Δ → Nat
  | .bit x => 2 * varIdx x
  | .fst x => 2 * varIdx x
  | .snd x => 2 * varIdx x + 1

theorem idx_inj {p q : Pos Δ} (h : p.idx = q.idx) : p = q := by
  cases p <;> cases q <;> simp only [Pos.idx] at h <;> first
    | omega
    | (rename_i x y; obtain ⟨e, h'⟩ := varIdx_inj x y (by omega); cases e <;> (cases h'; rfl))

def Pos.there {κ : Kind} : Pos Δ → Pos (κ :: Δ)
  | .bit x => .bit (.there x)
  | .fst x => .fst (.there x)
  | .snd x => .snd (.there x)

/-- **Every place, in order.** -/
def places : (Δ : List Kind) → List (Pos Δ)
  | [] => []
  | .bit :: Δ => .bit .here :: (places Δ).map Pos.there
  | .two :: Δ => .fst .here :: .snd .here :: (places Δ).map Pos.there

theorem mem_places : ∀ {Δ : List Kind} (p : Pos Δ), p ∈ places Δ
  | _, .bit .here => List.mem_cons_self
  | _, .fst .here => List.mem_cons_self
  | _, .snd .here => List.mem_cons_of_mem _ List.mem_cons_self
  | κ :: _, .bit (.there x) => by
    have h := List.mem_map_of_mem (f := Pos.there (κ := κ)) (mem_places (.bit x))
    cases κ with
    | bit => exact List.mem_cons_of_mem _ h
    | two => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | κ :: _, .fst (.there x) => by
    have h := List.mem_map_of_mem (f := Pos.there (κ := κ)) (mem_places (.fst x))
    cases κ with
    | bit => exact List.mem_cons_of_mem _ h
    | two => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | κ :: _, .snd (.there x) => by
    have h := List.mem_map_of_mem (f := Pos.there (κ := κ)) (mem_places (.snd x))
    cases κ with
    | bit => exact List.mem_cons_of_mem _ h
    | two => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem idx_there {κ : Kind} (p : Pos Δ) : (Pos.there (κ := κ) p).idx = p.idx + 2 := by
  cases p <;> simp only [Pos.there, Pos.idx, varIdx] <;> omega

theorem places_sorted : ∀ Δ : List Kind, (places Δ).Pairwise fun p q => p.idx < q.idx
  | [] => .nil
  | κ :: Δ => by
    have h : ((places Δ).map (Pos.there (κ := κ))).Pairwise fun p q => p.idx < q.idx :=
      List.pairwise_map.mpr ((places_sorted Δ).imp fun h => by rw [idx_there, idx_there]; exact Nat.add_lt_add_right h 2)
    have two : ∀ q ∈ (places Δ).map (Pos.there (κ := κ)), 1 < q.idx := fun q hq => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      rw [idx_there]; omega
    cases κ with
    | bit => exact .cons (fun q hq => Nat.lt_of_succ_lt (two q hq)) h
    | two =>
      refine .cons (fun q hq => ?_) (.cons two h)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.zero_lt_one
      · exact Nat.lt_of_succ_lt (two q hq)

/-- The first element with a property is there, has it, and comes before every other one with it. -/
theorem find_first {f : Pos Δ → Bool} : ∀ {l : List (Pos Δ)}, (l.Pairwise fun p q => p.idx < q.idx) → ∀ {q : Pos Δ}, q ∈ l →
    f q = true →
    ∃ p, l.find? f = some p ∧ f p = true ∧ p.idx ≤ q.idx
  | [], _, _, h, _ => nomatch h
  | r :: l, hl, q, hq, hf => by
    cases hr : f r with
    | true =>
      refine ⟨r, by simp only [List.find?, hr], hr, ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (List.rel_of_pairwise_cons hl hq)
    | false =>
      have hq : q ∈ l := (List.mem_cons.mp hq).resolve_left fun e => by rw [e, hr] at hf; cases hf
      obtain ⟨p, h₁, h₂⟩ := find_first (List.Pairwise.of_cons hl) hq hf
      exact ⟨p, by simp only [List.find?, hr]; exact h₁, h₂⟩

/-! ## The first place of each class -/

/-- **The first place that has the name `p`.** -/
def first (P : Pat Δ) (p : Pos Δ) : Pos Δ := ((places Δ).find? fun q => decide (P.at q = some (.name p))).getD p

theorem first_spec {P : Pat Δ} {p q : Pos Δ} (h : P.at q = some (.name p)) :
    P.at (first P p) = some (.name p) ∧ (first P p).idx ≤ q.idx := by
  obtain ⟨r, h₁, h₂, h₃⟩ := find_first (f :=
      fun q => decide (P.at q = some (.name p))) (places_sorted Δ) (mem_places q) (decide_eq_true h)
  unfold first
  rw [h₁]
  exact ⟨of_decide_eq_true h₂, h₃⟩

/-- Another name for each name. -/
def swapT {Δ' : List Kind} (g : Pos Δ → Pos Δ') : Term Δ → Term Δ'
  | .lit b => .lit b
  | .name p => .name (g p)

def swapE {Δ' : List Kind} (g : Pos Δ → Pos Δ') : {κ : Kind} → Entry Δ κ → Entry Δ' κ
  | _, .bit t => .bit (swapT g t)
  | _, .open => .open
  | _, .none => .none
  | _, .two a b => .two (swapT g a) (swapT g b)

/-- **Each name becomes the first place of its class.** -/
def tidy (P : Pat Δ) : Pat Δ := tab fun x => swapE (first P) (P.get x)

theorem get_tidy (P : Pat Δ) {κ : Kind} (x : Var Δ κ) : (tidy P).get x = swapE (first P) (P.get x) := get_tab _ x

theorem at_tidy (P : Pat Δ) (q : Pos Δ) : (tidy P).at q = (P.at q).map (swapT (first P)) := by
  cases q with
  | bit x => simp only [Row.at, get_tidy]; cases P.get x; rfl
  | fst x | snd x => simp only [Row.at, get_tidy]; cases P.get x <;> rfl

/-- No name stands at a place before its own. -/
def Least (P : Pat Δ) : Prop := ∀ p q, P.at q = some (.name p) → p.idx ≤ q.idx

theorem at_tidy_name {P : Pat Δ} {p q : Pos Δ} (h : (tidy P).at q = some (.name p)) : ∃ m, P.at q = some (.name m) ∧
    p = first P m := by
  rw [at_tidy] at h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h
  cases t with
  | lit b => cases e
  | name m => cases e; exact ⟨m, ht, rfl⟩

theorem tidy_solved (P : Pat Δ) : Solved (tidy P) := fun p q h => by
  obtain ⟨m, hm, rfl⟩ := at_tidy_name h
  rw [at_tidy, (first_spec hm).1]; rfl

theorem tidy_least (P : Pat Δ) : Least (tidy P) := fun p q h => by
  obtain ⟨m, hm, rfl⟩ := at_tidy_name h
  exact (first_spec hm).2

/-- Entries whose terms have the same values say the same. -/
theorem holds_congr {ρ : Inputs Δ} {P P' : Pat Δ} {g : Term Δ → Term Δ}
    (hg : ∀ {q : Pos Δ} {t : Term Δ}, P.at q = some t → (g t).val (envOf ρ) = t.val (envOf ρ))
    (h₁ : ∀ x : Var Δ .bit, ∀ t, P.get x = .bit t → P'.get x = .bit (g t))
    (h₂ : ∀ x : Var Δ .two, P'.get x = match P.get x with
      | .open => .open | .none => .none | .two a b => .two (g a) (g b)) : Fits P' ρ ↔ Fits P ρ := by
  have key : ∀ {κ : Kind} (x : Var Δ κ), (P'.get x).val (envOf ρ) x = (P.get x).val (envOf ρ) x := by
    intro κ x
    cases κ with
    | bit =>
      have h := @hg (.bit x)
      simp only [Row.at] at h
      cases he : P.get x with
      | bit t => rw [he] at h; rw [h₁ x t he]; exact h rfl
    | two =>
      have h := @hg (.fst x)
      have h' := @hg (.snd x)
      simp only [Row.at] at h h'
      rw [h₂ x]
      cases he : P.get x with
      | «open» | none => rfl
      | two a b => rw [he] at h h'; show Two.two _ _ = Two.two _ _; rw [h rfl, h' rfl]
  exact ⟨fun h κ x => (h x).trans (key x), fun h κ x => (h x).trans (key x).symm⟩

/-- **The new names change no solution.** -/
theorem tidy_fits {P : Pat Δ} (hP : Solved P) (ρ : Inputs Δ) : Fits (tidy P) ρ ↔ Fits P ρ := by
  have both : ∀ {q : Pos Δ} {t : Term Δ}, (Fits (tidy P) ρ ∨ Fits P ρ) → P.at q = some t →
      (swapT (first P) t).val (envOf ρ) = t.val (envOf ρ) := by
    intro q t hf ht
    cases t with
    | lit b => rfl
    | name m =>
      have hs := (first_spec ht).1
      show (read ρ (first P m)).getD false = (read ρ m).getD false
      rcases hf with hf | hf
      · have h₁ : (tidy P).at (first P m) = some (.name (first P m)) := by rw [at_tidy, hs]; rfl
        have h₂ : (tidy P).at m = some (.name (first P m)) := by rw [at_tidy, hP m q ht]; rfl
        rw [read_fits hf h₁, read_fits hf h₂]
      · rw [read_fits hf hs, read_fits hf (hP m q ht)]
  have go (hf : Fits (tidy P) ρ ∨ Fits P ρ) : Fits (tidy P) ρ ↔ Fits P ρ :=
    holds_congr (both hf) (fun x t h => by rw [get_tidy, h]; rfl) fun x => by rw [get_tidy]; cases P.get x <;> rfl
  exact ⟨fun h => (go (.inl h)).mp h, fun h => (go (.inr h)).mpr h⟩

/-! ## Solved patterns with least names are determined by their solutions -/

section Unique

variable {P P' : Pat Δ} (hP : Solved P) (hP' : Solved P') (h : ∀ ρ, Fits P ρ ↔ Fits P' ρ)
include hP

/-- Two places have one term if all solutions have the same bit at both. -/
theorem class_eq {p q : Pos Δ} {s t : Term Δ} (hs : P.at p = some s) (ht : P.at q = some t)
    (hr : ∀ ρ, Fits P ρ → read ρ p = read ρ q) : s = t := term_eq fun θ => by
  have := hr _ (inst_fits hP θ)
  rw [read_inst P θ hs, read_inst P θ ht] at this
  exact Option.some.inj this

theorem lit_eq {p : Pos Δ} {s : Term Δ} {b : Bool} (hs : P.at p = some s) (hr : ∀ ρ, Fits P ρ → read ρ p = some b) : s = .lit b :=
  term_eq fun θ => by
    have := hr _ (inst_fits hP θ)
    rw [read_inst P θ hs] at this
    exact Option.some.inj this

omit hP in
include hP' h in
theorem known {p : Pos Δ} {s : Term Δ} (hs : P.at p = some s) : ∃ t, P'.at p = some t :=
  at_some hP' fun ρ hρ => ⟨_, read_fits ((h ρ).mpr hρ) hs⟩

include hP' h in
theorem name_le (hL' : Least P') {q p p' : Pos Δ} (hs : P.at q = some (.name p)) (ht : P'.at q = some (.name p')) : p'.idx ≤
    p.idx := by
  have hp := hP p q hs
  obtain ⟨t, hp'⟩ := known hP' h hp
  have : t = .name p' := class_eq hP' hp' ht fun ρ hρ => by
    rw [read_fits ((h ρ).mpr hρ) hp, read_fits ((h ρ).mpr hρ) hs]
  exact hL' _ _ (this ▸ hp')

include hP' h in
theorem at_eq (hL : Least P) (hL' : Least P') (q : Pos Δ) : P.at q = P'.at q := by
  cases hs : P.at q with
  | none =>
    cases ht : P'.at q with
    | none => rfl
    | some t => obtain ⟨_, e⟩ := known hP (fun ρ => (h ρ).symm) ht; rw [hs] at e; cases e
  | some s =>
    obtain ⟨t, ht⟩ := known hP' h hs
    rw [ht]
    refine congrArg some ?_
    cases s with
    | lit b => exact (lit_eq hP' ht fun ρ hρ => read_fits ((h ρ).mpr hρ) hs).symm
    | name p => cases t with
      | lit b => exact lit_eq hP hs fun ρ hρ => read_fits ((h ρ).mp hρ) ht
      | name p' => exact congrArg _ (idx_inj (Nat.le_antisymm (name_le hP' hP (fun ρ => (h ρ).symm) hL ht hs)
          (name_le hP hP' h hL' hs ht)))

include hP' h in
/-- **Two solved patterns with least names and the same solutions are the same.** -/
theorem solved_unique (hL : Least P) (hL' : Least P') : P = P' := by
  have ha := at_eq hP hP' h hL hL'
  -- An open unknown and one that is `none` have no bits, but different solutions.
  have apart : ∀ {Q Q' : Pat Δ}, Solved Q → (∀ ρ, Fits Q ρ → Fits Q' ρ) → ∀ x, Q.get x = .open → Q'.get x = .none → False := by
    intro Q Q' hQ hf x hx hx'
    have h₁ : (Q.inst ⟨fun _ => false, fun _ => .two false false⟩).get x = Two.none := by
      have := hf _ (inst_fits hQ ⟨fun _ => false, fun _ => .two false false⟩) x
      rw [hx'] at this; exact this
    rw [get_inst, hx] at h₁
    cases h₁
  refine row_ext fun {κ} x => ?_
  cases κ with
  | bit =>
    have h₁ := ha (.bit x)
    simp only [Row.at] at h₁
    cases he : P.get x with
    | bit s => cases he' : P'.get x with
      | bit t => rw [he, he'] at h₁; exact congrArg _ (Option.some.inj h₁)
  | two =>
    have h₁ := ha (.fst x)
    have h₂ := ha (.snd x)
    simp only [Row.at] at h₁ h₂
    cases he : P.get x <;> cases he' : P'.get x <;> rw [he, he'] at h₁ h₂ <;> first
      | rfl
      | cases h₁; done
      | exact (apart hP (fun ρ => (h ρ).mp) x he he').elim
      | exact (apart hP' (fun ρ => (h ρ).mpr) x he' he).elim
      | rw [Option.some.inj h₁, Option.some.inj h₂]

end Unique

theorem tidy_same {P : Pat Δ} (hP : Solved P) (hL : Least P) : tidy P = P :=
  solved_unique (tidy_solved P) hP (tidy_fits hP) (tidy_least P) hL

/-! ## The normal form -/

/-- **The normal form of a list of constraints, or none if they contradict each other.** -/
def normal (cs : List (Con Δ)) : Option (Pat Δ) := (normalise cs).map tidy

theorem normal_some {cs : List (Con Δ)} {P : Pat Δ} (h : normal cs = some P) :
    Solved P ∧ Least P ∧ ∀ ρ, cs.all (sat ρ) = true ↔ Fits P ρ := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨tidy_solved Q, tidy_least Q, fun ρ => (normalise_fits hQ ρ).trans (tidy_fits (normalise_solved hQ) ρ).symm⟩

/-- **A list has no normal form exactly if nothing satisfies it.** -/
theorem normal_none_iff (cs : List (Con Δ)) : normal cs = none ↔ ∀ ρ, cs.all (sat ρ) = false :=
  Option.map_eq_none_iff.trans (normalise_none cs)

/-- A solved pattern with least names and the right solutions is the normal form. -/
theorem normal_eq {cs : List (Con Δ)} {P : Pat Δ} (hP : Solved P) (hL : Least P) (h : ∀ ρ, cs.all (sat ρ) = true ↔ Fits P ρ) :
    normal cs = some P := by
  cases hn : normal cs with
  | none =>
    have := (h _).mpr (inst_fits hP ⟨fun _ => false, fun _ => .none⟩)
    rw [(normal_none_iff cs).mp hn] at this; cases this
  | some Q =>
    obtain ⟨hQ, hLQ, hf⟩ := normal_some hn
    exact congrArg some (solved_unique hQ hP (fun ρ => (hf ρ).symm.trans (h ρ)) hLQ hL)

/-- **Two lists that something satisfies have the same normal form exactly if they have the same solutions.** -/
theorem normal_some_iff {cs cs' : List (Con Δ)} {P P' : Pat Δ} (h : normal cs = some P) (h' : normal cs' = some P') :
    P = P' ↔ ∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ) := by
  obtain ⟨hP, hL, hf⟩ := normal_some h
  obtain ⟨hP', hL', hf'⟩ := normal_some h'
  refine ⟨fun e ρ => Bool.eq_iff_iff.mpr ((hf ρ).trans (e ▸ (hf' ρ).symm)), fun hs => solved_unique hP hP' (fun ρ => ?_) hL hL'⟩
  rw [← hf, ← hf', hs]

/-- **The normal forms are the same exactly if the solutions are**, contradictions included. -/
theorem normal_iff (cs cs' : List (Con Δ)) : normal cs = normal cs' ↔ ∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ) := by
  cases h : normal cs with
  | none =>
    have hn := (normal_none_iff cs).mp h
    constructor
    · intro e ρ; rw [hn, (normal_none_iff cs').mp e.symm]
    · intro hs; exact ((normal_none_iff cs').mpr fun ρ => (hs ρ).symm.trans (hn ρ)).symm
  | some P => cases h' : normal cs' with
    | none =>
      refine ⟨fun e => (nomatch e), fun hs => ?_⟩
      rw [(normal_none_iff cs).mpr fun ρ => (hs ρ).trans ((normal_none_iff cs').mp h' ρ)] at h; cases h
    | some P' => exact ⟨fun e => (normal_some_iff h h').mp (Option.some.inj e),
        fun hs => congrArg some ((normal_some_iff h h').mpr hs)⟩

/-- Whether two lists have the same solutions, by comparing two normal forms. -/
def sameSolutions (cs cs' : List (Con Δ)) : Bool := decide (normal cs = normal cs')

theorem sameSolutions_iff (cs cs' : List (Con Δ)) : sameSolutions cs cs' = true ↔ ∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ) :=
  decide_eq_true_iff.trans (normal_iff cs cs')

/-- **The order of the constraints and their repetition don't matter**: only which ones occur. -/
theorem normal_mem {cs cs' : List (Con Δ)} (h : ∀ c, c ∈ cs ↔ c ∈ cs') : normal cs = normal cs' :=
  (normal_iff cs cs').mpr fun _ => Bool.eq_iff_iff.mpr (List.all_eq_true.trans
    (Iff.trans ⟨fun hs c hc => hs c ((h c).mpr hc), fun hs c hc => hs c ((h c).mp hc)⟩ List.all_eq_true.symm))

/-! ## The free classes and the open unknowns, in order -/

/-- **The free classes, by their names.** -/
def names (P : Pat Δ) : List (Pos Δ) := (places Δ).filter fun p => decide (P.at p = some (.name p))

/-- The places of a class. -/
def members (P : Pat Δ) (p : Pos Δ) : List (Pos Δ) := (places Δ).filter fun q => decide (P.at q = some (.name p))

/-- Every unknown of type `none | two (a b : Bool)`, in order. -/
def wholes : (Δ : List Kind) → List (Var Δ .two)
  | [] => []
  | .bit :: Δ => (wholes Δ).map .there
  | .two :: Δ => .here :: (wholes Δ).map .there

/-- Whether a pattern says nothing about an unknown. -/
def isOpen (P : Pat Δ) (x : Var Δ .two) : Bool := match P.get x with
  | .open => true
  | _ => false

/-- **The open unknowns.** -/
def opens (P : Pat Δ) : List (Var Δ .two) := (wholes Δ).filter (isOpen P)

theorem mem_wholes : ∀ {Δ : List Kind} (x : Var Δ .two), x ∈ wholes Δ
  | _, .here => List.mem_cons_self
  | .bit :: _, .there x => List.mem_map_of_mem (mem_wholes x)
  | .two :: _, .there x => List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_wholes x))

theorem wholes_sorted : ∀ Δ : List Kind, (wholes Δ).Pairwise fun x y => varIdx x < varIdx y
  | [] => .nil
  | κ :: Δ => by
    have h : ((wholes Δ).map (Var.there (κ' := κ))).Pairwise fun x y => varIdx x < varIdx y :=
      List.pairwise_map.mpr ((wholes_sorted Δ).imp fun h => Nat.succ_lt_succ h)
    cases κ with
    | bit => exact h
    | two => exact .cons (fun y hy => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact Nat.succ_pos _) h

theorem mem_names {P : Pat Δ} {p : Pos Δ} : p ∈ names P ↔ P.at p = some (.name p) :=
  List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨mem_places p, decide_eq_true h⟩⟩

theorem mem_opens {P : Pat Δ} {x : Var Δ .two} : x ∈ opens P ↔ P.get x = .open :=
  List.mem_filter.trans (Iff.trans ⟨fun h => h.2, fun h => ⟨mem_wholes x, h⟩⟩
    (by unfold isOpen; cases P.get x <;> simp only [Bool.false_eq_true, reduceCtorEq]))

theorem names_sorted (P : Pat Δ) : (names P).Pairwise fun p q => p.idx < q.idx := (places_sorted Δ).sublist List.filter_sublist
theorem opens_sorted (P : Pat Δ) : (opens P).Pairwise fun x y => varIdx x < varIdx y :=
    (wholes_sorted Δ).sublist List.filter_sublist

/-- **A class of a normal form begins with its name.** -/
theorem members_head {P : Pat Δ} (hP : Solved P) (hL : Least P) {p q : Pos Δ} (h : P.at q = some (.name p)) :
    (members P p).head? = some p := by
  have hp := hP p q h
  obtain ⟨r, h₁, h₂, h₃⟩ := find_first (f :=
      fun q => decide (P.at q = some (.name p))) (places_sorted Δ) (mem_places p) (decide_eq_true hp)
  unfold members
  rw [List.head?_filter, h₁, idx_inj (Nat.le_antisymm h₃ (hL p r (of_decide_eq_true h₂)))]

/-- What a test of the places counts at one unknown. -/
def here (g : Pos Δ → Bool) : {κ : Kind} → Var Δ κ → Nat
  | .bit, x => (g (.bit x)).toNat
  | .two, x => (g (.fst x)).toNat + (g (.snd x)).toNat

theorem countP_cons' {α : Type} (g : α → Bool) (a : α) (l : List α) : (a :: l).countP g = (g a).toNat + l.countP g := by
  rw [List.countP_cons]; cases g a <;> simp only [Bool.toNat, cond, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem count_places : ∀ {Δ : List Kind} (g : Pos Δ → Bool), (places Δ).countP g = sum (here g)
  | [], _ => rfl
  | κ :: Δ, g => by
    have h : ((places Δ).map (Pos.there (κ := κ))).countP g = sum fun {κ'} (x : Var Δ κ') => here g (.there x) := by
      rw [List.countP_map, count_places]
      refine congrArg (fun f : (∀ {κ' : Kind}, Var Δ κ' → Nat) => sum f) ?_
      funext κ' x; cases κ' <;> rfl
    cases κ with
    | bit => simp only [places, sum, countP_cons', h, here]
    | two => simp only [places, sum, countP_cons', h, here]; omega

def hereW (g : Var Δ .two → Bool) : {κ : Kind} → Var Δ κ → Nat
  | .bit, _ => 0
  | .two, x => (g x).toNat

theorem count_wholes : ∀ {Δ : List Kind} (g : Var Δ .two → Bool), (wholes Δ).countP g = sum (hereW g)
  | [], _ => rfl
  | κ :: Δ, g => by
    have h : ((wholes Δ).map (Var.there (κ' := κ))).countP g = sum fun {κ'} (x : Var Δ κ') => hereW g (.there x) := by
      rw [List.countP_map, count_wholes]
      refine congrArg (fun f : (∀ {κ' : Kind}, Var Δ κ' → Nat) => sum f) ?_
      funext κ' x; cases κ' <;> rfl
    cases κ with
    | bit => simp only [wholes, sum, h, hereW, Nat.zero_add]
    | two => simp only [wholes, sum, countP_cons', h, hereW]

theorem free_at {P : Pat Δ} {p : Pos Δ} {t : Term Δ} (h : P.at p = some t) :
    (decide (P.at p = some (.name p))).toNat = (t.free p).toNat :=
  congrArg Bool.toNat (decide_eq_decide.mpr (by rw [h, Option.some.injEq]))

theorem names_length (P : Pat Δ) : (names P).length = P.bits := by
  unfold names Row.bits
  rw [← List.countP_eq_length_filter, count_places]
  refine congrArg (fun f : (∀ {κ' : Kind}, Var Δ κ' → Nat) => sum f) ?_
  funext κ x
  cases κ with
  | bit => cases he : P.get x with
    | bit t => exact free_at (by simp only [Row.at, he])
  | two =>
    cases he : P.get x with
    | «open» | none =>
      have ha : P.at (.fst x) = none := by simp only [Row.at, he]
      have hb : P.at (.snd x) = none := by simp only [Row.at, he]
      simp only [here, ha, hb]; rfl
    | two a b => exact congr (congrArg Nat.add (free_at (by simp only [Row.at, he]))) (free_at (by simp only [Row.at, he]))

theorem opens_length (P : Pat Δ) : (opens P).length = P.wholes := by
  unfold opens Row.wholes
  rw [← List.countP_eq_length_filter, count_wholes]
  refine congrArg (fun f : (∀ {κ' : Kind}, Var Δ κ' → Nat) => sum f) ?_
  funext κ x
  cases κ with
  | bit => simp only [hereW]; cases P.get x; rfl
  | two => simp only [hereW, isOpen]; cases P.get x <;> rfl

/-- **The number of solutions**: a factor 2 for each free class, and 5 for each open unknown. -/
theorem count_names {cs : List (Con Δ)} {P : Pat Δ} (h : normal cs = some P) :
    ((Inputs.all Δ).countP fun ρ => cs.all (sat ρ)) = 2 ^ (names P).length * 5 ^ (opens P).length := by
  obtain ⟨hP, _, hf⟩ := normal_some h
  have hl : P.frees.length = 2 ^ P.bits * 5 ^ P.wholes := rows_length fun x => runs_length x (P.get x)
  rw [names_length, opens_length, ← hl, List.countP_eq_length_filter,
    ← List.length_map (as := P.frees) (f := fun ρ => P.inst (envOf ρ))]
  refine Nat.le_antisymm (length_le_of_mem ((Inputs.all_nodup Δ).sublist List.filter_sublist) fun ρ hρ => ?_)
    (length_le_of_mem ?_ fun ρ hρ => ?_)
  · exact List.mem_map.mpr ⟨P.pick ρ, pick_mem P ρ,
      (pick_agrees hP ρ).trans ((fits_iff P ρ).mp ((hf ρ).mp (List.mem_filter.mp hρ).2))⟩
  · exact List.pairwise_map.mpr
      ((rows_nodup fun x => runs_nodup x (P.get x)).imp_of_mem fun ha hb hn e => hn (frees_inj ha hb e))
  · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hρ
    exact List.mem_filter.mpr ⟨Inputs.mem_all _, (hf _).mpr (inst_fits hP _)⟩

end Cleap.REP57
