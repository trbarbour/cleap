import Cleap.Bridge.REP185AStates

/-!
# Cleap.Bridge.REP185ARoute: patterns as numbers (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md. The graph of `REP185AStates` has 4,096 patterns to follow, a second
each with lists for the patterns. This module has a number for a pattern: bit `x + 7 * j` says whether list `j` has letter `x`.

* `decode`, `turn`, **`decode_turn`**: the pattern of a number, and other names for the letters.
* `route`, **`route_sound`**: whether all ways from a state end in searches. Numbers are worked out before they are used, so the kernel meets
  the same ones again and does each only once. Quick tests on numbers choose what is worth a try, and only the choice is checked with the
  definitions of `REP185AStates`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare

open Absent (Word)

/-- The pattern of a number. -/
def decode (c : Nat) : Pattern := seven.map fun x => [0, 1, 2].map fun j => c.testBit (x + 7 * j)

/-- The bits of one letter, for the letter 0. -/
abbrev column : Nat := 16513

/-- The number of the pattern under other names, from the new letter `i` on. -/
noncomputable def turnFrom (c : Nat) (ρ : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun x _ next i => Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight c x) column) i) (next (Nat.succ i))) ρ

noncomputable def turn (c : Nat) (ρ : List Nat) : Nat := turnFrom c ρ 0

theorem column_bit : ∀ i < 7, ∀ k < 7, ∀ j < 3, k ≤ i + 7 * j → column.testBit (i + 7 * j - k) = decide (i = k) := by decide

theorem column_low : ∀ i < 7, ∀ j < 3, ∀ j' < 3, i + 7 * j < 7 * j' → column.testBit (i + 7 * j) = true → i = 0 := by decide

theorem turnFrom_bit {c i j : Nat} (hi : i < 7) (hj : j < 3) : ∀ {ρ : List Nat} {k : Nat}, k + ρ.length = 7 →
    (turnFrom c ρ k).testBit (i + 7 * j) = (decide (k ≤ i) && c.testBit (ρ.getD (i - k) 0 + 7 * j))
  | [], k, h => by
    have : ¬ k ≤ i := by rw [List.length_nil] at h; omega
    rw [decide_eq_false this]; exact Nat.zero_testBit _
  | x :: ρ, k, h => by
    have h : k + 1 + ρ.length = 7 := by rw [List.length_cons] at h; omega
    show (((c >>> x &&& column) <<< k) ||| turnFrom c ρ (k + 1)).testBit (i + 7 * j) = _
    rw [Nat.testBit_or, turnFrom_bit hi hj h, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases e : i = k
    · subst e
      rw [column_bit i hi i hi j hj (Nat.le_add_right _ _), decide_eq_true (rfl : i = i), decide_eq_true (Nat.le_add_right i _ : i + 7 * j ≥ i),
        decide_eq_false (Nat.not_succ_le_self i), decide_eq_true (Nat.le_refl i), Nat.sub_self, Nat.add_sub_cancel_left]
      show ((true && (c.testBit (x + 7 * j) && true)) || (false && _)) = (true && c.testBit (x + 7 * j))
      cases c.testBit (x + 7 * j) <;> rfl
    · have first : (decide (i + 7 * j ≥ k) && (c.testBit (x + (i + 7 * j - k)) && column.testBit (i + 7 * j - k))) = false := by
        by_cases l : k ≤ i + 7 * j
        · rw [column_bit i hi k (by omega) j hj l, decide_eq_false e, Bool.and_false, Bool.and_false]
        · rw [decide_eq_false l]; rfl
      rw [first, Bool.false_or]
      by_cases l : k ≤ i
      · obtain ⟨d, rfl⟩ : ∃ d, i = k + 1 + d := ⟨i - (k + 1), by omega⟩
        rw [decide_eq_true l, decide_eq_true (by omega : k + 1 ≤ k + 1 + d), Nat.add_sub_cancel_left, show k + 1 + d - k = d + 1 by omega]
        rfl
      · rw [decide_eq_false l, decide_eq_false (by omega : ¬ k + 1 ≤ i), Bool.false_and, Bool.false_and]

theorem decode_at {c x : Nat} (hx : x < 7) : (decode c).getD x [] = [0, 1, 2].map fun j => c.testBit (x + 7 * j) := by
  have h : x < (decode c).length := by unfold decode; rw [List.length_map, List.length_range]; exact hx
  rw [← List.getElem_eq_getD (h := h)]
  exact (List.getElem_map _).trans (by rw [List.getElem_range])

/-- **Other names.** -/
theorem decode_turn {c : Nat} {ρ : List Nat} (h : ρ.Perm seven) : decode (turn c ρ) = after (decode c) ρ := by
  have hl : ρ.length = 7 := h.length_eq
  have e : ρ = seven.map (ρ.getD · 0) := by
    refine List.ext_getElem (by rw [List.length_map, hl]; rfl) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range]
    exact List.getElem_eq_getD (h := h₁) 0
  have small : ∀ i < 7, ρ.getD i 0 < 7 := fun i hi => by
    rw [← List.getElem_eq_getD (h := hl ▸ hi)]
    exact List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))
  have a : after (decode c) ρ = seven.map fun i => (decode c).getD (ρ.getD i 0) [] :=
    (congrArg (after (decode c)) e).trans List.map_map
  rw [a]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [decode_at (small i hi)]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  refine (turnFrom_bit hi hj ((Nat.zero_add _).trans hl)).trans ?_
  rw [decide_eq_true (Nat.zero_le i), Bool.true_and, Nat.sub_zero]

/-! ## Presences as numbers -/

/-- Which of the three lists have a letter, from a number below 8. -/
def bits (m : Nat) : List Bool := [0, 1, 2].map m.testBit

/-- The number of the pattern with these presences. -/
noncomputable def encode (ms : List Nat) : Nat := List.rec 0 (fun m _ s => Nat.lor
  (Nat.lor (Nat.land m 1) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight m 1) 1) 7) (Nat.shiftLeft (Nat.shiftRight m 2) 14))) (Nat.shiftLeft s 1)) ms

theorem encode_bit : ∀ {ms : List Nat}, ms.length ≤ 7 → (∀ m ∈ ms, m < 8) → ∀ {i j : Nat}, i < 7 → j < 3 →
    (encode ms).testBit (i + 7 * j) = (ms.getD i 0).testBit j
  | [], _, _, i, j, _, _ => (Nat.zero_testBit _).trans (Nat.zero_testBit _).symm
  | m :: ms, hl, h, i, j, hi, hj => by
    have first : ∀ m < 8, ∀ i < 7, ∀ j < 3, ((m &&& 1) ||| (((m >>> 1 &&& 1) <<< 7) ||| ((m >>> 2) <<< 14))).testBit (i + 7 * j) =
      (decide (i = 0) && m.testBit j) := by decide
    show (((m &&& 1) ||| (((m >>> 1 &&& 1) <<< 7) ||| ((m >>> 2) <<< 14))) ||| (encode ms <<< 1)).testBit (i + 7 * j) = _
    rw [Nat.testBit_or, first m (h m (.head _)) i hi j hj, Nat.testBit_shiftLeft]
    have hl : ms.length ≤ 6 := Nat.le_of_succ_le_succ hl
    have ih {i j : Nat} := @encode_bit ms (Nat.le_succ_of_le hl) (fun m hm => h m (.tail _ hm)) i j
    match i, j with
    | i + 1, j =>
      rw [decide_eq_false (Nat.succ_ne_zero i), decide_eq_true (by omega : i + 1 + 7 * j ≥ 1), show i + 1 + 7 * j - 1 = i + 7 * j by omega,
        ih (by omega) hj, Bool.false_and, Bool.false_or, Bool.true_and]
      rfl
    | 0, 0 => exact Bool.or_false _
    | 0, j + 1 =>
      have e : (encode ms).testBit (0 + 7 * (j + 1) - 1) = false := by
        rw [show 0 + 7 * (j + 1) - 1 = 6 + 7 * j by omega, ih (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
        exact Nat.zero_testBit _
      rw [e, Bool.and_false, Bool.or_false]; rfl

theorem decode_encode {ms : List Nat} (hl : ms.length = 7) (h : ∀ m ∈ ms, m < 8) : decode (encode ms) = ms.map bits := by
  have e : ms = seven.map (ms.getD · 0) := by
    refine List.ext_getElem (by rw [List.length_map, hl]; rfl) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range]
    exact List.getElem_eq_getD (h := h₁) 0
  refine Eq.trans ?_ (congrArg (List.map bits) e).symm
  rw [List.map_map]
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have hj : j < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  exact encode_bit (Nat.le_of_eq hl) h (List.mem_range.mp hi) hj

/-! ## The ways -/

/-- `f` for a number that the kernel works out first. -/
noncomputable def forced (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem forced_eq {f : Nat → Bool} : ∀ {n : Nat}, forced n f = f n
  | 0 | _ + 1 => rfl

/-- Whether there is one with this. -/
noncomputable def one {β : Type} (f : β → Bool) (l : List β) : Bool := List.rec false (fun x _ r => Bool.rec r true (f x)) l

theorem of_one {β : Type} {f : β → Bool} : ∀ {l : List β}, one f l = true → ∃ x ∈ l, f x = true
  | [], h => nomatch h
  | x :: l, h => by
    have h : (Bool.rec (one f l) true (f x) : Bool) = true := h
    cases e : f x with
    | true => exact ⟨x, .head _, e⟩
    | false => rw [e] at h; obtain ⟨y, hy, h⟩ := of_one h; exact ⟨y, .tail _ hy, h⟩

noncomputable def every {β : Type} (f : β → Bool) (l : List β) : Bool := List.rec true (fun x _ r => Bool.rec false r (f x)) l

theorem of_every {β : Type} {f : β → Bool} : ∀ {l : List β}, every f l = true → ∀ x ∈ l, f x = true
  | x :: l, h, y, hy => by
    have h : (Bool.rec false (every f l) (f x) : Bool) = true := h
    cases e : f x with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact (List.mem_cons.mp hy).elim (fun c => c ▸ e) (of_every h y)

/-- List `j` of a pattern, one bit for each letter. -/
noncomputable def listOf (c j : Nat) : Nat := Nat.land (Nat.shiftRight c (Nat.mul 7 j)) 127

/-- Letters as a set. -/
noncomputable def setOf (l : List Nat) : Nat := List.rec 0 (fun x _ s => Nat.lor (bit x) s) l

/-- The lists without the letter `y`, two bits for each possible list that say how often it is there. -/
noncomputable def lacking (c y : Nat) : Nat :=
  (fun f => Nat.add (f 0) (Nat.add (f 1) (f 2))) fun j => (fun r => Bool.rec (bit (Nat.mul 2 r)) 0 (Nat.testBit r y)) (listOf c j)

/-- The same number for the lists of a search. -/
noncomputable def Lesson.key (l : Lesson) : Nat := List.rec 0 (fun a _ s => Nat.add (bit (Nat.mul 2 (setOf a))) s) l.lists

/-- Whether a step is worth a try: whether its letter `guard` is a field of all lists, and, as `free` says, each list has a letter outside of
the step's letters. Nothing relies on it. -/
noncomputable def Way.good (w : Way) (c : Nat) : Bool :=
  Bool.rec false ((fun Y => every (fun j => Nat.blt 0 (Nat.land (listOf c j) (Nat.sub 127 Y))) [0, 1, 2]) (setOf w.letters))
    (bif Nat.blt w.guard 7 then Nat.beq (Nat.land (Nat.shiftRight c w.guard) column) column else bif Nat.beq w.guard 7 then true else
      Nat.beq (Nat.land (listOf c 0) (Nat.land (listOf c 1) (listOf c 2))) 1)

/-- **Whether all ways from a state with this pattern end in searches.** -/
noncomputable def route (node : Nat → Node) (lesson : Nat → Lesson) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) fun _ next i c => (fun N => one (fun σ => forced (turn c σ.1) fun c =>
    Bool.rec (one (fun w => Bool.rec false (Bool.rec false (every (fun k => forced k.1 fun i => forced (turn c k.2.1) fun c => next i c) w.kids)
        (free (decode c) w.letters)) (w.good c)) N.ways)
      true (one (fun l => Bool.rec false ((lesson l).fits (decode c)) (Nat.beq (lacking c (lesson l).gap) (lesson l).key)) N.lessons)) N.names) (node i)

theorem both {a b : Bool} (h : (Bool.rec false b a : Bool) = true) : b = true := by
  cases a with | true => exact h | false => cases h

/-- **Then no table has the pattern** and the words of the state. -/
theorem route_sound {node : Nat → Node} {lesson : Nat → Lesson}
    (hn : ∀ i, ∀ σ ∈ (node i).names, σ.1.Perm seven ∧ ∀ p, Is (node i).words p → Is (node i).words (after p σ.1))
    (hl : ∀ i, ∀ l ∈ (node i).lessons, ∀ p, (lesson l).fits p = true → ¬ Is (node i).words p)
    (hw : ∀ i, ∀ w ∈ (node i).ways, ∀ p, free p w.letters = true → Is (node i).words p →
      ∃ k ∈ w.kids, k.2.1.Perm seven ∧ Is (node k.1).words (after p k.2.1)) :
    ∀ n i c, route node lesson n i c = true → ¬ Is (node i).words (decode c)
  | 0, _, _, h, _ => nomatch h
  | n + 1, i, c, h, I => by
    obtain ⟨σ, hσ, h⟩ := of_one h
    rw [forced_eq] at h
    have I := (hn i σ hσ).2 _ I
    rw [← decode_turn (hn i σ hσ).1] at I
    revert h I
    generalize turn c σ.1 = c
    intro h I
    cases e : one (fun l => Bool.rec false ((lesson l).fits (decode c)) (Nat.beq (lacking c (lesson l).gap) (lesson l).key)) (node i).lessons with
    | true =>
      obtain ⟨l, h₁, h⟩ := of_one e
      exact hl i l h₁ _ (both h) I
    | false =>
      rw [e] at h
      obtain ⟨w, h₁, h⟩ := of_one h
      have h := both h
      cases f : free (decode c) w.letters with
      | false => rw [f] at h; cases h
      | true =>
        rw [f] at h
        obtain ⟨k, hk, hρ, J⟩ := hw i w h₁ _ f I
        have h := of_every h k hk
        rw [forced_eq, forced_eq] at h
        rw [← decode_turn hρ] at J
        exact route_sound hn hl hw n k.1 _ h J

end Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare
