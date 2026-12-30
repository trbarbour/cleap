import Cleap.Bridge.REP174Words

/-!
# Cleap.Tests.REP174Rows: four rows give four words (step REP174)

`Cleap.Bridge.REP174Words` for four words, and what goes wrong without its conditions.

* **`four`**: four rows that show the views of an actual table are four global words. **`back`**: the words that made the views come back.
* `mixed`, `twice`, `nothing`: seven fields; equal words stay, and so do empty ones.
* **`three_not`**: with three fields a circle of comparisons shows all views, and there are no words. `round_refused`: with four it can't show any.
* **`absent_refused`**: a comparison with a field that isn't there. `both_refused`, `neither_refused`: both ways, and no way.
* **`singles_not`**: each question by itself has the right number of yes, but the words are others: the questions have to fit together.
-/

namespace Cleap.Trace.Obs.FieldsEnv.FromRows

open Minority (says Sees)

-- This instance would bring in the axiom of choice.
attribute [-instance] Fin.instLinearOrderPackage

/-- All fields. -/
abbrev all (n : Nat) : List (Fin n) := List.finRange n

/-- What the words say, as rows. -/
def rowsOf {n : Nat} (us : List (List (Fin n))) : List (Fin n × Fin n → Bool) := us.map fun w q => says q w

/-- What is left of the words without each field. -/
def views {n : Nat} (us : List (List (Fin n))) : Fin n → List (List (Fin n)) := fun m => us.map (without m)

/-- The words of the rows. -/
def words {n : Nat} (rows : List (Fin n × Fin n → Bool)) : List (List (Fin n)) := rows.map fun r => word r (all n)

/-- **Four rows, four words**: seven fields and four words left in each view. -/
theorem four {P : Fin 7 → List (List (Fin 7))} {rows : List (Fin 7 × Fin 7 → Bool)} (h : Parts 4 P (all 7)) (S : Shows P (all 7) rows) :
    Rest.Glues P (all 7) (words rows) ∧ (words rows).length = 4 := by
  have G := rows_glue h S (List.nodup_finRange 7) (by decide)
  refine ⟨G, ?_⟩
  have := (G.gives 0 (List.mem_finRange 0)).length_eq
  rw [List.length_map, h.size 0 (List.mem_finRange 0)] at this
  exact this.symm

/-- **The words come back from what they say.** -/
theorem back {n : Nat} {us : List (List (Fin n))} (hd : ∀ w ∈ us, w.Nodup) : words (rowsOf us) = us := by
  unfold words rowsOf
  rw [List.map_map]
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id us)
  exact word_says (List.nodup_finRange n) (hd w hw) fun x _ => List.mem_finRange x

/-! ## Examples -/

/-- Four different words. -/
theorem mixed : words (rowsOf [[], [3], [6, 1, 3, 5, 4], [5, 6, 0, 2, 1, 4, 3]]) = ([[], [3], [6, 1, 3, 5, 4], [5, 6, 0, 2, 1, 4, 3]] :
    List (List (Fin 7))) := by decide +kernel

/-- **Equal words stay**, each as often. -/
theorem twice : words (rowsOf [[2, 0], all 7, [2, 0], [2, 0]]) = [[2, 0], all 7, [2, 0], [2, 0]] := by decide +kernel

/-- No field is there in any of them. -/
theorem nothing : words (rowsOf [[], [], [], ([] : List (Fin 7))]) = [[], [], [], []] := by decide +kernel

/-- A field left out before or after. -/
theorem left_out : without 6 (word (fun q => says q [5, 6, 0, 2]) (all 7)) = word (fun q => says q [5, 6, 0, 2]) (without 6 (all 7)) ∧
    word (fun q => says q [5, 6, 0, 2]) (without 6 (all 7)) = [5, 0, 2] := by decide +kernel

/-! ## Controls -/

/-- All fields are there, `0` before `1`, `1` before `2`, `2` before `0`. All come before `3` and higher ones, which are in order. -/
def round {n : Nat} : Fin n × Fin n → Bool := fun q =>
  decide (q.1 = q.2) || if q.1.val < 3 ∧ q.2.val < 3 then decide (q.2.val = (q.1.val + 1) % 3) else decide (q.1.val < q.2.val)

/-- What is left of the circle without each of its three fields. -/
def arcs : Fin 3 → List (List (Fin 3)) := fun m => List.replicate 4 (if m = 0 then [1, 2] else if m = 1 then [2, 0] else [0, 1])

/-- **With three fields the theorem is false**: the views agree, four circles show them all, and there are no words. -/
theorem three_not : Parts 4 arcs (all 3) ∧ Shows arcs (all 3) (List.replicate 4 round) ∧ ¬ ∃ rs, Rest.Glues arcs (all 3) rs := by
  have same : ∀ i j : Fin 3, i ≠ j → (arcs i).map (without j) = (arcs j).map (without i) := by decide +kernel
  have there : ∀ m : Fin 3, (arcs m).length = 4 ∧ ∀ w ∈ arcs m, w.Nodup ∧ ∀ x ∈ w, x ≠ m := by decide +kernel
  refine ⟨⟨fun m _ => (there m).1, fun m _ w hw => ((there m).2 w hw).1, fun m _ w hw x hx => ⟨List.mem_finRange x, ((there m).2 w hw).2 x hx⟩,
    fun i _ j _ ne => .of_eq (same i j ne)⟩, (shows_iff List.mem_finRange).mpr fun m _ => ?_, ?_⟩
  · have : ∀ m : Fin 3, (arcs m).map (fun w => (ThreeExtra.pairs (without m (all 3))).map fun q => says q w) =
        (List.replicate 4 round).map fun r => (ThreeExtra.pairs (without m (all 3))).map fun q => r q := by decide +kernel
    exact .of_eq (this m)
  · rintro ⟨rs, G⟩
    -- A word of it would say what the circle says.
    have S := glues_shows G
    have one : ∀ w ∈ rs, ∀ m x y : Fin 3, m ≠ x → m ≠ y → says (x, y) w = round (x, y) := fun w hw m x y hx hy => by
      have h := (S m (List.mem_finRange m) [(x, y)] fun q hq => List.mem_singleton.mp hq ▸ ⟨hx, hy⟩).mem_iff.mpr
        (List.mem_map_of_mem (List.mem_map_of_mem hw))
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      have a : ∀ m x y : Fin 3, m ≠ x → m ≠ y → ∀ v ∈ arcs m, says (x, y) v = round (x, y) := by decide +kernel
      exact (List.cons.inj e).1.symm.trans (a m x y hx hy v hv)
    have len := (G.gives 0 (List.mem_finRange 0)).length_eq
    cases rs with
    | nil => cases len
    | cons w rs =>
      have o := one w List.mem_cons_self
      have L := lawful_word (xs := all 3) (G.clean w List.mem_cons_self).1
      have := L.trans 0 (List.mem_finRange _) 1 (List.mem_finRange _) 2 (List.mem_finRange _) (by decide) (by decide) (by decide)
        ((o 2 0 1 (by decide) (by decide)).trans rfl) ((o 0 1 2 (by decide) (by decide)).trans rfl)
      exact Bool.noConfusion (this.symm.trans ((o 1 0 2 (by decide) (by decide)).trans rfl))

/-- A row that isn't lawful is none of the rows that show views. -/
theorem refused {n k : Nat} {P : Fin n → List (List (Fin n))} {rows : List (Fin n × Fin n → Bool)} {r : Fin n × Fin n → Bool}
    (h₄ : 4 ≤ n) (h : Parts k P (all n)) (S : Shows P (all n) rows) (no : ¬ Lawful r (all n)) : r ∉ rows := fun hr =>
  no (lawful_of_shows S (List.nodup_finRange n) (by rwa [List.length_finRange]) h.nodup r hr)

/-- **A circle of comparisons is refused** from four fields on. Its word exists, but says something else. -/
theorem round_refused : ¬ Lawful (round (n := 4)) (all 4) ∧ ¬ Lawful (round (n := 7)) (all 7) ∧
    says (2, 0) (word round (all 7)) ≠ round (n := 7) (2, 0) := by decide +kernel

/-- `0` comes before `1`, but isn't there. -/
def absent : Fin 7 × Fin 7 → Bool := fun q => decide (q = (0, 1) ∨ q = (1, 1))

/-- **A comparison with a field that isn't there is refused.** The word leaves the field out. -/
theorem absent_refused : ¬ Lawful absent (all 7) ∧ word absent (all 7) = [1] := by decide +kernel

/-- Two fields that both come before the other. -/
theorem both_refused : ¬ Lawful (fun q => decide (q.1.val < 2 ∧ q.2.val < 2)) (all 7) := by decide +kernel

/-- Two fields that are there, and none comes first. -/
theorem neither_refused : ¬ Lawful (fun q => decide (q.1 = q.2 ∧ q.1.val < 2)) (all 7) := by decide +kernel

/-- Two words, and two others that give each question the same number of yes. -/
def crossed : List (List (Fin 5)) × List (List (Fin 5)) := ([[0, 1, 2, 3], [1, 0, 3, 2]], [[0, 1, 3, 2], [1, 0, 2, 3]])

/-- **One question at a time isn't enough**: all numbers of yes are right, but the words aren't those of the views. -/
theorem singles_not : (∀ q, (crossed.1.countP (says q)) = crossed.2.countP (says q)) ∧ words (rowsOf crossed.2) = crossed.2 ∧
    ¬ Shows (views crossed.1) (all 5) (rowsOf crossed.2) := by
  have count : ∀ x y, (crossed.1.countP (says (x, y))) = crossed.2.countP (says (x, y)) := by decide +kernel
  refine ⟨fun (x, y) => count x y, by decide +kernel, fun S => ?_⟩
  have h := (S 4 (List.mem_finRange 4) [(0, 1), (2, 3)] fun q hq => ?_).mem_iff (a := [true, true])
  · revert h; decide +kernel
  · rcases List.mem_cons.mp hq with rfl | hq
    · decide
    · rw [List.mem_singleton.mp hq]; decide

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.Lawful.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.Lawful.sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.says_has' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.says_has
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.says_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.says_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.put_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.put_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.mem_word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.mem_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.word_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.word_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.put_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.put_says
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.word_yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.word_yes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.says_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.says_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.word_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.word_says
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.word_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.word_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.local_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.local_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_of_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.lawful_of_shows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.perm_of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.perm_of_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.rows_glue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.rows_glue
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.glues_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.glues_shows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.look_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.look_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.Like.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.Like.sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.shows_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.shows_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.glued_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.glued_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.four
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.mixed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.mixed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.twice
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.nothing
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.left_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.left_out
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.three_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.three_not
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.refused
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.round_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.round_refused
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.absent_refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.absent_refused
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.both_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.both_refused
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.neither_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.neither_refused
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FromRows.singles_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FromRows.singles_not

end Cleap.Trace.Obs.FieldsEnv.FromRows
