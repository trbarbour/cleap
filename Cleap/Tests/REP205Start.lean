import Cleap.Tests.REP194Start

/-!
# Cleap.Tests.REP205Start: what the certificates of step REP205 are about

doc/trace/REP205.md; results in doc/reports/REPORT-REP205.md. The fields are `0` to `5`, and a table lacks `0, 1, 2, 3` and one list with five
fields. The words, their masks and the way that lessons are stored are those of step REP194, `Cleap.Tests.REP194Start`.

* `turn`: four ways to change words that keep `0, 1, 2, 3`: `4` and `5` change places, or all words are read backwards with `3, 2, 1, 0` for
  `0, 1, 2, 3`, or both. **`turns`**: a table stays a table.
* `course`: the search of `REP194Shared` for these. **`more`**: its lessons, some at a time. **`sets_right`**: the lists of each as one number.
-/

namespace Cleap.Tests.REP205

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Shared
open Absent (Word)
open REP150 (S₆ good₆)
open REP194 (wordOf words_at digit maskOf rowOf lessonAt allMatch)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Other names that keep `0, 1, 2, 3` -/

/-- Whether all words are read backwards, and `3, 2, 1, 0` take the place of `0, 1, 2, 3`. -/
def Back (t : Nat) : Prop := 2 ≤ t % 4

instance (t : Nat) : Decidable (Back t) := inferInstanceAs (Decidable (2 ≤ t % 4))

/-- The new name of each field. An odd number exchanges `4` and `5`. Only the first four numbers count, and then it starts again. -/
def names (t : Nat) : List Nat := (if Back t then [3, 2, 1, 0] else [0, 1, 2, 3]) ++ if t % 2 = 0 then [4, 5] else [5, 4]

/-- The new name of a field. Other numbers keep theirs. -/
def name (t x : Nat) : Nat := (names t).getD x x

/-- A word with the new names. -/
def turn (t : Nat) (w : Word) : Word := if Back t then (w.map (name t)).reverse else w.map (name t)

theorem name_big {t x : Nat} (ht : t < 12) (hx : 6 ≤ x) : name t x = x := by
  have l : (names t).length = 6 := (by decide : ∀ t < 12, (names t).length = 6) t ht
  unfold name
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem name_small {t x : Nat} (ht : t < 12) (hx : x < 6) : name t x < 6 ∧ name t (name t x) = x :=
  (by decide : ∀ t < 12, ∀ x < 6, name t x < 6 ∧ name t (name t x) = x) t ht x hx

theorem name_undo {t : Nat} (ht : t < 12) (x : Nat) : name t (name t x) = x := by
  by_cases hx : x < 6
  · exact (name_small ht hx).2
  · rw [name_big ht (Nat.le_of_not_lt hx), name_big ht (Nat.le_of_not_lt hx)]

theorem turn_turn {t : Nat} (ht : t < 12) (w : Word) : turn t (turn t w) = w := by
  have e : (w.map (name t)).map (name t) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => name_undo ht x).trans (List.map_id' w)
  unfold turn
  by_cases h : Back t
  · rw [ite_eq_left h, ite_eq_left h, List.map_reverse, e, List.reverse_reverse]
  · rw [ite_eq_right h, ite_eq_right h]; exact e

theorem turn_clean {t : Nat} (ht : t < 12) {w : Word} (hn : w.Nodup) (ho : ∀ x ∈ w, x ∈ List.range 6) :
    (turn t w).Nodup ∧ ∀ x ∈ turn t w, x ∈ List.range 6 := by
  have n : (w.map (name t)).Nodup := nodup_map hn fun x _ y _ e => by rw [← name_undo ht x, e, name_undo ht y]
  have o : ∀ x ∈ w.map (name t), x ∈ List.range 6 := fun _ h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (name_small ht (List.mem_range.mp (ho x hx))).1
  unfold turn
  by_cases h : ¬ Back t
  · rw [ite_eq_right h]; exact ⟨n, o⟩
  · rw [ite_eq_left (Decidable.of_not_not h)]; exact ⟨Bij.nodup_back.mpr n, fun x hx => o x (List.mem_reverse.mp hx)⟩

/-- **A table stays a table.** -/
theorem lacks_turn {t : Nat} (ht : t < 12) {ws : List Word} {q : Word} (S : Lacks ws [[0, 1, 2, 3], q] (List.range 6)) :
    Lacks (ws.map (turn t)) [[0, 1, 2, 3], turn t q] (List.range 6) := by
  have T := (S.map (f := name t) fun x y e => by rw [← name_undo ht x, e, name_undo ht y]).congr (ys := List.range 6) fun x => by
    rw [List.mem_map]
    refine ⟨fun ⟨y, hy, e⟩ => e ▸ List.mem_range.mpr (name_small ht (List.mem_range.mp hy)).1, fun h => ⟨name t x, ?_, ?_⟩⟩
    · exact List.mem_range.mpr (name_small ht (List.mem_range.mp h)).1
    · exact (name_small ht (List.mem_range.mp h)).2
  have p : turn t [0, 1, 2, 3] = [0, 1, 2, 3] := (by decide : ∀ t < 12, turn t [0, 1, 2, 3] = [0, 1, 2, 3]) t ht
  by_cases h : ¬ Back t
  · have e : turn t = List.map (name t) := funext fun w => ite_eq_right h
    rw [show [[0, 1, 2, 3], turn t q] = [[0, 1, 2, 3], q].map (turn t) by rw [List.map_cons, List.map_cons, p]; rfl, e]
    exact T
  · have e : turn t = fun w => (w.map (name t)).reverse := funext fun w => ite_eq_left (Decidable.of_not_not h)
    have M := T.mirror
    rw [List.map_map, List.map_map] at M
    rw [show [[0, 1, 2, 3], turn t q] = [[0, 1, 2, 3], q].map (turn t) by rw [List.map_cons, List.map_cons, p]; rfl, e]
    exact M

/-! ## The images

Lean writes a table with each word under each of the four changes, and the kernel compares it with the definition once. Step REP194 has the other tables. -/

section
open Lean Elab Term

/-- The words that begin with `w`, with `n` letters more at most, in the order of their numbers. -/
private meta def allWords : Nat → List Nat → List (List Nat)
  | 0, w => [w]
  | n + 1, w => w :: ((List.range 6).filter fun x => !w.contains x).flatMap fun x => allWords n (w ++ [x])

private meta def wordList : List (List Nat) := allWords 6 []

private meta def wordNumber : Std.HashMap (List Nat) Nat := .ofList (wordList.zip (List.range wordList.length))

/-- Digits of 11 bits, the lowest first. -/
private meta def imageTable : Nat := ((List.range 4).flatMap fun t => wordList.map fun w =>
  wordNumber[(if 2 ≤ t then List.reverse else id) (w.map fun x => if x < 4 then (if 2 ≤ t then 3 - x else x) else if t % 2 = 0 then x else 9 - x)]!).foldr
    (fun d n => n <<< 11 ||| d) 0

/-- Each word with each of the four changes. -/
elab "turned%" : term => return mkRawNatLit imageTable
end

/-- The number of a word with other names. -/
noncomputable def imageOf (t n : Nat) : Nat := digit turned% (Nat.add (Nat.mul 1957 (Nat.mod t 4)) n)

/-- Whether a part of the table is right. -/
noncomputable def images (t : Nat) : Bool := (List.range 1957).all fun n => Nat.beq (imageOf t n) (code S₆ (turn t (wordOf n)))

theorem images₀ : images 0 = true := by decide +kernel
theorem images₁ : images 1 = true := by decide +kernel
theorem images₂ : images 2 = true := by decide +kernel
theorem images₃ : images 3 = true := by decide +kernel

/-- Only the remainder counts. -/
theorem turn_mod (t : Nat) : turn t = turn (t % 4) := by
  have b : Back t ↔ Back (t % 4) := by unfold Back; rw [Nat.mod_mod]
  have n : names t = names (t % 4) := by
    unfold names
    rw [show t % 4 % 2 = t % 2 from Nat.mod_mod_of_dvd t (by decide)]
    by_cases h : Back t
    · rw [ite_eq_left h, ite_eq_left (b.mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (b.mpr h')]
  have n : name t = name (t % 4) := funext fun x => by unfold name; rw [n]
  funext w
  unfold turn
  rw [n]
  by_cases h : Back t
  · rw [ite_eq_left h, ite_eq_left (b.mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (b.mpr h')]

theorem images_right : ∀ t < 12, ∀ n < 1957, Nat.beq (imageOf t n) (code S₆ (turn t (wordOf n))) = true := fun t _ n hn => by
  have e : imageOf t n = imageOf (t % 4) n := by
    show digit turned% (Nat.add (Nat.mul 1957 (t % 4)) n) = digit turned% (Nat.add (Nat.mul 1957 (t % 4 % 4)) n)
    rw [Nat.mod_mod]
  rw [e, turn_mod]
  have go {i : Nat} (h : images i = true) := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e <;> rw [e]
  · exact go images₀
  · exact go images₁
  · exact go images₂
  · exact go images₃

/-! ## The course -/

/-- The search for a list of lessons. -/
noncomputable def course (data sets : Nat → Nat) : Course := ⟨S₆, wordOf, [0, 1, 2, 3], turn, id, data, sets, maskOf, rowOf, imageOf⟩

theorem right_ {data sets : Nat → Nat} (h : ∀ i, sets i = together ((course data sets).lists i)) : (course data sets).Right :=
  have R := REP194.right_ (data := data) (sets := sets) h
  { mask_ := R.mask_, rows := R.rows, sets := h, undo := fun _ => id,
    image := fun t ht n hn => Nat.eq_of_beq_eq_true (images_right t ht n hn) }

theorem turns {data sets : Nat → Nat} : (course data sets).Turns := fun t ht q hn ho ws S => by
  have b := turn_clean ht hn ho
  refine ⟨ws.map (turn t), lacks_turn ht S, word_of good₆ (by decide) b.1 b.2, fun v hv => ⟨?_, fun h => ?_⟩⟩
  · have v' := good₆.only v hv
    have c := turn_clean ht v'.1 v'.2.1
    exact word_of good₆ (by decide) c.1 c.2
  · exact List.mem_map.mpr ⟨_, h, turn_turn ht v⟩

/-- **Some more lessons.** -/
theorem more {data sets : Nat → Nat} {i k : Nat} {cs : List Nat} (hs : ∀ i, sets i = together ((course data sets).lists i))
    (h : (course data sets).teach i k cs = true) (old : ∀ j < i, (course data sets).Told j) : ∀ j < i + k, (course data sets).Told j :=
  Course.teach_sound (C := course data sets) good₆ (show S₆.xs.length ≤ S₆.long by decide) words_at turns (right_ hs)
    (show ([0, 1, 2, 3] : Word).Nodup by decide) (show ∀ x ∈ ([0, 1, 2, 3] : Word), x ∈ S₆.xs by decide) rfl old h

/-- The lists of a lesson don't depend on what is absent, so step REP194 has shown this. -/
theorem sets_right {l : List (List (List (Nat × Nat)))} (h : ∀ x ∈ l, allMatch x = true) (i : Nat) :
    (lessonAt l i).2 = together ((course (fun i => (lessonAt l i).1) fun i => (lessonAt l i).2).lists i) := REP194.sets_right h i

end Cleap.Tests.REP205
