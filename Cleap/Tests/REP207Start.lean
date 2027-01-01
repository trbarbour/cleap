import Cleap.Tests.REP194Start

/-!
# Cleap.Tests.REP207Start: what the certificates of step REP207 are about

doc/trace/REP207.md; results in doc/reports/REPORT-REP207.md. The fields are `0` to `5`, and a table lacks `0, 1, 2, 3, 4` and one list with the
same five fields.

* `turn`: the one way to change words that keeps `0, 1, 2, 3, 4`: all words are read backwards, and the field `x` gets the name `4 - x`.
  **`turns`**: a table stays a table.
* `course`: the search of `REP194Shared` for these, with the words and tables of step REP194. **`more`**: its lessons, some at a time.
-/

namespace Cleap.Tests.REP207

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Shared
open Absent (Word)
open REP150 (S₆ good₆)
open REP194 (wordOf words_at maskOf rowOf masks_right rows_right digit nth nth_or of_all)

set_option Elab.async false
set_option maxRecDepth 100000

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## Backwards -/

/-- The new name of a field. `5` and other numbers keep theirs. -/
def name (x : Nat) : Nat := if x < 5 then 4 - x else x

/-- A word read backwards, with the new names. -/
def flip (w : Word) : Word := (w.map name).reverse

/-- Number 1 is `flip`, and the others change nothing. -/
def turn (t : Nat) (w : Word) : Word := if t = 1 then flip w else w

theorem name_name (x : Nat) : name (name x) = x := by
  unfold name
  by_cases h : x < 5
  · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right h, ite_eq_right h]

theorem name_lt {x : Nat} (h : x < 6) : name x < 6 := (by decide : ∀ x < 6, name x < 6) x h

theorem name_one (x y : Nat) (e : name x = name y) : x = y := by rw [← name_name x, e, name_name y]

theorem flip_flip (w : Word) : flip (flip w) = w := by
  unfold flip
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x _ => name_name x).trans (List.map_id' w)

theorem flip_clean {w : Word} (hn : w.Nodup) (ho : ∀ x ∈ w, x ∈ List.range 6) : (flip w).Nodup ∧ ∀ x ∈ flip w, x ∈ List.range 6 :=
  ⟨Bij.nodup_back.mpr (nodup_map hn fun x _ y _ => name_one x y), fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact List.mem_range.mpr (name_lt (List.mem_range.mp (ho y hy)))⟩

/-- **A table stays a table.** -/
theorem lacks_flip {ws : List Word} {q : Word} (S : Lacks ws [List.range 5, q] (List.range 6)) :
    Lacks (ws.map flip) [List.range 5, flip q] (List.range 6) := by
  have T := (S.map (f := name) name_one).congr (ys := List.range 6) fun x => by
    rw [List.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ List.mem_range.mpr (name_lt (List.mem_range.mp hy)),
      fun h => ⟨name x, List.mem_range.mpr (name_lt (List.mem_range.mp h)), name_name x⟩⟩
  have M := T.mirror
  rw [List.map_map, List.map_map] at M
  rw [show [List.range 5, flip q] = [List.range 5, q].map flip by
    rw [List.map_cons, List.map_cons, show flip (List.range 5) = List.range 5 by decide]; rfl]
  exact M

/-! ## The course -/

section
open Lean Elab Term

private meta def allWords : Nat → List Nat → List (List Nat)
  | 0, w => [w]
  | n + 1, w => w :: ((List.range 6).filter fun x => !w.contains x).flatMap fun x => allWords n (w ++ [x])

private meta def flipTable : Nat :=
  let l := (allWords 6 []).toArray
  let number : Std.HashMap (List Nat) Nat := .ofList (l.toList.zip (List.range l.size))
  l.toList.foldr (fun w n => n <<< 11 ||| number[(w.map fun x => if x < 5 then 4 - x else x).reverse]!) 0

/-- The number of each word after `flip`, in digits of 11 bits. -/
elab "flips%" : term => return mkRawNatLit flipTable
end

/-- The number of a word with other names. -/
noncomputable def imageOf (t n : Nat) : Nat := when% (Nat.beq t 1) (digit flips% n) n

theorem flips_right : ((List.range 1957).all fun n => Nat.beq (digit flips% n) (code S₆ (flip (wordOf n)))) = true := by decide +kernel

/-- The search for a list of lessons. -/
noncomputable def course (data sets : Nat → Nat) : Course := ⟨S₆, wordOf, List.range 5, turn, id, data, sets, maskOf, rowOf, imageOf⟩

theorem image_right (t n : Nat) (hn : n < 1957) : imageOf t n = code S₆ (turn t (wordOf n)) := by
  unfold imageOf turn
  by_cases h : t = 1
  · rw [h, ite_eq_left rfl]
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp flips_right n (List.mem_range.mpr hn))
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)]
    exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp REP194.fine n (List.mem_range.mpr hn))).1).symm

theorem right_ {data sets : Nat → Nat} (h : ∀ i, sets i = together ((course data sets).lists i)) : (course data sets).Right where
  mask_ n hn := Nat.eq_of_beq_eq_true (List.all_eq_true.mp masks_right n (List.mem_range.mpr hn))
  rows := (REP194.right_ (data := fun _ => 1) (sets := fun _ => 0) fun _ =>
    (by decide +kernel : 0 = together ((REP194.course (fun _ => 1) fun _ => 0).lists 0))).rows
  image t _ n hn := image_right t n hn
  undo _ h := h
  sets := h

theorem turns {data sets : Nat → Nat} : (course data sets).Turns := fun t _ q hn ho ws S => by
  show ∃ ws', Lacks ws' [List.range 5, turn t q] (List.range 6) ∧ turn t q ∈ S₆.words ∧
    ∀ v ∈ S₆.words, turn t v ∈ S₆.words ∧ (turn t v ∈ ws → v ∈ ws')
  unfold turn
  by_cases h : t = 1
  · simp only [ite_eq_left h]
    have b := flip_clean hn ho
    refine ⟨ws.map flip, lacks_flip S, word_of good₆ (by decide) b.1 b.2, fun v hv => ⟨?_, fun h => ?_⟩⟩
    · have v' := good₆.only v hv
      have c := flip_clean v'.1 v'.2.1
      exact word_of good₆ (by decide) c.1 c.2
    · exact List.mem_map.mpr ⟨_, h, flip_flip v⟩
  · simp only [ite_eq_right h]
    exact ⟨ws, S, word_of good₆ (by decide) hn ho, fun v hv => ⟨hv, id⟩⟩

/-- **Some more lessons.** -/
theorem more {data sets : Nat → Nat} {i k : Nat} {cs : List Nat} (hs : ∀ i, sets i = together ((course data sets).lists i))
    (h : (course data sets).teach i k cs = true) (old : ∀ j < i, (course data sets).Told j) : ∀ j < i + k, (course data sets).Told j :=
  Course.teach_sound (C := course data sets) good₆ (show S₆.xs.length ≤ S₆.long by decide) words_at turns (right_ hs)
    (show (List.range 5).Nodup by decide) (show ∀ x ∈ List.range 5, x ∈ S₆.xs by decide) rfl old h

/-- **The number of a lesson's lists is right** if it was right for step REP194, since neither needs the absent lists. -/
theorem sets_right {l : List (List (List (Nat × Nat)))} (h : ∀ x ∈ l, REP194.allMatch x = true) (i : Nat) :
    (REP194.lessonAt l i).2 =
      together ((course (fun i => (REP194.lessonAt l i).1) fun i => (REP194.lessonAt l i).2).lists i) := REP194.sets_right h i

end Cleap.Tests.REP207
