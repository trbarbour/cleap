import Cleap.Bridge.REP194Shared
import Cleap.Tests.REP150Data

/-!
# Cleap.Tests.REP194Start: what the certificates of step REP194 are about

doc/trace/REP194.md; results in doc/reports/REPORT-REP194.md. The fields are `0` to `5`, and a table lacks `0, 1, 2` and one list with five fields.

* `wordOf`, **`words_at`**: the word with a number.
* `turn`: twelve ways to change words that keep `0, 1, 2`: other names for `3, 4, 5`, and all words read backwards with `0` and `2` exchanged.
  **`turns`**: a table stays a table.
* `course`: the search of `REP194Shared` for these. **`more`**: its lessons, some at a time.
* `packed%`, `lessons%`: how certificates and lessons are stored, as text with six bits for each character.
-/

namespace Cleap.Tests.REP194

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Shared
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The words -/

/-- The word with a number: its first letter is the `(n - 1) / k`-th of `xs`, and so on. -/
noncomputable def unrank (ks : List Nat) : Word → Nat → Word :=
  List.rec (fun _ _ => []) (fun k _ next xs n => when% (Nat.beq n 0) []
    ((fun q => xs.getD q 0 :: next (xs.eraseIdx q) (Nat.mod (Nat.pred n) k)) (Nat.div (Nat.pred n) k))) ks

/-- The words over six fields. -/
noncomputable def wordOf (n : Nat) : Word := unrank [326, 65, 16, 5, 2, 1] (List.range 6) n

theorem fine : ((List.range 1957).all fun n => (fun w => Nat.beq (code S₆ w) n && (List.all w (Nat.blt · 6) && decide w.Nodup)) (wordOf n)) = true := by
  decide +kernel

/-- **These are all words**, each at its place. -/
theorem words_at (n : Nat) (hn : n < S₆.size) : S₆.words[n]? = some (wordOf n) := by
  obtain ⟨c, f⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fine n (List.mem_range.mpr hn))
  obtain ⟨o, p⟩ := Bool.and_eq_true_iff.mp f
  have m : wordOf n ∈ S₆.words := word_of good₆ (by decide) (of_decide_eq_true p) fun x hx =>
    List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))
  have c : S₆.code (wordOf n) = n := code_eq.symm.trans (Nat.eq_of_beq_eq_true c)
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp m
  have e : S₆.words[i]? = some (wordOf n) := List.getElem?_eq_some_iff.mpr ⟨hi, e⟩
  exact (Learn.code_at good₆ e).symm.trans c ▸ e

/-! ## Other names that keep `0, 1, 2` -/

/-- The new name of each field. From 6 on, `0` and `2` are exchanged. -/
def names (t : Nat) : List Nat := (if t < 6 then [0, 1, 2] else [2, 1, 0]) ++
  [[3, 4, 5], [3, 5, 4], [4, 3, 5], [4, 5, 3], [5, 3, 4], [5, 4, 3]].getD (t % 6) []

/-- The new name of a field. Other numbers keep theirs. -/
def name (t x : Nat) : Nat := (names t).getD x x

/-- A word with the new names. From 6 on, it is also read backwards. -/
def turn (t : Nat) (w : Word) : Word := if t < 6 then w.map (name t) else (w.map (name t)).reverse

/-- What undoes it: only the two rotations of `3, 4, 5` don't undo themselves. -/
def undo (t : Nat) : Nat := if t % 6 = 3 then t + 1 else if t % 6 = 4 then t - 1 else t


theorem name_big {t x : Nat} (ht : t < 12) (hx : 6 ≤ x) : name t x = x := by
  have l : (names t).length = 6 := (by decide : ∀ t < 12, (names t).length = 6) t ht
  unfold name
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem name_small {t x : Nat} (ht : t < 12) (hx : x < 6) : name t x < 6 ∧ name (undo t) (name t x) = x ∧ name t (name (undo t) x) = x :=
  (by decide : ∀ t < 12, ∀ x < 6, name t x < 6 ∧ name (undo t) (name t x) = x ∧ name t (name (undo t) x) = x) t ht x hx

theorem undo_lt {t : Nat} (ht : t < 12) : undo t < 12 := (by decide : ∀ t < 12, undo t < 12) t ht

theorem undo_same {t : Nat} (ht : t < 12) : undo t < 6 ↔ t < 6 := (by decide : ∀ t < 12, (undo t < 6 ↔ t < 6)) t ht

theorem name_undo {t : Nat} (ht : t < 12) (x : Nat) : name (undo t) (name t x) = x := by
  by_cases hx : x < 6
  · exact (name_small ht hx).2.1
  · rw [name_big ht (Nat.le_of_not_lt hx), name_big (undo_lt ht) (Nat.le_of_not_lt hx)]

theorem undo_turn {t : Nat} (ht : t < 12) (w : Word) : turn (undo t) (turn t w) = w := by
  have e : (w.map (name t)).map (name (undo t)) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => name_undo ht x).trans (List.map_id' w)
  unfold turn
  by_cases h : t < 6
  · rw [ite_eq_left h, ite_eq_left ((undo_same ht).mpr h)]; exact e
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((undo_same ht).mp h'), List.map_reverse, e, List.reverse_reverse]

theorem turn_clean {t : Nat} (ht : t < 12) {w : Word} (hn : w.Nodup) (ho : ∀ x ∈ w, x ∈ List.range 6) :
    (turn t w).Nodup ∧ ∀ x ∈ turn t w, x ∈ List.range 6 := by
  have n : (w.map (name t)).Nodup := nodup_map hn fun x _ y _ e => by rw [← name_undo ht x, e, name_undo ht y]
  have o : ∀ x ∈ w.map (name t), x ∈ List.range 6 := fun _ h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (name_small ht (List.mem_range.mp (ho x hx))).1
  unfold turn
  by_cases h : t < 6
  · rw [ite_eq_left h]; exact ⟨n, o⟩
  · rw [ite_eq_right h]; exact ⟨Bij.nodup_back.mpr n, fun x hx => o x (List.mem_reverse.mp hx)⟩

/-- **A table stays a table.** -/
theorem lacks_turn {t : Nat} (ht : t < 12) {ws : List Word} {q : Word} (S : Lacks ws [[0, 1, 2], q] (List.range 6)) :
    Lacks (ws.map (turn t)) [[0, 1, 2], turn t q] (List.range 6) := by
  have T := (S.map (f := name t) fun x y e => by rw [← name_undo ht x, e, name_undo ht y]).congr (ys := List.range 6) fun x => by
    rw [List.mem_map]
    refine ⟨fun ⟨y, hy, e⟩ => e ▸ List.mem_range.mpr (name_small ht (List.mem_range.mp hy)).1, fun h => ⟨name (undo t) x, ?_, ?_⟩⟩
    · exact List.mem_range.mpr (name_small (undo_lt ht) (List.mem_range.mp h)).1
    · exact (name_small ht (List.mem_range.mp h)).2.2
  have p : turn t [0, 1, 2] = [0, 1, 2] := (by decide : ∀ t < 12, turn t [0, 1, 2] = [0, 1, 2]) t ht
  by_cases h : t < 6
  · have e : turn t = List.map (name t) := funext fun w => ite_eq_left h
    rw [show [[0, 1, 2], turn t q] = [[0, 1, 2], q].map (turn t) by rw [List.map_cons, List.map_cons, p]; rfl, e]
    exact T
  · have e : turn t = fun w => (w.map (name t)).reverse := funext fun w => ite_eq_right h
    have M := T.mirror
    rw [List.map_map, List.map_map] at M
    rw [show [[0, 1, 2], turn t q] = [[0, 1, 2], q].map (turn t) by rw [List.map_cons, List.map_cons, p]; rfl, e]
    exact M

/-! ## Tables

Working out the masks of all words takes the kernel twenty seconds. So Lean writes three tables as numbers when it reads this file, and the kernel
compares them with their definitions once. -/

section
open Lean Elab Term

/-- The words that begin with `w`, with `n` letters more at most, in the order of their numbers. -/
private meta def allWords : Nat → List Nat → List (List Nat)
  | 0, w => [w]
  | n + 1, w => w :: ((List.range 6).filter fun x => !w.contains x).flatMap fun x => allWords n (w ++ [x])

private meta def wordList : Array (List Nat) := (allWords 6 []).toArray

private meta def wordNumber : Std.HashMap (List Nat) Nat := .ofList (wordList.toList.zip (List.range wordList.size))

/-- Digits of 11 bits, the lowest first. -/
private meta def joined (ds : List Nat) : Nat := ds.foldr (fun d n => n <<< 11 ||| d) 0

private meta def askTable : Nat :=
  joined <| wordList.toList.flatMap fun w => (List.range 6).map fun m => wordNumber[m :: w.filter (· != m)]!

private meta def serverTable : Nat := joined <| wordList.toList.flatMap fun
  | [] => List.replicate 7 0
  | m :: u =>
    let l := (u :: (List.range (u.length + 1)).map fun i => u.take i ++ m :: u.drop i).map fun v => wordNumber[v]! + 1
    l ++ List.replicate (7 - l.length) 0

private meta def imageTable : Nat := joined <| (List.range 12).flatMap fun t =>
  let p := [[3, 4, 5], [3, 5, 4], [4, 3, 5], [4, 5, 3], [5, 3, 4], [5, 4, 3]][t % 6]!
  let f := fun x => if x < 3 then (if t < 6 then x else 2 - x) else p[x - 3]!
  wordList.toList.map fun w => wordNumber[if t < 6 then w.map f else (w.map f).reverse]!

/-- The six demands of each word. -/
elab "asks%" : term => return mkRawNatLit askTable

/-- The words that serve each demand, each number one more, and `0` after them. -/
elab "servers%" : term => return mkRawNatLit serverTable

/-- Each word with each of the twelve names. -/
elab "images%" : term => return mkRawNatLit imageTable
end

/-- A digit. -/
noncomputable def digit (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 11 i)) 2047

/-- The mask of a word. -/
noncomputable def maskOf (n : Nat) : Nat := (fun T => List.rec (bit (Nat.add 1957 n)) (fun k _ s => Nat.lor (bit (digit T k)) s) [0, 1, 2, 3, 4, 5])
  (Nat.land (Nat.shiftRight asks% (Nat.mul 66 n)) 0x3ffffffffffffffff)

/-- The masks of the words that serve a demand. -/
noncomputable def rowOf (n : Nat) : List Nat := when% (Nat.blt n 1957) (when% (Nat.beq n 0) [0]
  ((fun T => List.rec [] (fun k _ l => (fun d => when% (Nat.beq d 0) l (Several.forced maskOf (Nat.pred d) :: l)) (digit T k)) [0, 1, 2, 3, 4, 5, 6])
    (Nat.land (Nat.shiftRight servers% (Nat.mul 77 n)) 0x1fffffffffffffffffff))) [0]

/-- The number of a word with other names. -/
noncomputable def imageOf (t n : Nat) : Nat := digit images% (Nat.add (Nat.mul 1957 t) n)

theorem masks_right : ((List.range 1957).all fun n => Nat.beq (maskOf n) (mask S₆ (wordOf n))) = true := by decide +kernel

/-- Whether 700 rows from `i` on are right, as far as there are words. -/
noncomputable def rowsFrom (i : Nat) : Bool := (List.range 700).all fun n =>
  when% (Nat.blt (i + n) 1957) (Absent.same (rowOf (i + n)) (row S₆ wordOf (i + n))) true

theorem rows₀ : rowsFrom 0 = true := by decide +kernel
theorem rows₁ : rowsFrom 700 = true := by decide +kernel
theorem rows₂ : rowsFrom 1400 = true := by decide +kernel

theorem rows_right : ∀ n < 1957, Absent.same (rowOf n) (row S₆ wordOf n) = true := fun n hn => by
  have go {i : Nat} (h : rowsFrom i = true) (h₁ : i ≤ n) (h₂ : n < i + 700) : Absent.same (rowOf n) (row S₆ wordOf n) = true := by
    have := List.all_eq_true.mp h (n - i) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel' h₁, Nat.blt_eq.mpr hn] at this; exact this
  rcases Nat.lt_or_ge n 700 with h | h
  · exact go rows₀ (Nat.zero_le _) (by omega)
  · rcases Nat.lt_or_ge n 1400 with h' | h'
    · exact go rows₁ h h'
    · exact go rows₂ h' (by omega)

/-- Whether two parts of the table of the images are right. -/
noncomputable def images (t : Nat) : Bool := [t, t + 1].all fun t => (List.range 1957).all fun n =>
  Nat.beq (imageOf t n) (code S₆ (turn t (wordOf n)))

theorem images₀ : images 0 = true := by decide +kernel
theorem images₂ : images 2 = true := by decide +kernel
theorem images₄ : images 4 = true := by decide +kernel
theorem images₆ : images 6 = true := by decide +kernel
theorem images₈ : images 8 = true := by decide +kernel
theorem images₁₀ : images 10 = true := by decide +kernel

theorem images_right : ∀ t < 12, ∀ n < 1957, Nat.beq (imageOf t n) (code S₆ (turn t (wordOf n))) = true := fun t ht n hn => by
  have go {i : Nat} (h : images i = true) (m : t ∈ [i, i + 1]) :=
    List.all_eq_true.mp (List.all_eq_true.mp h t m) n (List.mem_range.mpr hn)
  rcases (by decide : ∀ t < 12, t ∈ [0, 1] ∨ t ∈ [2, 3] ∨ t ∈ [4, 5] ∨ t ∈ [6, 7] ∨ t ∈ [8, 9] ∨ t ∈ [10, 11]) t ht with
    m | m | m | m | m | m
  · exact go images₀ m
  · exact go images₂ m
  · exact go images₄ m
  · exact go images₆ m
  · exact go images₈ m
  · exact go images₁₀ m

/-! ## The course -/

/-- The search for a list of lessons. -/
noncomputable def course (data sets : Nat → Nat) : Course := ⟨S₆, wordOf, [0, 1, 2], turn, undo, data, sets, maskOf, rowOf, imageOf⟩

theorem right_ {data sets : Nat → Nat} (h : ∀ i, sets i = together ((course data sets).lists i)) : (course data sets).Right where
  mask_ n hn := Nat.eq_of_beq_eq_true (List.all_eq_true.mp masks_right n (List.mem_range.mpr hn))
  rows n := by
    by_cases hn : n < 1957
    · exact Absent.same_iff.mp (rows_right n hn)
    · have e : Nat.blt n 1957 = false := Bool.eq_false_iff.mpr fun h => hn (Nat.blt_eq.mp h)
      show rowOf n = row S₆ wordOf n
      unfold rowOf Shared.row
      rw [show S₆.size = 1957 from rfl, e]
  image t ht n hn := Nat.eq_of_beq_eq_true (images_right t ht n hn)
  undo _ := undo_lt
  sets := h

theorem turns {data sets : Nat → Nat} : (course data sets).Turns := fun t ht q hn ho ws S => by
  have b := turn_clean (undo_lt ht) hn ho
  refine ⟨ws.map (turn (undo t)), lacks_turn (undo_lt ht) S, word_of good₆ (by decide) b.1 b.2, fun v hv => ⟨?_, fun h => ?_⟩⟩
  · have v' := good₆.only v hv
    have c := turn_clean ht v'.1 v'.2.1
    exact word_of good₆ (by decide) c.1 c.2
  · exact List.mem_map.mpr ⟨_, h, undo_turn ht v⟩

/-- **Some more lessons.** -/
theorem more {data sets : Nat → Nat} {i k : Nat} {cs : List Nat} (hs : ∀ i, sets i = together ((course data sets).lists i))
    (h : (course data sets).teach i k cs = true) (old : ∀ j < i, (course data sets).Told j) : ∀ j < i + k, (course data sets).Told j :=
  Course.teach_sound (C := course data sets) good₆ (show S₆.xs.length ≤ S₆.long by decide) words_at turns (right_ hs)
    (show ([0, 1, 2] : Word).Nodup by decide) (show ∀ x ∈ ([0, 1, 2] : Word), x ∈ S₆.xs by decide) rfl old h

/-! ## How it is stored

A digit has 11 bits. A text has 87 characters for each 47 digits, and the last of its numbers has fewer digits. -/

section
open Lean Elab Term

private meta def value (c : Char) : Nat :=
  if c.isUpper then c.toNat - 65 else if c.isLower then c.toNat - 71 else if c.isDigit then c.toNat + 4 else if c == '+' then 62 else 63

private meta def chunks (s : String) : List Nat := Id.run do
  let mut out := #[]
  let mut (n, k) := (0, 0)
  for c in s.toList do
    n := n ||| value c <<< k
    k := k + 6
    if k = 522 then
      out := out.push n
      (n, k) := (0, 0)
  return out.toList

private meta def listLit (type : Expr) (l : List Expr) : Expr :=
  l.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) type x t) (mkApp (mkConst ``List.nil [.zero]) type)

/-- The numbers of a text. -/
elab "packed% " s:str : term => return listLit (mkConst ``Nat) ((chunks s.getString).map mkRawNatLit)

private meta def digitsOf (n : Nat) : List Nat := Id.run do
  let mut (out, n) := (#[], n)
  while n > 1 do
    out := out.push (n % 2048)
    n := n / 2048
  return out.toList

private meta def pieces {α : Type} [Inhabited α] (k : Nat) (l : Array α) : List (List α) :=
  (List.range ((l.size + k - 1) / k)).map fun i => (l.extract (k * i) (k * i + k)).toList

/-- The lessons of a text, each with its lists as one number: lists of 32 lists of 32. A lesson has its words, `0`, its lists and `0`. -/
elab "lessons% " s:str : term => do
  let mut lessons := #[]
  let mut (now, zero, all) := (#[], false, 0)
  for d in (chunks s.getString).flatMap digitsOf do
    if d = 0 && zero then
      lessons := lessons.push (now.foldr (fun d n => n <<< 11 ||| d) 1, all)
      (now, zero, all) := (#[], false, 0)
    else
      now := now.push d
      if zero then all := all ||| 1 <<< d
      zero := zero || d = 0
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat nat
  let list := mkApp (Lean.mkConst ``List [.zero])
  let entry := fun (l, s) => mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat nat (mkRawNatLit l) (mkRawNatLit s)
  return listLit (list (list pair)) <| (pieces 32 (pieces 32 lessons).toArray).map fun l => listLit (list pair) <| l.map fun l => listLit pair <| l.map entry
end

/-- The digits of some numbers. -/
noncomputable def unpack (l : List Nat) : List Nat := List.rec [] (fun n _ t => digits n t) l

/-- A digit that isn't `0` is a demand. After `0`, two digits say which lesson to use. -/
noncomputable def numbers (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun d _ next s => Nat.rec (when% (Nat.beq d 0) (next 1) (Nat.mul 2 d :: next 0))
    (fun s _ => Nat.rec (next (Nat.succ (Nat.succ d))) (fun hi _ => Nat.succ (Nat.mul 2 (Nat.add (Nat.mul hi 2048) d)) :: next 0) s) s) l 0

/-- What is at a place in a list, or `x`. -/
noncomputable def nth {β : Type} (x : β) (l : List β) : Nat → β := List.rec (fun _ => x) (fun x _ next n => Nat.rec x (fun n _ => next n) n) l

theorem nth_or {β : Type} {x : β} : ∀ {l : List β} {n : Nat}, nth x l n ∈ l ∨ nth x l n = x
  | [], _ => .inr rfl
  | _ :: _, 0 => .inl (.head _)
  | _ :: l, _ + 1 => (nth_or (l := l)).imp (.tail _) id

/-- The digits of a lesson, and its lists as one number. -/
noncomputable def lessonAt (l : List (List (List (Nat × Nat)))) (i : Nat) : Nat × Nat :=
  nth (1, 0) (nth [] (nth [] l (Nat.div i 1024)) (Nat.mod (Nat.div i 32) 32)) (Nat.mod i 32)

/-- Whether the second number is right. -/
noncomputable def matching (x : Nat × Nat) : Bool := Nat.beq x.2 (together ((course (fun _ => x.1) fun _ => x.2).lists 0))

/-- The same for 1,024 lessons. -/
noncomputable def allMatch (l : List (List (Nat × Nat))) : Bool :=
  List.rec true (fun x _ r => Bool.rec false r (List.rec true (fun x _ r => Bool.rec false r (matching x)) x : Bool)) l

theorem of_all {β : Type} {f : β → Bool} {x : β} : ∀ {l : List β}, (List.rec true (fun x _ r => Bool.rec false r (f x)) l : Bool) = true → x ∈ l → f x = true
  | y :: l, h, m => by
    change (Bool.rec false (List.rec true (fun x _ r => Bool.rec false r (f x)) l) (f y) : Bool) = true at h
    cases e : f y with
    | true =>
      rw [e] at h
      exact (List.mem_cons.mp m).elim (fun m => m ▸ e) (of_all h)
    | false => rw [e] at h; cases h

theorem sets_right {l : List (List (List (Nat × Nat)))} (h : ∀ x ∈ l, allMatch x = true) (i : Nat) :
    (lessonAt l i).2 = together ((course (fun i => (lessonAt l i).1) fun i => (lessonAt l i).2).lists i) := by
  have none : matching (1, 0) = true := by decide +kernel
  suffices matching (lessonAt l i) = true from Nat.eq_of_beq_eq_true this
  unfold lessonAt
  rcases nth_or (x := []) (l := l) (n := Nat.div i 1024) with m | e
  · rcases nth_or (x := []) (l := nth [] l (Nat.div i 1024)) (n := Nat.mod (Nat.div i 32) 32) with m' | e
    · rcases nth_or (x := (1, 0)) (l := nth [] (nth [] l (Nat.div i 1024)) (Nat.mod (Nat.div i 32) 32)) (n := Nat.mod i 32) with m'' | e
      · exact of_all (of_all (f := fun x => (List.rec true (fun x _ r => Bool.rec false r (matching x)) x : Bool)) (h _ m) m') m''
      · rw [e]; exact none
    · rw [e]; exact none
  · rw [e]; exact none

end Cleap.Tests.REP194
