import Cleap.Bridge.REP185ARoute
import Cleap.Tests.REP151BSearch
import Cleap.Tests.REP152Seven
import Cleap.Tests.REP186Data
import Cleap.Tests.REP186Words

/-!
# Cleap.Tests.REP186Check: what the kernel checks of four absent lists (step REP186)

doc/trace/REP186.md; results in doc/reports/REPORT-REP186.md. A table for seven fields, named along its pairs, lacks four lists. Take
away a field that one of them lacks at most: what is left is one of the 87 tables of step REP152, the field's face.

* `tables`: these tables, each with the list that it lacks. Those read backwards are among them.
* `agree`: whether two faces of one table can be these: they are the same without both fields, and a list that lacks both fields is
  absent from both.
* **`tried`**: whether a lesson of `REP186Data` refutes each choice of six faces, or of all seven, that agree in pairs.
  `triedPart` does it for some of the faces of the first field.
* **`ended`**, `ends`: whether the searches of the lessons end.
-/

namespace Cleap.Tests.REP186

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Several Bij Seven
open Open.Several.Bare (marks plain one every)
open Absent (Word)
open REP150 (S₆ good₆)
open REP151B (S₇ good₇)
open REP152 (known none₆ flip key named)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The tables without one field -/

/-- The tables that lack one list, as step REP152 has them. -/
def forth : List (Word × Nat) := known.flatMap fun k => k.2.map (k.1, ·)

/-- The same read backwards. -/
noncomputable def turned : List (Word × Nat) := known.flatMap fun k => k.2.map fun n => (Single.back k.1, flip n)

/-- **All tables**, each with the list that it lacks. The empty list stands for none. -/
noncomputable def tables : List (Word × Nat) := none₆.map ([], ·) ++ (forth ++ turned.filter fun x => !forth.contains x)

/-- A face: its field, the list that it lacks in the names of the whole table, and its table. -/
structure Face where
  at_ : Nat
  lack : Word
  table : Nat
  /-- The bit of the list. No bit if none is lacking. -/
  mark : Nat
  /-- What is left without a second field. -/
  keys : List Nat

/-- The bit of a list, and no bit for the empty one. -/
noncomputable def mark (w : Word) : Nat := List.rec 0 (fun _ _ _ => bit (code S₇ w)) w

/-- What is left of each table without a second field. -/
noncomputable def cut : List ((Word × Nat) × List Nat) := tables.map fun x => (x, (List.range 6).map (key x.2))

noncomputable def faceOf (a : Nat) (x : (Word × Nat) × List Nat) : Face :=
  ⟨a, x.1.1.map (raise a), x.1.2, mark (x.1.1.map (raise a)), x.2⟩

/-- The faces without the field `a`. -/
noncomputable def faces (a : Nat) : List Face := cut.map (faceOf a)

/-- Is the list `w` of another face lacking here too? -/
def heeds (w : Word) (c : Nat) : Bool := w.isEmpty || w.elem c

/-- **Can two faces belong to one table?** -/
noncomputable def agree (x y : Face) : Bool :=
  Nat.beq (x.keys.getD (named x.at_ y.at_) 0) (y.keys.getD (named y.at_ x.at_) 0) &&
    (Nat.beq x.mark y.mark || (heeds x.lack y.at_ && heeds y.lack x.at_))

/-! ## The lessons -/

/-- A word from its number, see `REP186Data`. -/
def letters : Nat → Nat → Word → Word
  | 0, _, w => w
  | f + 1, n, w => bif Nat.beq n 0 then w else letters f (Nat.div n 8) (Nat.pred (Nat.mod n 8) :: w)

def word (n : Nat) : Word := letters 7 n []

/-- The known words of a lesson, those of each face, in the names of the face. -/
noncomputable def knownOf (l : Lesson) : List (List Word) := l.known.map fun k => (read 11 k).map sixOf

noncomputable def absentOf (l : Lesson) : List Word := l.absent.map word

/-- The set of words with these numbers. -/
noncomputable def joined (ns : List Nat) : Nat := List.rec 0 (fun n _ s => Nat.lor (bit n) s) ns

/-- A lesson as `tried` uses it. -/
structure Ready where
  /-- The absent lists. -/
  mark : Nat
  /-- Are all four lists known? -/
  whole : Bool
  gap : Nat
  count : Nat
  alone : Nat
  letters : List Nat
  place : Nat
  /-- The words of each face. -/
  masks : List Nat

noncomputable def ready (l : Lesson) : Ready :=
  ⟨marks S₇ (absentOf l), Nat.beq l.absent.length 4, l.gap, l.count, l.alone, l.letters, l.place, l.known.map fun k => joined (read 11 k)⟩

/-- The lists that the faces lack, those that have the field `t` only if `all`. -/
noncomputable def lacks (t : Nat) (all : Bool) (ch : List Face) : Nat :=
  List.rec 0 (fun x _ s => Nat.lor (Bool.rec 0 x.mark (all || !x.lack.elem t)) s) ch

/-- **Does the lesson refute these faces?** `t` is the field without a face. The lists that no face lacks have all fields but maybe `u`,
which is `t`, or 7 if they have all. -/
noncomputable def Ready.fits (l : Ready) (t u : Nat) (ch : List Face) : Bool :=
  Nat.beq l.mark (lacks u (Nat.beq l.alone 0) ch) && (((l.whole && Nat.beq l.alone 0) || Nat.beq l.gap u) &&
    (Nat.beq (l.masks.getD t 0) 0 && every (fun x => (fun m => Nat.beq (Nat.land m x.table) m) (l.masks.getD x.at_ 0)) ch))

/-- Is there a lesson for `n` other lists that lack `u`, with these letters at the place `p`? -/
noncomputable def hit (ls : List Ready) (t u : Nat) (ch : List Face) (n p : Nat) (es : List Nat) : Bool :=
  one (fun l => (Nat.beq l.count n && (Nat.beq l.place p && Absent.same l.letters es)) && l.fits t u ch) ls

/-- Is there one for each letter that one such list can have at the place `p`, or for each two letters of two lists, in some order? -/
noncomputable def split (ls : List Ready) (t u : Nat) (ch : List Face) (n p : Nat) : Bool :=
  (Nat.beq n 1 && every (fun a => Nat.beq a u || hit ls t u ch 1 p [a]) (List.range 7)) ||
    (Nat.beq n 2 && every (fun a => Nat.beq a u || every (fun b => Nat.beq b u || (hit ls t u ch 2 p [a, b] || hit ls t u ch 2 p [b, a]))
      (List.range 7)) (List.range 7))

/-- One lesson, or one for each letter at the first place or at the sixth. -/
noncomputable def served (ls : List Ready) (t u : Nat) (ch : List Face) (n : Nat) : Bool :=
  hit ls t u ch n 0 [] || (split ls t u ch n 0 || split ls t u ch n 5)

/-- Each list once, and not the empty one. -/
noncomputable def fresh (A : List Word) : List Word :=
  List.rec [] (fun w _ r => Bool.rec (w :: r) r (w.isEmpty || r.elem w)) A

/-- With `n` more lists that lack only `t`, are there more than four, or fewer than two without `t`? If no field is left out (`t` is 7), four
are needed. -/
noncomputable def vain (t : Nat) (A : List Word) (n : Nat) : Bool :=
  Nat.blt 4 (A.length + n) || (Nat.blt ((A.filter fun w => !w.elem t).length + n) 2 || (Nat.blt 6 t && Nat.blt (A.length + n) 4))

/-- **Do lessons refute these faces?** For each number of lists that lack only `t`. If there is none and one list isn't known, it has all
fields. -/
noncomputable def shown (ls : List Ready) (t : Nat) (ch : List Face) : Bool :=
  (fun A => every (fun n => vain t A n || (served ls t t ch n || (Nat.beq n 0 && (Nat.beq A.length 3 && served ls t 7 ch 1)))) [0, 1, 2, 3, 4])
    (fresh (ch.map Face.lack))

/-- The lessons with known words that the face has. -/
noncomputable def still (x : Face) (ls : List Ready) : List Ready :=
  List.rec [] (fun l _ r => Bool.rec r (l :: r) ((fun m => Nat.beq (Nat.land m x.table) m) (l.masks.getD x.at_ 0))) ls

/-- All choices of faces for the fields `as` that agree with those chosen, and with each other: a lesson refutes each. -/
noncomputable def tried (t : Nat) (as : List Nat) : List Ready → List Face → Bool :=
  List.rec (motive := fun _ => List Ready → List Face → Bool) (fun ls => shown ls t)
    (fun a _ next ls ch => every (fun x => Bool.rec true (next (still x ls) (x :: ch)) (every (agree x) ch)) (faces a)) as

/-- A part of `tried`: only `n` faces for the first field, after `i` others. -/
noncomputable def triedPart (t a : Nat) (as : List Nat) (ls : List Ready) (i n : Nat) : Bool :=
  every (fun x => tried t as (still x ls) [x]) (((faces a).drop i).take n)

/-! ## The searches -/

/-- The lists with all fields but `t`, as one set. -/
noncomputable def short (t : Nat) : Nat := marks S₇ (REP151B.orders ((List.range 7).filter fun x => !Nat.beq x t))

/-- Those with the letter `e` at the place `p`. -/
noncomputable def part (t p e : Nat) : Nat :=
  marks S₇ ((REP151B.orders ((List.range 7).filter fun x => !Nat.beq x t)).filter fun w => Nat.beq (w.getD p 7) e)

/-- The lists with all fields. -/
noncomputable def full : Nat := marks S₇ (REP151B.orders (List.range 7))

/-- The words with the field `t`: all but those of its face. -/
noncomputable def having (t : Nat) : Nat := Nat.xor (Nat.pred (bit 13700)) (marks S₇ (S₆.words.map (List.map (raise t))))

/-- The sets of `n` lists that aren't known. -/
noncomputable def sets (l : Lesson) (n : Nat) : List Nat :=
  (List.rec (List.replicate l.count (short l.gap)) (fun a as _ => (a :: as).map (part l.gap l.place)) l.letters : List Nat) ++
    List.replicate (Nat.sub n l.count) (Bool.rec (having l.gap) full (Nat.beq l.alone 0))

/-- The numbers of the known words. -/
noncomputable def numbers (l : Lesson) : List Nat :=
  (List.range 7).flatMap fun a => ((knownOf l).getD a []).map fun w => code S₇ (w.map (raise a))

/-- Are these words over the first `n` names? -/
def proper (n : Nat) (A : List Word) : Bool := A.all fun w => w.all (Nat.blt · n) && plain w

/-- Are the lists different? -/
def different (A : List Word) : Bool := match A with
  | [] => true
  | w :: A => !A.elem w && different A

/-- **Does the search of the lesson end?** -/
noncomputable def ended (l : Lesson) : Bool :=
  (proper 7 (absentOf l) && (different (absentOf l) && l.known.all fun k => (read 11 k).all (Nat.blt · 1957))) &&
    refuted₃ S₇ wordOf (steps S₇.ks) ((absentOf l).map (fun w => bit (code S₇ w)) ++ sets l (Nat.sub 4 l.absent.length))
      (numbers l) (read 14 l.cert)

/-- Whether the searches of a part end. -/
noncomputable def ends (i n : Nat) : Bool := every ended ((lessons.drop i).take n)

end Cleap.Tests.REP186
