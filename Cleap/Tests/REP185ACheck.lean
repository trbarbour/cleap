import Cleap.Tests.REP151BSearch
import Cleap.Tests.REP185AData

/-!
# Cleap.Tests.REP185ACheck: what the kernel checks of the certificates (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md.

* `node`, `lesson`: the states and the searches of `REP185AData`.
* **`ends`**: whether some of the searches end. The modules `REP185ASearch0` to `REP185ASearch3` have the parts.
* **`fair`**: whether the names, the searches and the steps of a state fit its words. The module `REP185ASteps` has the parts.
-/

namespace Cleap.Tests.REP185A

open Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Several Bare
open Absent (Word)
open REP150 (S₆ good₆)
open REP151B (S₇ good₇)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The data -/

/-- The letters of a word that is written as a number, in front of `w`. -/
def letters : Nat → Nat → Word → Word
  | 0, _, w => w
  | f + 1, n, w => bif Nat.beq n 0 then w else letters f (Nat.div n 10) (Nat.pred (Nat.mod n 10) :: w)

/-- A word from a number with one digit for each letter, one more than the letter. -/
def word (n : Nat) : Word := letters 7 n []

/-- The words of the table for the letters `1` to `6`. -/
noncomputable def coreWords : List Word := core.map word

noncomputable abbrev State := Bool × List Nat × List (List Nat × Bool) × List Nat × List Way

noncomputable def stateTree : Tree State := Tree.build 8 states

/-- The state with a number. From 190 on there is none, and nothing is known. -/
noncomputable def state (i : Nat) : State := bif Nat.blt i 190 then Option.rec (false, [], [], [], []) id (get stateTree i) else (false, [], [], [], [])

/-- The words of a state. -/
noncomputable def wordsOf (s : State) : List Word := bif s.1 then coreWords ++ s.2.1.map word else s.2.1.map word

noncomputable def node (i : Nat) : Node := (fun s => ⟨wordsOf s, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩) (state i)

noncomputable def lessonTree : Tree Lesson := Tree.build 8 lessons

noncomputable def lesson (j : Nat) : Lesson := Option.rec ⟨7, [], [], []⟩ id (get lessonTree j)

/-! ## The searches -/

/-- A search with its certificate read. -/
noncomputable def opened (l : Lesson) : Lesson := ⟨l.gap, l.lists, l.words, read 11 l.cert⟩

/-- **Whether the searches of a part end.** The kernel needs less memory for one part at a time. -/
noncomputable def ends (i n : Nat) : Bool :=
  List.rec true (fun l _ r => Bool.rec false r (l.gap.blt 7 && (opened l).right S₆ 11)) ((lessons.drop i).take n)

/-! ## The states -/

def S₃ : Setup := setup 3 3 [5, 2, 1] 16
def S₄ : Setup := setup 4 4 [16, 5, 2, 1] 65

theorem good₃ : S₃.Good := setup_good (by decide +kernel)
theorem good₄ : S₄.Good := setup_good (by decide +kernel)

/-- The numbers of the words of `coreWords`. -/
noncomputable def coreMarks : Nat := marks S₇ coreWords

noncomputable def marksOf (s : State) : Nat := bif s.1 then Nat.lor coreMarks (marks S₇ (s.2.1.map word)) else marks S₇ (s.2.1.map word)

/-- Whether the words of the state `t`, under some names, are among those of the state `s` and of the table `sol` for the letters `Y`. Under the
same names nothing has to be done for `coreWords`. -/
noncomputable def child (Z : Setup) (known : Nat) (s : State) (Y : List Nat) (sol : Nat) (k : Nat × List Nat × Bool) : Bool :=
  k.2.1.isPerm seven && (fun t => bif s.1 && (t.1 && (!k.2.2 && k.2.1 == seven)) then gives S₇ Z known Y sol k.2.1 k.2.2 (t.2.1.map word)
    else gives S₇ Z known Y sol k.2.1 k.2.2 (wordsOf t)) (state k.1)

/-- Whether a step has all tables for its letters. -/
noncomputable def stepsIn (Z : Setup) (d : Nat) (known : Nat) (s : State) (w : Way) : Bool :=
  Option.rec false (fun sols => sols.all fun sol => w.kids.any (child Z known s w.letters sol)) (tables Z d (inside w.letters (wordsOf s)) [] (read 11 w.cert))

noncomputable def steps (known : Nat) (s : State) (w : Way) : Bool := plain w.letters && (w.letters.all (Nat.blt · 7) &&
  bif Nat.beq w.letters.length 3 then stepsIn S₃ 5 known s w else bif Nat.beq w.letters.length 4 then stepsIn S₄ 7 known s w else
    Nat.beq w.letters.length 6 && stepsIn S₆ 11 known s w)

/-- Whether the words, the names and the searches of a state are as they should be. -/
noncomputable def named (i : Nat) : Bool := (fun s => (fun known =>
  Bare.sound (s.2.1.map word) &&
    ((s.2.2.1.all fun σ => σ.1.isPerm seven && (wordsOf s).all fun w => Nat.testBit known (code S₇ (old σ.1 σ.2 w))) &&
    (s.2.2.2.1.all fun j => (lesson j).gap.blt 7 && (lesson j).known S₇ S₆ 11 known))) (marksOf s)) (state i)

/-- Whether the first `n` steps of a state are as they should be. -/
noncomputable def movedTo (i n : Nat) : Bool :=
  (fun s => (fun known => (s.2.2.2.2.take n).all (steps known s)) (marksOf s)) (state i)

/-- Whether the others are. -/
noncomputable def movedFrom (i n : Nat) : Bool :=
  (fun s => (fun known => (s.2.2.2.2.drop n).all (steps known s)) (marksOf s)) (state i)

/-- **Whether a state is as it should be.** -/
noncomputable def fair (i : Nat) : Bool := named i && movedFrom i 0

end Cleap.Tests.REP185A
