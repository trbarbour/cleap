import Cleap.Bridge.REP14Insert

/-!
# Cleap.Tests.REP14Cases: inserted programs, computed (step REP14.3)

doc/TASK-LEAN-PARALLEL-478.md, REP14. Each case of the brief as two terms, with what a run of them shows. The theorems
of `Cleap/Bridge/REP14Insert.lean` say that naming and inserting agree. What is computed here is independent of them:
the text after an insertion, the outcomes, and the identities in the translation.
-/

namespace Cleap.Tests.REP14Cases

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Insert

abbrev Bit : Ty := .bit
abbrev Bits : Ty := .pair .bit .bit
def coin {Γ : Ctx} (place : Nat) : Tm Γ Bit := .choice place (.lit false) (.lit true)
/-- `u then v` demands both and returns `v`. -/
def andThen {Γ : Ctx} (u v : Tm Γ Bit) : Tm Γ Bit := .ite u v v

/-- One list at which the outcomes differ is enough. -/
theorem differ {a : Ty} {e e' : Tm [] a} (ks : List Bool) (h : outcome (run e ks) ≠ outcome (run e' ks)) :
    ¬ Agree e e' := fun hA => h (hA ks)

/-! ## One use, below an unrelated binding -/

/-- `let z := coin 1; (z, □)`. -/
def besideZ : Place Bit [] Bits := .underS (coin 1) (.pair₂ (.var .here) .hole)

example : besideZ.plug (coin 2) = .letS (coin 1) (.pair (.var .here) (coin 2)) := rfl
example : besideZ.client = .letS (coin 1) (.pair (.var .here) (.call (.there .here))) := rfl
theorem beside : Agree (.letN (coin 2) besideZ.client) (besideZ.plug (coin 2)) := besideZ.agree _
/-- A run to the end, one with a suffix that it doesn't use, and one that waits at the inserted choice. -/
theorem beside_runs : outcome (run (besideZ.plug (coin 2)) [true, false]) = .ok (true, false) [⟨1, true⟩, ⟨2, false⟩] [] ∧
    outcome (run (besideZ.plug (coin 2)) [true, false, true]) = .ok (true, false) [⟨1, true⟩, ⟨2, false⟩] [true] ∧
    outcome (run (besideZ.plug (coin 2)) [true]) = .need 2 ∧
    outcome (run (.letN (coin 2) besideZ.client) [true]) = .need 2 := by decide

/-! ## Two uses -/

/-- `(□, □)` as two uses of a name. -/
def twoUses {a : Ty} : Tm [.code a] (.pair a a) := .pair (.call .here) (.call .here)

example : inst twoUses (coin 1) = .pair (coin 1) (coin 1) := rfl
/-- Two coins at one place: each use makes its own choice. -/
theorem two_runs : outcome (run (inst twoUses (coin 1)) [true, false]) = .ok (true, false) [⟨1, true⟩, ⟨1, false⟩] [] := by
  decide

/-- `let x := coin 1; (x, x)`. -/
def sharedCoin : Tm [] Bits := .letS (coin 1) (.pair (.var .here) (.var .here))
/-- **A coin that the piece itself shares** is read twice and tossed once, in each copy. -/
theorem shared_inside : Agree (.letN sharedCoin twoUses) (inst twoUses sharedCoin) ∧
    outcome (run (inst twoUses sharedCoin) [true, false]) =
      .ok ((true, true), (false, false)) [⟨1, true⟩, ⟨1, false⟩] [] := ⟨inst_agree _ _, by decide⟩

/-! ## A use that doesn't run -/

/-- `if coin 1 then □ else false`. -/
def skipping : Tm [.code Bit] Bit := .ite (coin 1) (.lit false) (.call .here)
theorem skipped : Agree (.letN (coin 2) skipping) (inst skipping (coin 2)) ∧
    outcome (run (inst skipping (coin 2)) [false, true]) = .ok false [⟨1, false⟩] [true] ∧
    outcome (run (inst skipping (coin 2)) [true, true]) = .ok true [⟨1, true⟩, ⟨2, true⟩] [] :=
  ⟨inst_agree _ _, by decide, by decide⟩

/-! ## Shadowing -/

/-- `let y := coin 2; (□, y)`, where the piece is the outer `x`. -/
def shadow : Tm [.code Bit, .shared Bit] Bits := .letS (coin 2) (.pair (.call (.there .here)) (.var .here))

/-- **The piece moves past the inner binder**: it is name number 1 there, and not number 0. -/
theorem moved : inst shadow (.var .here) = .letS (coin 2) (.pair (.var (.there .here)) (.var .here)) := rfl
theorem shadow_agree : Agree (.letS (coin 1) (.letN (.var .here) shadow)) (.letS (coin 1) (inst shadow (.var .here))) :=
  inst_agree_below _ _ _
/-- The text with the name captured: well typed, and a different program. -/
theorem captured : ¬ Agree (.letS (coin 1) (.letN (.var .here) shadow))
    (.letS (coin 1) (.letS (coin 2) (.pair (.var .here) (.var .here)))) := differ [true, false] (by decide)

/-! ## Labels -/

/-- The surrounding binding has a choice at the piece's own place. Only the order of the events tells them apart. -/
theorem one_place : outcome (run (besideZ.plug (coin 1)) [true, false]) = .ok (true, false) [⟨1, true⟩, ⟨1, false⟩] [] ∧
    Agree (.letN (coin 1) besideZ.client) (besideZ.plug (coin 1)) := ⟨by decide, besideZ.agree _⟩
/-- An insertion that gave the copy a new label would not agree. -/
theorem relabelled : ¬ Agree (.letN (coin 2) besideZ.client) (besideZ.plug (coin 3)) := differ [true] (by decide)

/-! ## Sharing isn't insertion -/

/-- **Code can't be replaced by a shared value**: two uses toss two coins, and a shared value is tossed once. -/
theorem share_fails : ¬ Agree (.letS (coin 1) (.pair (.var .here) (.var .here))) (inst twoUses (coin 1)) :=
  differ [true, false] (by decide)

/-- `let code f := □; (f, f)`: one hole in the text, which runs twice. -/
def inCode : Place Bit [] Bits := .named .hole (.pair (.call .here) (.call .here))
/-- **One hole isn't one run.** To share the value in front of everything isn't to insert it, even for a single hole. -/
theorem share_fails_one_hole : Agree (.letN (coin 1) inCode.client) (inCode.plug (coin 1)) ∧
    ¬ Agree (.letS (coin 1) (.letN (.var .here) (.pair (.call .here) (.call .here)))) (inCode.plug (coin 1)) :=
  ⟨inCode.agree _, differ [true, false] (by decide)⟩

/-- `let x := □; (x, x)`: one hole, one run, two uses of the value. -/
def inShared : Place Bit [] Bits := .bound .hole (.pair (.var .here) (.var .here))
theorem in_shared : inShared.plug (coin 1) = sharedCoin ∧
    outcome (run (inShared.plug (coin 1)) [true]) = .ok (true, true) [⟨1, true⟩] [] := ⟨rfl, by decide⟩

/-! ## The four tests at a place below binders -/

/-- `(coin 1, coin 2)`, and the same with a pair around the first field. -/
def plain : Tm [] Bits := .pair (coin 1) (coin 2)
def nested : Tm [] Bits := .pair (.fst (.pair (coin 1) (coin 7))) (coin 2)

/-- **Replaceable at every place**, from four finite checks. -/
theorem nested_places : ∀ {b : Ty} (C : Place Bits [] b), Agree (C.plug plain) (C.plug nested) :=
  places_bits.mp ⟨agree_of_bound 2 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide),
    agree_of_bound 2 (by decide)⟩

/-! ## The boundary: pieces with names of the context

A piece that reads `x` and a piece that tosses the same coin again agree when each is closed by the binding of `x`. In a
larger program below that binding they don't. So the tests of closed programs don't decide open pieces. -/

theorem open_pieces : Agree (.letS (coin 1) (.var .here)) (.letS (coin 1) (coin 1)) ∧
    ¬ Agree (.letS (coin 1) (.pair (.var .here) (.var .here))) (.letS (coin 1) (.pair (.var .here) (coin 1))) :=
  ⟨agree_of_bound 1 (by decide), differ [true] (by decide)⟩

/-! ## Identities in the translation -/

/-- The identities of a run's decisions, oldest first, with their places. -/
def identities {a : Ty} (e : Tm [] a) (ks : List Bool) : List (KicsLean.ID × Option Nat) :=
  match whole a (target e 0) [] ks with
  | .ok _ D _ => D.reverse.map fun d => (d.1, placeOf e d.1)
  | _ => []

/-- `(□, coin 9)` with a piece of two choices, `coin 1 then coin 2`. -/
def besideNine : Tm [.code Bit] Bits := .pair (.call .here) (coin 9)
def two : Tm [] Bit := andThen (coin 1) (coin 2)

open KicsLean (ID)

/-- **The numbers shift.** Named code numbers its own choices from 0, below the number of the use. An inserted copy is
numbered with its surroundings, so the choice beside it moves too, from 1 to 3. The places are the same, in the same
order, and so is the outcome. -/
theorem numbers_shift : identities (.letN two besideNine) [true, false, true] =
      [(.prog [0, 0], some 1), (.prog [2, 0], some 2), (.prog [1], some 9)] ∧
    identities (inst besideNine two) [true, false, true] =
      [(.prog [0], some 1), (.prog [2], some 2), (.prog [3], some 9)] ∧
    outcome (run (.letN two besideNine) [true, false, true]) =
      outcome (run (inst besideNine two) [true, false, true]) := ⟨by decide, by decide, inst_agree _ _ _⟩

/-- Two uses are two runs in both forms: by the number of the use, or by the number of the copy. -/
theorem numbers_apart : identities (.letN (coin 1) twoUses) [true, false] =
      [(.prog [0, 0], some 1), (.prog [0, 1], some 1)] ∧
    identities (inst twoUses (coin 1)) [true, false] = [(.prog [0], some 1), (.prog [1], some 1)] := by decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Insert.eval_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_inst
/-- info: 'Cleap.Trace.Insert.inst_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inst_agree
/-- info: 'Cleap.Trace.Insert.inst_agree_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inst_agree_below
/-- info: 'Cleap.Trace.Insert.places_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms places_iff
/-- info: 'Cleap.Trace.Insert.places_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms places_bits
/-- info: 'Cleap.Trace.Insert.inst_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inst_target

end Cleap.Tests.REP14Cases
