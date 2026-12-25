import Cleap.Bridge.REP21Code
import Cleap.Tests.REP18Open

/-!
# Cleap.Tests.REP21Calls: controls for a piece run at each use, in a fixed environment (step REP21)

doc/TASK-LEAN-AFTER-526.md; results in doc/reports/REPORT-REP21.md. The theorems are `code_fixed`, `fixed_all_iff` and
`fixed_bits_all` (`Cleap/Bridge/REP21Code.lean`). The pieces and environments are those of
`Cleap/Tests/REP18Open.lean` where they exist there. Claims about particular programs are checked by the kernel: runs on
finitely many lists of alternatives, at the end of which every run has ended (`agree_of_bound`).
-/

namespace Cleap.Tests.REP21Calls

open Cleap.Trace Cleap.Trace.Obs
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open

/-- `let x := d; let code y := e; t`. -/
abbrev calls {b : Ty} (d : Tm [] Bit) (e : Piece) (t : Tm [.code Bit, .shared Bit] b) : Tm [] b := .letS d (.letN e t)

/-- The shared bit, and a run of the piece. -/
abbrev askX : Tm [.code Bit, .shared Bit] Bit := .var (.there .here)
abbrev runY : Tm [.code Bit, .shared Bit] Bit := .call .here

/-- **Two runs, with reads of `x` between and after them.** -/
abbrev woven : Tm [.code Bit, .shared Bit] (.pair Bit (.pair Bit (.pair Bit Bit))) :=
  .pair runY (.pair askX (.pair runY askX))

/-! ## What is observed of two runs: values, events in order, alternatives left, and where a run waits -/

/-- The first run asks for `x` and tosses; the second finds `x` known and tosses again. -/
example : outcome (run (calls toss xFirst woven) [false, true, false, true]) =
    .ok (true, false, false, false) [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩] [true] := by decide
/-- The other order: `x` is the second alternative. -/
example : outcome (run (calls toss coinFirst woven) [false, true, false, true]) =
    .ok (true, true, true, true) [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩] [true] := by decide
/-- A run that waits says at which place. -/
example : outcome (run (calls (coinAt 9) xFirst woven) []) = .need 9 ∧
    outcome (run (calls (coinAt 9) xFirst woven) [false]) = .need 1 ∧
    outcome (run (calls (coinAt 9) xFirst woven) [false, true]) = .need 1 := by decide

/-! ## Each of the three tests is needed for clients that run the piece at each use

The witnesses of step REP18. The two runs of `twice` never ask for `x`, and tell each couple apart. -/

theorem twice_needs_y : ¬ Agree (calls toss reads twice) (calls toss (.lit false) twice) := not_agree [] (by decide)
theorem twice_needs_yx : ¬ Agree (calls toss xFirst twice) (calls toss coinFirst twice) :=
  not_agree [false, true, false] (by decide)
theorem twice_needs_xy : ¬ Agree (calls constant early twice) (calls constant late twice) :=
  not_agree [false, false, false, false, true] (by decide)

/-- **None of the three tests can be left out**: for each, two pieces that pass the other two, and a client that runs
the piece twice and tells them apart. -/
theorem none_to_spare :
    (Agree (inEnv toss reads askXY) (inEnv toss (.lit false) askXY) ∧
      Agree (inEnv toss reads askYX) (inEnv toss (.lit false) askYX) ∧
      ¬ Agree (calls toss reads twice) (calls toss (.lit false) twice)) ∧
    (Agree (inEnv constant early askY) (inEnv constant late askY) ∧
      Agree (inEnv constant early askYX) (inEnv constant late askYX) ∧
      ¬ Agree (calls constant early twice) (calls constant late twice)) ∧
    (Agree (inEnv toss xFirst askY) (inEnv toss coinFirst askY) ∧
      Agree (inEnv toss xFirst askXY) (inEnv toss coinFirst askXY) ∧
      ¬ Agree (calls toss xFirst twice) (calls toss coinFirst twice)) :=
  ⟨⟨needs_y.2.1, needs_y.2.2, twice_needs_y⟩, ⟨needs_xy.1, needs_xy.2.2, twice_needs_xy⟩,
    ⟨needs_yx.1, needs_yx.2.1, twice_needs_yx⟩⟩

/-! ## Two runs are no substitute for a read of `x` -/

/-- `x`, then a coin, both dropped; and the coin first. -/
def dropXC : Piece := .ite x (.ite toss (.lit false) (.lit false)) (.ite toss (.lit false) (.lit false))
def dropCX : Piece := .ite toss reads reads

/-- **Running the piece twice doesn't show which alternative was that of `x`; asking for `x` does.** -/
theorem twice_is_not_enough : Agree (inEnv toss dropXC askY) (inEnv toss dropCX askY) ∧
    Agree (calls toss dropXC twice) (calls toss dropCX twice) ∧
    ¬ Agree (calls toss dropXC (.pair runY askX)) (calls toss dropCX (.pair runY askX)) :=
  ⟨agree_of_bound 2 (by decide), agree_of_bound 3 (by decide), not_agree [false, true] (by decide)⟩

/-! ## Different histories, one bit -/

/-- **`x` may come to its value in different ways.** The environment tosses a coin and is `true` either way. In the
first piece its toss is the first event, in the second piece the second. No client in this environment tells the two
apart, however often it runs the piece and wherever it asks for `x`. -/
theorem histories {b : Ty} (t : Tm [.code Bit, .shared Bit] b) :
    Agree (calls constant dropXC t) (calls constant dropCX t) :=
  fixed_bits_all.mp ⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide), agree_of_bound 2 (by decide)⟩ t

/-- Here the first alternative is that of `x` in one program, and that of the piece in the other. -/
example : outcome (run (calls constant dropXC woven) [false, true, false]) =
      .ok (false, true, false, true) [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩] [] ∧
    outcome (run (calls constant dropCX woven) [false, true, false]) =
      .ok (false, true, false, true) [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩] [] := by decide

/-- **The environment is fixed.** With a coin that has two values the same pieces differ. -/
theorem histories_here_only : ¬ Agree (calls toss dropXC (.pair runY askX)) (calls toss dropCX (.pair runY askX)) :=
  twice_is_not_enough.2.2

/-! ## `x` known in one program and untouched in the other -/

/-- **An environment without choices**: `reads` asks for `x` and `false` doesn't, and no client sees it, though after
the first run `x` is evaluated in one program only. -/
theorem untouched_is_known (v : Bool) {b : Ty} (t : Tm [.code Bit, .shared Bit] b) :
    Agree (calls (.lit v) reads t) (calls (.lit v) (.lit false) t) :=
  shared_iff_code.mp (fun t => deterministic v t) t

/-- With a choice in the environment the two programs differ, unless the client asks for `x` in any case. -/
example : ¬ Agree (calls constant reads runY) (calls constant (.lit false) runY) ∧
    Agree (calls constant reads (.pair runY askX)) (calls constant (.lit false) (.pair runY askX)) :=
  ⟨not_agree [] (by decide), agree_of_bound 1 (by decide)⟩

/-! ## The runs share one `x` -/

/-- **A run of the closed pair `(x, y)` at each use is something else** (step REP18): two runs of it have two `x`.
The proof gives each run an `x` of its own behind the scenes, and has to make it catch up. -/
theorem own_x_must_catch_up : ¬ Agree (.letN (pack toss x) (.pair (.snd (.call .here)) (.snd (.call .here))))
    (calls toss x twice) := pack_is_not_code

/-! ## Results of any type -/

/-- **For a pair of bits as the result the same holds**, with the fifteen tests of the pair of `x` and the result. -/
example (d : Tm [] Bit) (e e' : Tm [.shared Bit] Bits)
    (h : ∀ t ∈ tests (.pair Bit Bits), Agree (.letS (pack d e) t.2) (.letS (pack d e') t.2)) {b : Ty}
    (t : Tm [.code Bits, .shared Bit] b) : Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) :=
  (fixed_all_iff.mp h).2 t

/-- info: 'Cleap.Trace.Obs.code_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms code_fixed
/-- info: 'Cleap.Trace.Obs.fixed_all_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_all_iff
/-- info: 'Cleap.Trace.Obs.shared_iff_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared_iff_code
/-- info: 'Cleap.Trace.Obs.fixed_bits_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_bits_all

end Cleap.Tests.REP21Calls
