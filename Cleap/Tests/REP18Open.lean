import Cleap.Bridge.REP18Envs
import Cleap.Tests.REP5Independent

/-!
# Cleap.Tests.REP18Open: controls for a piece with one free shared bit (step REP18)

doc/TASK-LEAN-PARALLEL-501.md; results in doc/reports/REPORT-REP18.md. The theorems are `fixed_bits_iff`
(`Cleap/Bridge/REP18Pack.lean`) for one fixed environment, and `one_test` and `every_environment`
(`Cleap/Bridge/REP18Envs.lean`) for all of them. Every claim about particular programs is checked by the kernel: runs
on finitely many lists of alternatives, at the end of which every run has ended (`agree_of_bound`).
-/

namespace Cleap.Tests.REP18Open

open Cleap.Trace Cleap.Trace.Obs
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP5Independent (not_agree)

abbrev Piece : Type := Tm [.shared Bit] Bit
/-- The free name. -/
abbrev x : Piece := .var .here
/-- A coin at the place 1. -/
abbrev toss {Γ : Ctx} : Tm Γ Bit := .choice 1 (.lit false) (.lit true)

/-- `let x := d; let y := e; t`. -/
abbrev inEnv {b : Ty} (d : Tm [] Bit) (e : Piece) (t : Tm [.shared Bit, .shared Bit] b) : Tm [] b := .letS d (.letS e t)

/-! ## The question: `x`, or a fresh coin at the same place

The environment is a coin at the place 1, and so is the coin that is tossed. -/

/-- **Alone, `x` and a fresh coin are the same**: the same runs, with the same places. -/
theorem alone : Agree (.letS toss x) (.letS toss toss) := agree_of_bound 1 (by decide)

/-- **A client that returns `x` too tells them apart**: one choice against two. -/
theorem with_x : ¬ Agree (inEnv toss x askXY) (inEnv toss toss askXY) := not_agree [false] (by decide)
theorem with_x_after : ¬ Agree (inEnv toss x askYX) (inEnv toss toss askYX) := not_agree [false] (by decide)

/-- With `x` known, the coin still waits. -/
example : outcome (run (inEnv toss x askXY) [false]) = .ok (false, false) [⟨1, false⟩] [] := by decide
example : outcome (run (inEnv toss toss askXY) [false]) = .need 1 := by decide
example : outcome (run (inEnv toss toss askXY) [false, true]) =
    .ok (false, true) [⟨1, false⟩, ⟨1, true⟩] [] := by decide

/-- So does a client that runs the piece twice, and never asks for `x`: both runs of `x` read the one bit. -/
abbrev twice : Tm [.code Bit, .shared Bit] (.pair Bit Bit) := .pair (.call .here) (.call .here)
theorem two_calls : ¬ Agree (.letS toss (.letN x twice)) (.letS toss (.letN toss twice)) :=
  not_agree [false] (by decide)

/-- **And a coin of its own for `x` tells them apart alone.** -/
theorem own_coin : ¬ Agree (.letS (coinAt 9) x) (.letS (coinAt 9) toss) := not_agree [] (by decide)

/-! ## A fixed environment: none of the three tests can be left out -/

/-- Ask for `x`, and return `false`. -/
def reads : Piece := .ite x (.lit false) (.lit false)

/-- **Only the result alone tells these apart**: `x; false` and `false`. A client that asks for `x` anyway sees no
difference. -/
theorem needs_y : ¬ Agree (inEnv toss reads askY) (inEnv toss (.lit false) askY) ∧
    Agree (inEnv toss reads askXY) (inEnv toss (.lit false) askXY) ∧
    Agree (inEnv toss reads askYX) (inEnv toss (.lit false) askYX) :=
  ⟨not_agree [] (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide)⟩

/-- Whether `x` and a coin differ, `x` first, and the coin first. -/
def xFirst : Piece := .ite x toss (.ite toss (.lit true) (.lit false))
def coinFirst : Piece := .ite toss x (.ite x (.lit true) (.lit false))

/-- **Only `x` after the result tells these apart**: which of the two alternatives was that of `x`. -/
theorem needs_yx : Agree (inEnv toss xFirst askY) (inEnv toss coinFirst askY) ∧
    Agree (inEnv toss xFirst askXY) (inEnv toss coinFirst askXY) ∧
    ¬ Agree (inEnv toss xFirst askYX) (inEnv toss coinFirst askYX) :=
  ⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide), not_agree [false, true] (by decide)⟩

/-- An environment that chooses, and is `true` either way. -/
def constant : Tm [] Bit := .ite toss (.lit true) (.lit true)
/-- `x`, then a coin that is the result, then a coin that is dropped. -/
def early : Piece := .ite x (.lit false) (.letS toss (.ite (.var .here) (.ite toss (.lit false) (.lit false))
  (.ite toss (.lit true) (.lit true))))
/-- A coin that is dropped, then the coin that is the result, then `x`, dropped. -/
def late : Piece :=
  let rest : Piece := .ite toss reads (.ite x (.lit true) (.lit true))
  .ite toss rest rest

/-- **Only `x` before the result tells these apart**: when `x` is known already, the result is the first alternative
that is left, or the second. -/
theorem needs_xy : Agree (inEnv constant early askY) (inEnv constant late askY) ∧
    ¬ Agree (inEnv constant early askXY) (inEnv constant late askXY) ∧
    Agree (inEnv constant early askYX) (inEnv constant late askYX) :=
  ⟨agree_of_bound 3 (by decide), not_agree [false, false, true] (by decide), agree_of_bound 3 (by decide)⟩

/-! ## A fixed environment is not all environments -/

/-- **In an environment without choices nobody sees whether `x` is asked for**: under no client at all. -/
theorem deterministic (v : Bool) {b : Ty} (t : Tm [.shared Bit, .shared Bit] b) :
    Agree (inEnv (.lit v) reads t) (inEnv (.lit v) (.lit false) t) := by
  refine fixed_bits_iff.mp ⟨?_, ?_, ?_⟩ t <;> cases v <;> exact agree_of_bound 0 (by decide)

/-- **So agreement in both of these environments isn't agreement in all.** -/
theorem not_from_values : ¬ ∀ e e' : Piece,
    (∀ (v : Bool) {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv (.lit v) e t) (inEnv (.lit v) e' t)) →
    ∀ (d : Tm [] Bit) {b : Ty} (t : Tm [.shared Bit, .shared Bit] b), Agree (inEnv d e t) (inEnv d e' t) := fun h =>
  needs_y.1 (h reads (.lit false) (fun v _ t => deterministic v t) toss askY)

/-- `not x`. -/
def readsNot : Piece := .ite x (.lit true) (.lit false)

/-- **Nor from an environment that waits**: these two agree under every client when `x` is `constant`, and a coin tells
them apart. -/
theorem not_from_one : (∀ {b : Ty} (t : Tm [.shared Bit, .shared Bit] b),
    Agree (inEnv constant readsNot t) (inEnv constant reads t)) ∧
    ¬ Agree (inEnv toss readsNot askY) (inEnv toss reads askY) :=
  ⟨fixed_bits_iff.mp ⟨agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide)⟩,
    not_agree [false] (by decide)⟩

/-- **The coin's place must be its own.** `x` and a coin at 1 agree in the environment `coinAt 1`, and differ in
others. The premise of `one_test` fails for the coin. -/
theorem place_must_be_own : Agree (.letS (coinAt 1) x) (.letS (coinAt 1) toss) ∧
    ¬ Agree (inEnv (.lit true) x askY) (inEnv (.lit true) toss askY) ∧
    Tm.Avoids 1 (toss (Γ := [.shared Bit])) = false :=
  ⟨alone, not_agree [] (by decide), by decide⟩

/-! ## The test in use -/

/-- `let y := x; if y then x else y`: `x`, asked for twice. -/
def again : Piece := .letS x (.ite (.var .here) (.var .here) (.var (.there .here)))

/-- **One test, and no client in any environment tells `again` from `x`.** -/
theorem again_is_x : (∀ (d : Tm [] Bit) {b : Ty} (t : Tm [.shared Bit, .shared Bit] b),
      Agree (.letS d (.letS again t)) (.letS d (.letS x t))) ∧
    (∀ (d : Tm [] Bit) {b : Ty} (t : Tm [.code Bit, .shared Bit] b),
      Agree (.letS d (.letN again t)) (.letS d (.letN x t))) :=
  (one_test (k := 9) (by decide) (by decide)).mp (agree_of_bound 1 (by decide))

/-- An environment at the coin's place is no exception: the premise is about the pieces only. -/
example : Agree (.letS (coinAt 9) (.letN again twice)) (.letS (coinAt 9) (.letN x twice)) := again_is_x.2 _ _

/-- A client that ignores the result sees only the environment. -/
example (e : Piece) : Agree (inEnv constant e (.var (.there .here))) constant := ignored constant e

/-! ## A pair as the result: the four tests of step REP5, each needed -/

/-- The client `t` of the result, with a coin at 9 for `x`. -/
abbrev own (e : Tm [] Bits) (t : Tm [.shared Bits] Bits) : Tm [] Bits :=
  .letS (.letS (coinAt 9) (Tm.wk [.shared Bit] e)) t
abbrev own₁ (e : Tm [] Bits) (t : Tm [.shared Bits] Bit) : Tm [] Bit :=
  .letS (.letS (coinAt 9) (Tm.wk [.shared Bit] e)) t

open Cleap.Tests.REP5Independent in
/-- The witnesses of step REP5 are pieces that ignore `x`. For each test, two that only this one tells apart. -/
theorem pair_needs :
    (¬ Agree (own₁ both (.fst thePair)) (own₁ second (.fst thePair)) ∧
      Agree (own₁ both (.snd thePair)) (own₁ second (.snd thePair)) ∧
      Agree (own both forward) (own second forward) ∧ Agree (own both backward) (own second backward)) ∧
    (Agree (own₁ both (.fst thePair)) (own₁ first (.fst thePair)) ∧
      ¬ Agree (own₁ both (.snd thePair)) (own₁ first (.snd thePair)) ∧
      Agree (own both forward) (own first forward) ∧ Agree (own both backward) (own first backward)) ∧
    (Agree (own₁ inOrder (.fst thePair)) (own₁ outOfOrder (.fst thePair)) ∧
      Agree (own₁ inOrder (.snd thePair)) (own₁ outOfOrder (.snd thePair)) ∧
      Agree (own inOrder forward) (own outOfOrder forward) ∧
      ¬ Agree (own inOrder backward) (own outOfOrder backward)) := by
  refine ⟨⟨not_agree [] ?_, agree_of_bound 1 ?_, agree_of_bound 1 ?_, agree_of_bound 1 ?_⟩,
    ⟨agree_of_bound 1 ?_, not_agree [] ?_, agree_of_bound 1 ?_, agree_of_bound 1 ?_⟩,
    ⟨agree_of_bound 2 ?_, agree_of_bound 1 ?_, agree_of_bound 2 ?_, not_agree [false, true] ?_⟩⟩ <;> decide

open Cleap.Tests.REP5Independent in
/-- Both bits, the first one first, are needed too: `(x; false, x then y)` against `(x; false, y then x)` of
`Cleap/Tests/REP5Independent.lean`, where these names are two coins. -/
theorem pair_needs_whole :
    let e := coins (.pair (drop REP5Independent.x) (andThen REP5Independent.x y))
    let e' := coins (.pair (drop REP5Independent.x) (andThen y REP5Independent.x))
    ¬ Agree (own e forward) (own e' forward) ∧ Agree (own₁ e (.fst thePair)) (own₁ e' (.fst thePair)) ∧
      Agree (own₁ e (.snd thePair)) (own₁ e' (.snd thePair)) ∧ Agree (own e backward) (own e' backward) :=
  ⟨not_agree [false, true] (by decide), agree_of_bound 1 (by decide), agree_of_bound 2 (by decide),
    agree_of_bound 2 (by decide)⟩

/-! ## The shared pair, and a pair that is run at each use -/

/-- **A pair that is run at each use has a new `x` in each run**: it doesn't stand for the piece run twice. With
`x` as the piece and a coin around it, two runs read one bit, and two runs of the pair toss two coins. -/
theorem pack_is_not_code : ¬ Agree (.letN (pack toss x) (.pair (.snd (.call .here)) (.snd (.call .here))))
    (.letS toss (.letN x twice)) := not_agree [false] (by decide)

/-- Shared, the pair does stand for both names, here with two uses of each. -/
example : Agree (.letS (pack toss coinFirst) (opened (.ite askY askXY askYX)))
    (inEnv toss coinFirst (.ite askY askXY askYX)) :=
  opened_agree _ _ _

/-! ## How many tests -/

/-- With `x` among the bits: four sequences for a bit, one of them `x` alone, which `ignored` settles. -/
example : (tests (.pair Bit Bit)).length = 4 ∧ (tests Bit).length = 1 ∧ (tests (.pair Bit Bits)).length = 15 ∧
    (tests Bits).length = 4 := by decide

/-- info: 'Cleap.Trace.Obs.opened_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms opened_agree
/-- info: 'Cleap.Trace.Obs.fixed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_iff
/-- info: 'Cleap.Trace.Obs.fixed_bits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_bits_iff
/-- info: 'Cleap.Trace.Obs.every_environment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms every_environment
/-- info: 'Cleap.Trace.Obs.one_test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_test

end Cleap.Tests.REP18Open
