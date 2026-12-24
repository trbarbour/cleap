import Cleap.Bridge.REP5Basis
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.REP5Independent: none of the four tests can be left out (step REP5.3)

doc/TASK-REP5.md, REP5.3. `bits_iff` (`Cleap/Bridge/REP5Basis.lean`) decides every client of a pair of bits with four
tests: the whole pair, `p.1`, `p.2`, and a shared pair whose second bit is asked for first. For each test there are
two programs here that agree in the other three and differ in it.

So the first basis, the whole pair and both projections, decides the clients that use their value once, and **fails
as soon as a client may share the value** and ask for the second bit first (`first_basis_fails`).
-/

namespace Cleap.Tests.REP5Independent

open Cleap.Trace Cleap.Trace.Obs Cleap.Tests.TraceCount

/-- Two programs agree in each of the four tests, or not: the whole pair, `p.1`, `p.2`, both with the second first. The
runs are those with at most `n` alternatives. -/
def four (n : Nat) (e e' : Tm [] Bits) : Bool × Bool × Bool × Bool :=
  (agreeTo n e e', agreeTo n (.fst e) (.fst e'), agreeTo n (.snd e) (.snd e'),
    agreeTo n (.letS e backward) (.letS e' backward))

/-- Two outcomes at one list tell two programs apart. -/
theorem not_agree {a : Ty} {e e' : Tm [] a} (ks : List Bool) (h : outcome (run e ks) ≠ outcome (run e' ks)) :
    ¬ Agree e e' := fun hA => h (hA ks)

/-! ## The projections

One choice that both fields demand, against the same choice in one field: who asks for both bits meets it once. -/

/-- `let x := false <|> false; (x, x)`. -/
def both : Tm [] Bits := .letS (zz 1) (.pair (.var .here) (.var .here))
/-- `(false, false <|> false)`. -/
def second : Tm [] Bits := .pair (.lit false) (zz 1)
/-- `(false <|> false, false)`. -/
def first : Tm [] Bits := .pair (zz 1) (.lit false)

/-- **Only `p.1` tells these apart.** -/
theorem needs_fst : Agree both second ∧ ¬ Agree (.fst both) (.fst second) ∧ Agree (.snd both) (.snd second) ∧
    Agree (.letS both backward) (.letS second backward) :=
  ⟨agree_of_bound 1 (by decide), not_agree [] (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide)⟩

/-- **Only `p.2` tells these apart.** -/
theorem needs_snd : Agree both first ∧ Agree (.fst both) (.fst first) ∧ ¬ Agree (.snd both) (.snd first) ∧
    Agree (.letS both backward) (.letS first backward) :=
  ⟨agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), not_agree [] (by decide), agree_of_bound 1 (by decide)⟩

/-! ## The two orders

Two coins at the same place. One field demands the coin `x` and drops it. The other demands both and returns the one
that it met last. Alone, neither field tells which coin it asks for first. After the field that drops `x`, the other
meets one that is known already, and it matters which it returns. -/

/-- Two shared coins at the place 1. -/
abbrev Coins : Ctx := [.shared Bit, .shared Bit]
abbrev x : Tm Coins Bit := .var (.there .here)
abbrev y : Tm Coins Bit := .var .here
def coins (t : Tm Coins Bits) : Tm [] Bits := .letS (coin 1) (.letS (coin 1) t)

/-- Demand `u` and return `false`. -/
def drop (u : Tm Coins Bit) : Tm Coins Bit := .ite u (.lit false) (.lit false)
/-- Demand `u`, then `v`, and return `v`. -/
def andThen (u v : Tm Coins Bit) : Tm Coins Bit := .ite u v v

/-- **Only the whole pair tells these apart**: `(x; false, x then y)` and `(x; false, y then x)`. -/
theorem needs_whole : ¬ Agree (coins (.pair (drop x) (andThen x y))) (coins (.pair (drop x) (andThen y x))) ∧
    Agree (.fst (coins (.pair (drop x) (andThen x y)))) (.fst (coins (.pair (drop x) (andThen y x)))) ∧
    Agree (.snd (coins (.pair (drop x) (andThen x y)))) (.snd (coins (.pair (drop x) (andThen y x)))) ∧
    Agree (.letS (coins (.pair (drop x) (andThen x y))) backward)
      (.letS (coins (.pair (drop x) (andThen y x))) backward) :=
  ⟨not_agree [false, true] (by decide), agree_of_bound 1 (by decide), agree_of_bound 2 (by decide),
    agree_of_bound 2 (by decide)⟩

def inOrder : Tm [] Bits := coins (.pair (andThen x y) (drop x))
def outOfOrder : Tm [] Bits := coins (.pair (andThen y x) (drop x))

/-- **Only the reverse order tells these apart**: `(x then y, x; false)` and `(y then x, x; false)`. -/
theorem needs_backward : Agree inOrder outOfOrder ∧ Agree (.fst inOrder) (.fst outOfOrder) ∧
    Agree (.snd inOrder) (.snd outOfOrder) ∧ ¬ Agree (.letS inOrder backward) (.letS outOfOrder backward) :=
  ⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide), agree_of_bound 1 (by decide),
    not_agree [false, true] (by decide)⟩

/-- What the separating client sees: after the second field has met `false`, the first field returns the coin that
is still open, or that one. The alternatives and the places are the same, and the value isn't. -/
example : outcome (run (.letS inOrder backward) [false, true]) =
    .ok (false, true) [⟨1, false⟩, ⟨1, true⟩] [] := by decide
example : outcome (run (.letS outOfOrder backward) [false, true]) =
    .ok (false, false) [⟨1, false⟩, ⟨1, true⟩] [] := by decide

/-- **The first basis isn't enough for shared values**: agreement for every consumer that uses its hole once doesn't
give agreement for every client that shares it. -/
theorem first_basis_fails : ¬ ∀ e e' : Tm [] Bits,
    (∀ {b : Ty} (k : Client false Bits b), Agree (k.plug e) (k.plug e')) →
    ∀ {b : Ty} (t : Tm [.shared Bits] b), Agree (.letS e t) (.letS e' t) := fun h =>
  needs_backward.2.2.2 (h inOrder outOfOrder
    (client_bits.mpr ⟨needs_backward.1, needs_backward.2.1, needs_backward.2.2.1⟩) backward)

/-- **Nor for code that is run afresh**: a client may keep one of the runs and ask it in the reverse order. -/
theorem first_basis_fails_code : ¬ ∀ e e' : Tm [] Bits,
    (∀ {b : Ty} (k : Client false Bits b), Agree (k.plug e) (k.plug e')) →
    ∀ {b : Ty} (t : Tm [.code Bits] b), Agree (.letN e t) (.letN e' t) := fun h =>
  not_agree (e := .letN inOrder (.letS (.call .here) (.pair (.snd (.var .here)) (.fst (.var .here)))))
    (e' := .letN outOfOrder (.letS (.call .here) (.pair (.snd (.var .here)) (.fst (.var .here))))) [false, true]
    (by decide) (h inOrder outOfOrder
      (client_bits.mpr ⟨needs_backward.1, needs_backward.2.1, needs_backward.2.2.1⟩) _)

/-! ## The number of tests -/

/-- The type of bits has one test, a pair of bits four, and a pair of a bit and a pair fifteen. -/
theorem how_many : (tests .bit).length = 1 ∧ (tests Bits).length = 4 ∧ (tests (.pair .bit Bits)).length = 15 := by
  decide

/-- info: 'Cleap.Trace.Obs.tests_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tests_iff
/-- info: 'Cleap.Trace.Obs.bits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bits_iff
/-- info: 'Cleap.Trace.Obs.client_iff' does not depend on any axioms -/
#guard_msgs in #print axioms client_iff
/-- info: 'Cleap.Tests.REP5Independent.first_basis_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_basis_fails

end Cleap.Tests.REP5Independent
