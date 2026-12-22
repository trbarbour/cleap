import Cleap.Bridge.V22Read
import Cleap.Tests.RegressCore

/-!
# Cleap.Bridge.V22Twin: levels that differ from `List.zipWith`'s (step V22.2, T3, T4)

doc/TASK-V22.md T3, T4. Hand-written levels of the class of `Cleap.Bridge.V22Zip`, on
`List.zipWith`'s matcher, each with one difference. The lifter gives every call its own site, so it
writes none of them.

* `swapped` (T3): the head's two supplies exchanged, on the right tails. Its own calls are apart; it is
  not `List.zipWith`, whose occurrences do not erase to it (`swapped_not_zipWith`).
* `oneSupply`, `arrowAndRec`, `twoRecs`, `headTwice`: one supply given twice on a path: to the head's
  two arrows, to an arrow and the recursion, to two recursive calls, to two runs of a bound call.
* `sharedRec`: one recursive call, bound, its result read twice (`sharedRec_obl`).
* `wholeList`: a recursive call on the second list instead of its tail. `nilCall`: a call where the
  second list is empty. `heldSupply`: the head's function applied at one arrow and bound.
* `guardAgain`, `selectAgain`, `fuelAgain`: a second run in the guard arm, in the matcher, and in the
  fuel level, that leaves the equations as they are.
* `otherOp` (T4): the same occurrences as `List.zipWith`, under another operation.
-/

namespace Cleap.Bridge.V22Twin

open KicsLean (Supply NonDet)
open Cleap.Bridge.V22Zip

local notation "LL" => _root_.List.L

variable {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ]

/-- An operation on two lists. -/
def glue : LL γ → LL γ → LL γ
  | .nil, y => y
  | x, _ => x

/-- The head's two supplies exchanged. -/
def swapped.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 1 s) h (Cleap.Supply.site 0 s) h')
        (swapped.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => swapped.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (swapped.G k lvl s f y x)
  | .cut => NonDet.cut

/-- One supply for the head's two arrows. -/
def oneSupply.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 0 s) h')
        (oneSupply.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => oneSupply.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (oneSupply.G k lvl s f y x)
  | .cut => NonDet.cut

/-- One supply for the head's second arrow and the recursive call. -/
def arrowAndRec.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
        (arrowAndRec.G k lvl (Cleap.Supply.site 1 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => arrowAndRec.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (arrowAndRec.G k lvl s f y x)
  | .cut => NonDet.cut

/-- Two recursive calls at one supply. -/
def twoRecs.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h') (glue
        (twoRecs.G k lvl (Cleap.Supply.site 2 s) f t' t)
        (twoRecs.G k lvl (Cleap.Supply.site 2 s) f t' t))) y
  | .choice i ars alts => NonDet.choice i ars fun j => twoRecs.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (twoRecs.G k lvl s f y x)
  | .cut => NonDet.cut

/-- One recursive call, its result read twice. -/
def sharedRec.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      let r := (sharedRec.G k lvl (Cleap.Supply.site 2 s) f t' t)
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h') (glue r r)) y
  | .choice i ars alts => NonDet.choice i ars fun j => sharedRec.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (sharedRec.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A delayed call of the head's function, run twice. -/
def headTwice.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      let c := fun _ : Unit => (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
      .cons (c ()) (.cons (c ()) (headTwice.G k lvl (Cleap.Supply.site 2 s) f t' t))) y
  | .choice i ars alts => NonDet.choice i ars fun j => headTwice.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (headTwice.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A recursive call on the whole second list. -/
def wholeList.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' _ =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h') (glue .nil
        (wholeList.G k lvl (Cleap.Supply.site 2 s) f y t))) y
  | .choice i ars alts => NonDet.choice i ars fun j => wholeList.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (wholeList.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A recursive call where the second list is empty. -/
def nilCall.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => nilCall.G k lvl (Cleap.Supply.site 2 s) f .nil t) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
        (nilCall.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => nilCall.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (nilCall.G k lvl s f y x)
  | .cut => NonDet.cut

/-- The head's function applied at one arrow, and bound. -/
def heldSupply.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      let g := f (Cleap.Supply.site 0 s) h
      .cons (g (Cleap.Supply.site 1 s) h') (heldSupply.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => heldSupply.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (heldSupply.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A second recursive call in the guard arm, discarded. -/
def guardAgain.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
        (guardAgain.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => guardAgain.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => 
    let _r := guardAgain.G k lvl s f y x
    NonDet.guard g c (guardAgain.G k lvl s f y x)
  | .cut => NonDet.cut

/-- `List.zipWith`'s occurrences under another operation. -/
def otherOp.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      glue (.cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h') .nil)
        (otherOp.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => otherOp.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (otherOp.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A matcher on a list that runs its second continuation twice and discards one result. -/
def again.G {α β : Type} [NonDet α] [NonDet β] (k : LL α → β) (lvl : Nat) (c : Unit → β)
    (c₁ : α → LL α → β) : LL α → β
  | .nil => c ()
  | .cons h t => let _r := c₁ h t; c₁ h t
  | .choice i ars alts => NonDet.choice i ars fun j => again.G k lvl c c₁ (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i k
  | .guard g cn x => NonDet.guard g cn (again.G k lvl c c₁ x)
  | .cut => NonDet.cut

/-- Its fuel levels. -/
def again.L {α β : Type} [NonDet α] [NonDet β] : Nat → (Unit → β) → (α → LL α → β) → LL α → β
  | 0 => fun c c₁ x => again.G (fun _ => NonDet.cut) 0 c c₁ x
  | m + 1 => fun c c₁ x => again.G (fun x => again.L m c c₁ x) (m + 1) c c₁ x

/-- The matcher that runs its continuation twice. -/
def selectAgain.G {γ : Type} [NonDet γ] (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    again.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
        (selectAgain.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => selectAgain.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (selectAgain.G k lvl s f y x)
  | .cut => NonDet.cut

/-- A level like `List.zipWith`'s, for the fuel levels below. -/
def fuelAgain.G (k : Supply → HeadFn α β γ → LL β → LL α → LL γ) (lvl : Nat) (s : Supply)
    (f : HeadFn α β γ) (y : LL β) : LL α → LL γ
  | .nil => .nil
  | .cons h t =>
    List.zipWith.M1.L lvl (fun _ => .nil) (fun h' t' =>
      .cons (f (Cleap.Supply.site 0 s) h (Cleap.Supply.site 1 s) h')
        (fuelAgain.G k lvl (Cleap.Supply.site 2 s) f t' t)) y
  | .choice i ars alts => NonDet.choice i ars fun j => fuelAgain.G k lvl s f y (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s f y)
  | .guard g c x => NonDet.guard g c (fuelAgain.G k lvl s f y x)
  | .cut => NonDet.cut

/-- Fuel levels that make their call twice and discard one result. -/
def fuelAgain.L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ
  | 0 => fun s f x y => fuelAgain.G (fun _ _ _ _ => NonDet.cut) 0 s f y x
  | n + 1 => fun s f x y =>
    let _r := fuelAgain.G (fun s f y x => fuelAgain.L n s f x y) (n + 1) s f y x
    fuelAgain.G (fun s f y x => fuelAgain.L n s f x y) (n + 1) s f y x

/-- `swapped`'s fuel levels. -/
def swapped.L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ
  | 0 => fun s f x y => swapped.G (fun _ _ _ _ => NonDet.cut) 0 s f y x
  | n + 1 => fun s f x y => swapped.G (fun s f y x => swapped.L n s f x y) (n + 1) s f y x

/-- `otherOp`'s fuel levels. -/
def otherOp.L : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ
  | 0 => fun s f x y => otherOp.G (fun _ _ _ _ => NonDet.cut) 0 s f y x
  | n + 1 => fun s f x y => otherOp.G (fun s f y x => otherOp.L n s f x y) (n + 1) s f y x

/-- The fuel levels over a step, as the lifter builds them. -/
def levels (G : Level α β γ) : Nat → Supply → HeadFn α β γ → LL α → LL β → LL γ
  | 0 => fun s f x y => G (fun _ _ _ _ => NonDet.cut) 0 s f y x
  | n + 1 => fun s f x y => G (fun s f y x => levels G n s f x y) (n + 1) s f y x

/-! ## What the data says of them -/

open Cleap.Bridge.V21Occ (Ops)
open Cleap.Bridge.V21ListCase

/-- `List.zipWith`'s occurrences: nothing where the second list is empty; else the head's call at
sites `0` and `1`, and the recursive call at site `2`. -/
def zipStep : Step := ⟨.op0 0, .op2 0 (.head 0 1) (.call 2)⟩

/-- `sharedRec`'s: the recursive call bound, and read twice. -/
def sharedStep : Step := ⟨.op0 0, .letV (.call 2) (.op2 1 (.head 0 1) (.op2 0 (.ref 0) (.ref 0)))⟩

/-- The operation of the arm where the second list is empty. -/
def opsNil (_ : α) : Ops (Two γ) := .ofLists (.ofL .fail) [.ofL .nil] [] []

/-- The operation of the other arm. -/
def opsCons (_ : α) (_ : β) : Ops (Two γ) :=
  .ofLists (.ofL .fail) [] [] [fun r r' => .ofL (.cons r.elt r'.lst)]

/-- The operations of `sharedRec` and `twoRecs`, innermost first. -/
def opsGlue (_ : α) (_ : β) : Ops (Two γ) :=
  .ofLists (.ofL .fail) [] []
    [fun r r' => .ofL (glue r.lst r'.lst), fun r r' => .ofL (.cons r.elt r'.lst)]

/-- **T3.** `List.zipWith`'s occurrences do not erase to `swapped`'s equation, although every call is
on the right heads and tails: the first arrow's supply is the second's. -/
theorem swapped_not_zipWith :
    ¬ Erases (swapped.G (α := Cleap.Std.N.L) (β := Cleap.Std.N.L) (γ := Cleap.Std.N.L))
      List.zipWith.M1.L opsNil opsCons zipStep := by
  intro h
  -- a function that tells the supply of its first arrow
  have e := h (fun _ _ _ _ => .nil) 0 [] (fun s _ _ _ => if s = [0] then .zero else .fail)
    (.cons .zero .nil) .zero .nil
  have e := congrArg (fun l : LL Cleap.Std.N.L => match l with
    | .cons .zero _ => true
    | _ => false) e
  exact Bool.noConfusion (e : false = true)

/-- `List.zipWith`'s matcher runs the continuation its scrutinee selects. -/
theorem zipMatcher : ListCase (List.zipWith.M1.L (β := β) (γ := γ)) :=
  listCase_of (G := List.zipWith.M1.G) ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **A result read twice is one call**: `sharedRec` meets the obligation. -/
theorem sharedRec_obl : ZipObl (levels (sharedRec.G (α := α) (β := β) (γ := γ))) sharedRec.G
    List.zipWith.M1.L opsNil opsGlue sharedStep :=
  zipObl_of ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    (fun _ _ _ _ _ _ _ => rfl) zipMatcher (by decide) (by decide)

/-- **Two calls at one supply have the same equation**: `sharedRec`'s occurrences erase to
`twoRecs`'s. Only a reading of the body before inlining tells the two apart. -/
theorem sharedRec_erases_twoRecs : Erases (twoRecs.G (α := α) (β := β) (γ := γ)) List.zipWith.M1.L
    opsNil opsGlue sharedStep := fun _ _ _ _ _ _ _ => rfl

/-- The occurrences of `twoRecs`. -/
def twoRecsStep : Step := ⟨.op0 0, .op2 1 (.head 0 1) (.op2 0 (.call 2) (.call 2))⟩

/-- `twoRecs` fails H1: on a second list `cons h t`, its two recursive calls are given one supply. -/
theorem twoRecs_fails (h : β) (t : LL β) (n : Nat) : ¬ OnePer n (.cons h t) twoRecsStep := by
  intro H
  have run : ∀ c ∈ twoRecsStep.cons.calls [], Runs n (.cons h t) twoRecsStep [] (c.under 1) :=
    fun c hc => ⟨some (h, t), .cons, c, hc, rfl⟩
  have := H (run ⟨[1, 0], 2, .self⟩ (by decide)) (run ⟨[1, 1], 2, .self⟩ (by decide))
    (.inl (List.prefix_refl _)) rfl
  exact absurd this (by decide)

/-- **W2, two alternatives.** One supply given in each arm is given once on every path. -/
theorem alternatives_once (n : Nat) (y : LL β) : OnePer n y ⟨.call 2, .call 2⟩ :=
  onePer_of_linear (by decide) n y

end Cleap.Bridge.V22Twin
