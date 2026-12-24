import Cleap.Bridge.V23Rec

/-!
# Cleap.Bridge.V31Templates: what a unit of `List.filter`'s class runs, elaborated once (step V31, item 2)

doc/TASK-LEAN-AFTER-476.md, V31. `Cleap.Bridge.V29Write` elaborates the class's text where it is called, so
whatever notation, macro or instance is in scope there has a say in it (REPORT-V30 section 4). Here the same text is
elaborated in this module, as definitions. **They are templates**: a definition takes the functions of a unit as
variables, `Cleap.Bridge.V31Write` puts a unit's names there, and nothing is elaborated again. Lean has checked each
one for every level, matcher and fuel function of the class's types.

**Trusted since step V33**: production's obligation is `Statement`, and its writer gives the other definitions
(`Cleap.Bridge.V33Statement`, `Cleap.Bridge.V31Write`).

This module holds definitions, and no program. Its scope is that of the modules that state the
class's equations and its obligation. No definition here is meant to be called.

A definition's parameters are, in this order: the unit's functions; the variables of the function's unfolding
equation, with the one that it matches on; and the arguments of the constructor.
-/

namespace Cleap.Bridge.V31Templates

open KicsLean (ID Supply Constraint NonDet)
open Cleap.Bridge.V20Filter (Pred)

local notation "BL" => _root_.Bool.L
local notation "LL" => _root_.List.L

/-! ## The types of a unit's functions -/

/-- A level. -/
abbrev Level : Type 1 := ∀ {α : Type} [NonDet α],
  (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α

/-- A fuel function. -/
abbrev Fuel : Type 1 := ∀ {α : Type} [NonDet α], Nat → Supply → Pred α → LL α → LL α

/-- A matcher's level. -/
abbrev MatcherLevel : Type 1 := ∀ {γ : Type} [NonDet γ],
  (BL → LL γ) → Nat → (Unit → LL γ) → (Unit → LL γ) → BL → LL γ

/-- A matcher, by its fuel. -/
abbrev Matcher : Type 1 := ∀ {γ : Type} [NonDet γ], Nat → (Unit → LL γ) → (Unit → LL γ) → BL → LL γ

/-! ## The arms of a level, beside the one with calls -/

/-- What an arm of a level is a function of, whether it uses it or not: the variables of the level's equation, and
then what `F` says. -/
abbrev AtLevel (F : Type → Type) : Type 1 := ∀ (α : Type) (_ : NonDet α) (_ : Supply → Pred α → LL α → LL α)
  (_ : Nat) (_ : Supply) (_ : Pred α) (_ : LL α), F α

def levelNil : AtLevel LL := fun _ _ _ _ _ _ _ => .nil

def levelChoice (G : Level) : AtLevel fun α => ID → List Nat → (Nat → LL α) → LL α :=
  fun _ _ k n s p _ i ars alts => NonDet.choice i ars fun j => G k n s p (alts j)

def levelFail : AtLevel LL := fun _ _ _ _ _ _ _ => NonDet.fail

def levelHole : AtLevel fun α => ID → LL α := fun _ _ k _ s p _ i => _root_.List.L.narrow i (k s p)

def levelGuard (G : Level) : AtLevel fun α => ID → Constraint → LL α → LL α :=
  fun _ _ k n s p _ g c x => NonDet.guard g c (G k n s p x)

def levelCut : AtLevel LL := fun _ _ _ _ _ _ _ => NonDet.cut

/-! ## The arms of a matcher on a Boolean -/

/-- Likewise for a matcher's level. -/
abbrev AtMatcher (F : Type → Type) : Type 1 := ∀ (γ : Type) (_ : NonDet γ) (_ : BL → LL γ) (_ : Nat)
  (_ _ : Unit → LL γ) (_ : BL), F γ

def matcherFalse : AtMatcher LL := fun _ _ _ _ c _ _ => c ()

def matcherTrue : AtMatcher LL := fun _ _ _ _ _ c₁ _ => c₁ ()

def matcherChoice (G : MatcherLevel) : AtMatcher fun γ => ID → List Nat → (Nat → BL) → LL γ :=
  fun _ _ k n c c₁ _ i ars alts => NonDet.choice i ars fun j => G k n c c₁ (alts j)

def matcherFail : AtMatcher LL := fun _ _ _ _ _ _ _ => NonDet.fail

def matcherHole : AtMatcher fun γ => ID → LL γ := fun _ _ k _ _ _ _ i => _root_.Bool.L.narrow i k

def matcherGuard (G : MatcherLevel) : AtMatcher fun γ => ID → Constraint → BL → LL γ :=
  fun _ _ k n c c₁ _ g cn x => NonDet.guard g cn (G k n c c₁ x)

def matcherCut : AtMatcher LL := fun _ _ _ _ _ _ _ => NonDet.cut

def matcherZero (G : MatcherLevel) : ∀ (γ : Type) (_ : NonDet γ) (_ : Nat),
    (Unit → LL γ) → (Unit → LL γ) → BL → LL γ :=
  fun _ _ _ c c₁ x => G (fun _ => NonDet.cut) 0 c c₁ x

def matcherSucc (M : Matcher) (G : MatcherLevel) : ∀ (γ : Type) (_ : NonDet γ) (_ _ : Nat),
    (Unit → LL γ) → (Unit → LL γ) → BL → LL γ :=
  fun _ _ _ m c c₁ x => G (fun t => M m c c₁ t) (m + 1) c c₁ x

/-! ## The arms of a fuel function

A unit may spell the types of its functions' arguments in another way than the class: the lifter writes a predicate's
type out. The arms of the fuel function bind such arguments. So each of their types has a name of its own here, and
the writer puts the unit's spelling in its place: `Own…` is as the fuel function declares it, and `Below…` as the
level declares it for the level below. -/

abbrev OwnSupply (_ : Type) : Type := Supply
abbrev OwnPred (α : Type) : Type := Pred α
abbrev OwnList (α : Type) : Type := LL α
abbrev BelowSupply (_ : Type) : Type := Supply
abbrev BelowPred (α : Type) : Type := Pred α
abbrev BelowList (α : Type) : Type := LL α

def fuelZero (G : Level) : ∀ (α : Type) (_ : NonDet α) (_ : Nat), Supply → Pred α → LL α → LL α :=
  fun α _ _ (s : OwnSupply α) (p : OwnPred α) (x : OwnList α) =>
    G (fun (_ : BelowSupply α) (_ : BelowPred α) (_ : BelowList α) => NonDet.cut) 0 s p x

def fuelSucc (L : Fuel) (G : Level) : ∀ (α : Type) (_ : NonDet α) (_ _ : Nat), Supply → Pred α → LL α → LL α :=
  fun α _ _ m (s : OwnSupply α) (p : OwnPred α) (x : OwnList α) =>
    G (fun (s : BelowSupply α) (p : BelowPred α) (t : BelowList α) => L m s p t) (m + 1) s p x

/-! ## The parts of the arm with calls

That arm is written from the unit's term. One part for each of the term's forms. The operations aren't among them:
they come with the term, in its table. -/

/-- What a part is a function of, whether it uses it or not: the element type and its class, the level below, the
level's number, supply and predicate, and the head and the tail. -/
abbrev AtCons (F : Type → Type) : Type 1 := ∀ (α : Type) (_ : NonDet α) (_ : Supply → Pred α → LL α → LL α)
  (_ : Nat) (_ : Supply) (_ : Pred α) (_ : α) (_ : LL α), F α

/-- The recursion's call at site `d`, on the tail. -/
def partCall (G : Level) : AtCons fun α => Nat → LL α := fun _ _ k n s p _ t d => G k n (Cleap.Supply.site d s) p t

/-- The predicate's call at site `d`, on the head. -/
def partAsk : AtCons fun _ => Nat → BL := fun _ _ _ _ s p h _ d => p (Cleap.Supply.site d s) h

/-- The matcher, on two delayed lists. -/
def partSelect (M : Matcher) : AtCons fun α => LL α → LL α → BL → LL α :=
  fun _ _ _ n _ _ _ _ e₁ e₂ c => M n (fun _ => e₁) (fun _ => e₂) c

/-- A result bound, for what follows. -/
def partBind (T U : Type) (c : T) (e : T → U) : U :=
  let r := c
  e r

/-- A computation delayed, for what follows. -/
def partDelay (T U : Type) (c : T) (e : (Unit → T) → U) : U :=
  let r := fun _ : Unit => c
  e r

/-- A delayed computation run. -/
def partRun (T : Type) (r : Unit → T) : T := r ()

/-- The two types of a result. -/
def typeBool (_ : Type) : Type := BL
def typeList (α : Type) : Type := LL α

/-! ## The obligation -/

/-- **What has to be proved of a unit**, for its functions, its operations and its term. -/
def Statement (L : Fuel) (G : Level) (M : Matcher) (o : ∀ {α : Type} [NonDet α], α → V21Occ.Ops (LL α))
    (e : V23Term.Tm [] [] .list) : Prop :=
  ∀ {α : Type} [inst : NonDet α], V23Rec.Obl (@L α inst) (@G α inst) (@M α inst) (@o α inst) e

end Cleap.Bridge.V31Templates
