import Cleap.Bridge.V27Write

/-!
# Cleap.Bridge.V28Write: the matcher of `List.filter`'s class, written (step V28.1)

doc/TASK-V28.md U1. A step of the class delays its calls and hands them to a matcher on a Boolean. That the matcher
runs the one that its scrutinee selects, once, and no other, is a fact about its text: no value shows a second
run whose result is discarded. So the class writes the matcher, as it writes the step's arm
(`Cleap.Bridge.V27Write`), and the validator compares (`PairGen.functionFault?`).

`matcherArms` makes the arms from the names of the matcher's two functions and from the class's types. It doesn't
look at what the names stand for. It isn't made from the equations of `V20Filter.IsCaseBoolG` and `IsCaseBoolL`
either, which the class's own check has: `Cleap.Bridge.V28Tests` compares the two texts.
-/

namespace Cleap.Bridge.V28Write

open Lean Meta Elab Term
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Bridge.V24Evidence (elabClosed)
open Cleap.Meta.PairGen (G3Function G3Written)

/-- **The arms of a matcher on a Boolean with two delayed lists. Trusted** (U1). `M` is its fuel level and `G` its
level, both by name alone. A choice and a guard go on with the level, a hole goes to the level below, and a value
runs its own continuation, once. -/
def matcherArms (M G : Name) : TermElabM (List G3Function) := do
  let (M', G') := (mkIdent M, mkIdent G)
  -- the result of each arm, by its type
  let arm (e : Term) : TermElabM Term := `((($e) : _root_.List.L γ))
  let level (c : Name) (body : Term) : TermElabM (Name × Expr) := return (c, ← elabClosed (← `(
    fun (γ : Type) (_ : KicsLean.NonDet γ) (k : _root_.Bool.L → _root_.List.L γ) (n : Nat)
      (c c₁ : Unit → _root_.List.L γ) (_ : _root_.Bool.L) => $body)) (← mkFreshExprMVar none))
  let fuel (c : Name) (body : Term) : TermElabM (Name × Expr) := return (c, ← elabClosed (← `(
    fun (γ : Type) (_ : KicsLean.NonDet γ) (_ : Nat) => $body)) (← mkFreshExprMVar none))
  return [
    { name := G, arms := [
      ← level ``Bool.L.false (← arm (← `(c ()))),
      ← level ``Bool.L.true (← arm (← `(c₁ ()))),
      ← level ``Bool.L.choice (← `(fun (i : KicsLean.ID) (ars : List Nat) (alts : Nat → _root_.Bool.L) =>
        $(← arm (← `(KicsLean.NonDet.choice i ars fun j => $G' k n c c₁ (alts j)))))),
      ← level ``Bool.L.fail (← arm (← `(KicsLean.NonDet.fail))),
      ← level ``Bool.L.hole (← `(fun (i : KicsLean.ID) => $(← arm (← `(_root_.Bool.L.narrow i k))))),
      ← level ``Bool.L.guard (← `(fun (g : KicsLean.ID) (cn : KicsLean.Constraint) (x : _root_.Bool.L) =>
        $(← arm (← `(KicsLean.NonDet.guard g cn ($G' k n c c₁ x)))))),
      ← level ``Bool.L.cut (← arm (← `(KicsLean.NonDet.cut)))] },
    { name := M, arms := [
      ← fuel ``Nat.zero (← `(fun (c c₁ : Unit → _root_.List.L γ) (x : _root_.Bool.L) =>
        $G' (fun _ => KicsLean.NonDet.cut) 0 c c₁ x)),
      ← fuel ``Nat.succ (← `(fun (m : Nat) (c c₁ : Unit → _root_.List.L γ) (x : _root_.Bool.L) =>
        $G' (fun t => $M' m c c₁ t) (m + 1) c c₁ x))] }]

/-- **What the class writes for a unit. Trusted**: the arm of its step for this term and this table, and its
matcher. -/
def write (u : Subject) (term table : Expr) : MetaM G3Written := do
  let .str m "L" := u.matcher | throwError "the matcher `{u.matcher}` is not a lifted one"
  return { arm := ← V27Write.write u term table, functions := ← (matcherArms u.matcher (m ++ `G)).run' }

end Cleap.Bridge.V28Write
