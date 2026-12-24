import Cleap.Bridge.V28Write

/-!
# Cleap.Bridge.V29Write: the rest of a unit of `List.filter`'s class, written (step V29)

doc/TASK-V29.md. Step V27 writes the arm of a level with its calls in it, from the unit's term, and step V28 the
matcher that the calls are handed to. What a unit runs beside them is here: the level's other arms, and the fuel
function. They are made from two names and the class's types, and nothing here looks at what the names stand for.
They aren't made from the equations of `V20Filter.IsFilterG` and `IsFilterL` either, which the class's own checks
have: `Cleap.Bridge.V29Tests` compares the texts.

`write` is all that the class wrote until step V33. Production has the templates of `Cleap.Bridge.V31Templates` since,
and this elaborates its text in the scope of its caller. It is kept for the tests, as a second text and for what a
scope can do to it.
-/

namespace Cleap.Bridge.V29Write

open Lean Meta Elab Term
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Bridge.V24Evidence (elabClosed)
open Cleap.Meta.PairGen (G3Function G3Written)

/-- **The arms of a level beside `cons`.** `G` is the level, by name alone. A choice and a guard go on with
the level at the same supply, a hole goes to the level below at that supply, and the others run nothing. -/
def levelArms (G : Name) : TermElabM G3Function := do
  let G' := mkIdent G
  -- the result of each arm, by its type
  let arm (e : Term) : TermElabM Term := `((($e) : _root_.List.L α))
  let level (c : Name) (body : Term) : TermElabM (Name × Expr) := return (c, ← elabClosed (← `(
    fun (α : Type) (_ : KicsLean.NonDet α)
      (k : KicsLean.Supply → Cleap.Bridge.V20Filter.Pred α → _root_.List.L α → _root_.List.L α) (n : Nat)
      (s : KicsLean.Supply) (p : Cleap.Bridge.V20Filter.Pred α) (_ : _root_.List.L α) => $body))
    (← mkFreshExprMVar none))
  return { name := G, on := 6, arms := [
    ← level ``List.L.nil (← arm (← `(_root_.List.L.nil))),
    ← level ``List.L.choice (← `(fun (i : KicsLean.ID) (ars : List Nat) (alts : Nat → _root_.List.L α) =>
      $(← arm (← `(KicsLean.NonDet.choice i ars fun j => $G' k n s p (alts j)))))),
    ← level ``List.L.fail (← arm (← `(KicsLean.NonDet.fail))),
    ← level ``List.L.hole (← `(fun (i : KicsLean.ID) => $(← arm (← `(_root_.List.L.narrow i (k s p)))))),
    ← level ``List.L.guard (← `(fun (g : KicsLean.ID) (cn : KicsLean.Constraint) (x : _root_.List.L α) =>
      $(← arm (← `(KicsLean.NonDet.guard g cn ($G' k n s p x)))))),
    ← level ``List.L.cut (← arm (← `(KicsLean.NonDet.cut)))] }

/-- **The arms of a unit's fuel function.** `L` is the function and `G` the unit's level, by name alone, and
by the type that `L` is declared with: a predicate's type can be written in more than one way. It calls the level
once, at its own fuel, and hands it the fuel function one below, or nothing but a cut at 0. -/
def fuelArms (L G : Name) : TermElabM G3Function := do
  let (L', G') := (mkIdent L, mkIdent G)
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun inst => do
      withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m => do
        let ty ← inferType (mkApp3 (mkConst L) α inst n)
        let m' ← exprToSyntax m
        let zero ← elabClosed (← `(fun s p x => $G' (fun _ _ _ => KicsLean.NonDet.cut) 0 s p x)) ty
        let succ ← elabClosed (← `(fun s p x => $G' (fun s p t => $L' $m' s p t) ($m' + 1) s p x)) ty
        return { name := L, on := 2, arms := [
          (``Nat.zero, ← mkLambdaFVars #[α, inst, n] zero), (``Nat.succ, ← mkLambdaFVars #[α, inst, n, m] succ)] }

/-- **What the class wrote for a unit**: the arm of its step for this term and this table, its matcher,
its level's other arms, and its fuel function. -/
def write (u : Subject) (term table : Expr) : MetaM G3Written := do
  let .str m "L" := u.matcher | throwError "the matcher `{u.matcher}` is not a lifted one"
  let functions : TermElabM (List G3Function) := do
    return (← V28Write.matcherArms u.matcher (m ++ `G)) ++ [← levelArms u.G, ← fuelArms (u.unit ++ `L) u.G]
  return { arm := ← V27Write.write u term table, functions := ← functions.run' }

end Cleap.Bridge.V29Write
