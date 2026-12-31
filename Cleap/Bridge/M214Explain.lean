import Cleap.Bridge.M191Explain

/-!
# Cleap.Bridge.M214Explain: how much is excluded where the result of a query without a choice is a sum (step M214, an experiment)

doc/TASK-LEAN-AFTER-1570.md M214; doc/reports/REPORT-M214.md. `#m214_show e` is `#logic_neg_show (explaining) e` with one difference, and no other command uses it. For a query without a choice, step M184 can compare the requested value with the guards only if the result is one unknown, or one more or less.

**A query without a choice is a query with one alternative.** So where step M184 gives a reason, the evidence is read as evidence for that one alternative, by the readers of steps M191 and M201: a coefficient for each unknown, so that `x + x` is `2·x`, also by another name, and `x + y` a sum of two. Lean's kernel computes `M201Sum.explainPieces` or
`M191Parts.explainNone` on the query itself, and `pieces_ok` and `none_ok` are about the query as it was written. The words are step M184's. If nothing is read here either, step M184's reason stays.
-/

open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M214Explain

open Lean Meta Elab
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M177Convert (Says)
open Cleap.Bridge.M201Sum (Piece)
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.ValRule (LineCert libXV)

/-- The evidence of a query without a choice, as that of its one alternative. -/
def oneOf : libXV.Cert → Option (List LineCert)
  | .inr c => c.line?.map ([·])
  | .inl _ => none

/-- What a piece says, for step M184's words. They need no tree, so that of a sum is left empty. -/
def saysOf : Piece → Says
  | .plain (.value x) => .value x
  | .plain (.nothing x) => .nothing x
  | .sum x => .value ⟨⟨x.shown, true⟩, x.scope, x.cases, .leaf ⟨[], []⟩⟩

/-- **The explanation as evidence for one alternative**, or `none`. `change` is for the tests: wrong evidence. -/
def oneText (a : Asked) (change : List LineCert → List LineCert := id) : MetaM (Option String) := do
  match ← M191Explain.explained a change oneOf with
  | .ok { requested, ways := [x], .. } => return some (M184Explain.text x.names x.rows (requested.getD 0) (saysOf x.piece))
  | _ => return none

/-- The reasons of step M184 after which the evidence is read again. The others are about no evidence, or about a choice. -/
def again : Why → Bool
  | .value | .otherRule | .cycle => true
  | _ => false

/-- **The explanation of a table's answer**: that of `#logic_neg_show (explaining)`, and where it only gives a reason, this step's if there is one. -/
def explanation (a : Asked) : MetaM String := M184Explain.explanation a (M191Explain.choiceText a) fun w => if again w then some (oneText a) else none

/-- `#m214_show e`: `#logic_neg_show (explaining) e`, which also explains a sum in a query without a choice. Experimental (step M214). -/
syntax (name := m214Show) "#m214_show " term : command

@[command_elab m214Show] def elabM214Show : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[1]⟩
      let reply ← M184Explain.shownText a
      return s!"{reply}\n{← explanation a}")

end Cleap.Bridge.M214Explain
