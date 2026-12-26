import Cleap.Bridge.M65Reply
import Cleap.Bridge.NegTableGen

/-! The message of a record (step M65). Private to this directory. -/

namespace Cleap.Bridge.M65Reply

open Cleap.Source (Ctx Ty Tm Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV Reason)
open Cleap.Bridge.Diff (Edge)
open Cleap.Bridge.LeastPoint (Row)
open Cleap.Bridge.AnyWitness (Why)
open Cleap.Bridge.LineMember
open Cleap.Bridge.AbsCases (RootX)
open KicsLean.Graph (CutEvent)


/-- The private unknowns' names, outermost first, as many as a tree's numbers. -/
def treeNames (ops : List String) : List Row → List String
  | .split _ _ _ _ us :: _ => (ops.take us.length).reverse
  | _ => []

/-- As the command writes them. -/
def cutsText (cs : List CutEvent) : String :=
  if cs.isEmpty then "none" else ", ".intercalate (cs.map renderCut)

/-- The alternatives' lines, with their certificates. -/
def linesText (ops : List String) (cs : List ValRule.LineCert) (ls : List (List Bool × Nat × Option Reason × List Edge)) : String :=
  "\n".intercalate ((ls.zip cs).zipIdx.map fun (((p, k, r, es), c), i) =>
    let names := NegTableGen.lineNames ops k
    NegTableGen.lineText (i + 1) p names c (r.map (·.render names)) es)

/-- The text of a detail, after a line break; nothing where there is none. `ops` are the operands' names, innermost first. -/
def ValueDetail.text (ops : List String) (st : Status libXV.Cert libXV.Root) : ValueDetail → String
  | .nothing => ""
  | .path i n p => s!"\nthe result is alternative {i} of {n} ({pathText p})"
  | .reason r => s!"\nreason: {r.render ops}"
  | .lines ls => match st with
    | .certified (.inr (.alternatives cs)) _ => s!"\nreason: each of the {cs.length} alternatives excludes it:\n{linesText ops cs ls}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .certified (.inr (.guardsTree ss)) _ => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .valueTree rows => match st with
    | .certified (.inr (.valueTree ss)) _ =>
      s!"\nreason: with the value for the result, every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .undecided i (some u) => s!"\nreason: alternative {i} is {u.render}"
  | .undecided i none => s!"\nreason: alternative {i} is undecided"
  | .unread u => s!"\nreason: {u.render}"

/-- The names for the numbers in a missing answer. -/
def whyNames (ops : List String) : Why → List String
  | .clash _ us => (ops.take us.length).reverse
  | .shared w _ => (ops.take (AnyWitness.openReached w).length).reverse
  | .cycle _ => ops.reverse
  | _ => []

def AnyDetail.text {a : Ty} (ops : List String) (st : AnyStatus libXV.Cert libXV.Root (Val a)) : AnyDetail → String
  | .nothing => ""
  | .cycles ls => match st with
    | .absent (.inr (.alternatives cs)) =>
      s!"\nreason: none of the {cs.length} alternatives has a result:\n{linesText ops cs (ls.map fun (p, k, es) => (p, k, none, es))}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .absent (.inr (.guardsTree ss)) => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .lineWhy i w => match w with
    | .clash .. | .cycle .. | .tree _ =>
      "\nreason: no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table"
    | w => s!"\nreason: alternative {i} is {w.render []}"
  | .why w => s!"\nreason: {w.render (whyNames ops w)}"

def leftOutLine : Option RootX → String
  | none => ""
  | some r => s!"\nbeside the table: {AnyWitness.leftOutText r.label}"

/-- **The message of `#logic_neg_show`**, from the record. -/
def valueText (ops : List String) (r : ValueReply) : String :=
  let privs := match r.status with
    | .hasResult _ us => (ops.take us.length).reverse
    | _ => []
  s!"{r.status.render libXV r.names privs}{r.detail.text ops r.status}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

def anyText {a : Ty} (ops : List String) (r : AnyReply a) : String :=
  let privs := match r.status with
    | .hasResult _ (.generated (.leastNumbers us)) | .hasResult _ (.generated (.sharedNumbers us)) => (ops.take us.length).reverse
    | _ => match r.detail with
      | .why w => whyNames ops w
      | _ => []
  s!"{r.status.render libXV r.names valText privs}{r.detail.text ops r.status}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

end Cleap.Bridge.M65Reply
