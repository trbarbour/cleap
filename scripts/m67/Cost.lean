import Seek
import Prove

/-!
# The kernel's cost of a miss: replay against evidence (step M67), private to this directory

* `m67_cost SOURCE STEP REPEAT`: for every STEP-th request of the source that the command's table misses, a line for each claim and way: the source, the key, the repeat,
  the claim (`whole`, or the name of a rule), the way (`replay`, `evidence`, `first`, `search`), microseconds in the kernel, and the size of the evidence as a term.
  A line `HAVE` says which rules the table has and what was found for them.
* `m67_controls SOURCE STEP`: on each of these requests the evidence is spoiled in several ways, and the kernel must refuse each one that the check doesn't
  accept by its definition. What must fail in any case is listed in `controls`. A request that the table certifies gets the evidence of a missed one.
-/

open Lean Meta Elab Command
open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M33First (Ask)
open Cleap.Bridge.M67Miss
open M33

deriving instance ToExpr for Failure

namespace M67

variable (c : Case)

abbrev env : Env c.Γ := Inp.env c.input

/-- The command's search in the request's table finds nothing. -/
def Missed : Prop := match c.ask with
  | .any => libXVChecker.absent c.tbl (env c) c.body = none
  | .value v _ => libXVChecker.check c.tbl (env c) c.body v = none

def misses : Bool := match c.ask with
  | .any => (libXVChecker.absent c.tbl (env c) c.body).isNone
  | .value v _ => (libXVChecker.check c.tbl (env c) c.body v).isNone

def runs (r : libXV.Root) : Bool := match c.ask with
  | .any => (searches.abs r (env c) c.body).isNone
  | .value v _ => (searches.find r (env c) c.body v).isNone

def fails (ws : List Failure) : Bool := match c.ask with
  | .any => absentFails c.tbl (env c) c.body ws
  | .value v _ => checkFails c.tbl (env c) c.body v ws

/-- One rule by its evidence. -/
def one (r : libXV.Root) (w : Failure) : Bool := w.ok (env c) c.body (fun _ => false) r

theorem replayed (h : misses c = true) : Missed c := by
  unfold misses at h; unfold Missed; split at h <;> exact Option.isNone_iff_eq_none.mp h
theorem byFailures (ws : List Failure) (h : fails c ws = true) : Missed c := by
  unfold fails at h; unfold Missed; split at h
  · exact absent_none h
  · exact check_none h
/-- One rule, replayed or by evidence. The second gives the first (`allFail_none`); here only the costs matter. -/
theorem ruleRuns (r : libXV.Root) (h : runs c r = true) : runs c r = true := h
theorem ruleFails (r : libXV.Root) (w : Failure) (h : one c r w = true) : one c r w = true := h

def rules : List (String × libXV.Root) := [("freeN", .inl .freeN), ("guardsClash", .inr .guardsClash)]
def rootExpr : libXV.Root → Expr
  | .inl .freeN => rootOf ``Sum.inl (mkConst ``Cleap.Bridge.AbsCases.RootX.freeN)
  | _ => rootOf ``Sum.inr (mkConst ``Cleap.Bridge.ValRule.ValRoot.guardsClash)
where rootOf (side : Name) (r : Expr) : Expr :=
  mkApp3 (mkConst side [0, 0]) (mkConst ``Cleap.Bridge.AbsCases.RootX) (mkConst ``Cleap.Bridge.ValRule.ValRoot) r

/-- Every `step`-th request, if the table misses it, by the compiled search. -/
def missed (source : String) (step : Nat) : MetaM (Array (Case × Expr)) :=
  return (← requests source).zipIdx.filterMap fun ((c, e), i) => if i % step == 0 && c.plain && misses c then some (c, e) else none

def kind : Failure → String
  | .sum _ => "sum"
  | .case _ => "case"
  | .search => "search"
  | .run => "run"

/-- Microseconds, or none if the premise isn't true for the kernel. Any other error stops the run. -/
def cost (term : Expr) (thm : Name) (args : Array Expr) : MetaM (Option Nat) := do
  let (value, type) ← proof term thm args
  try
    let before ← getEnv
    let t ← add `claim type value
    noOtherAxiom "claim" `claim
    setEnv before
    return some t
  catch ex =>
    let text ← ex.toMessageData.toString
    unless (text.splitOn "declaration type mismatch").length > 1 || (text.splitOn "application type mismatch").length > 1 do throw ex
    return none

def costs (source : String) (step round : Nat) : MetaM Unit := do
  for (c, term) in ← missed source step do
    let e := c.body
    let found := c.tbl.names.map (seek (env c) e)
    let say (claim way : String) (thm : Name) (args : Array Expr) (evidence : Expr) : MetaM Unit := do
      let some t ← cost term thm args | throwError "{c.key}: {claim} {way} is refused"
      IO.println s!"COST\t{source}\t{c.key}\t{round}\t{claim}\t{way}\t{t}\t{evidence.sizeWithoutSharing}"
    if round == 0 then
      IO.println s!"HAVE\t{source}\t{c.key}\t{c.tbl.names.length}\t{" ".intercalate (found.map kind)}"
    let noTerm := mkConst ``Unit.unit
    let mut acts : List (MetaM Unit) := [say "whole" "replay" ``replayed #[] noTerm, say "whole" "evidence" ``byFailures #[toExpr found] (toExpr found)]
    for (name, r) in rules do
      if c.tbl.names.contains r then
        let root := rootExpr r
        acts := acts ++ [say name "replay" ``ruleRuns #[root] noTerm]
        let w := seek (env c) e r
        unless w == .run do acts := acts ++ [say name "evidence" ``ruleFails #[root, toExpr w] (toExpr w)]
        if r == .inr .guardsClash then
          acts := acts ++ [say name "search" ``ruleFails #[root, toExpr Failure.search] (toExpr Failure.search)]
          if let some way := firstWay (env c) e then
            acts := acts ++ [say name "first" ``ruleFails #[root, toExpr (Failure.case way)] (toExpr (Failure.case way))]
    for act in if round % 2 == 0 then acts else acts.reverse do act

/-- Lists that can't pass, whatever the request: an entry left out, one entry twice, the entries of the two rules exchanged, evidence for a rule under
another one, divisor zero, a way that isn't there, a way that ends too early. -/
def controls (names : List libXV.Root) (ws : List Failure) : List (String × List Failure) :=
  let changed (what : String) (f : libXV.Root → Failure → Option Failure) : List (String × List Failure) :=
    let ws' := (names.zip ws).map fun (r, w) => ((f r w).getD w)
    if ws' == ws then [] else [(what, ws')]
  [("skipped", ws.dropLast), ("twice", ws ++ ws.take 1), ("empty", [])]
  ++ changed "exchanged" (fun _ w => match w with
      | .sum _ => some (.case [])
      | .case _ => some (.sum [])
      | _ => none)
  ++ changed "divisor" (fun _ w => match w with | .sum ps => some (.sum (ps.map fun p => (0, p.2))) | _ => none)
  ++ changed "wrong way" (fun _ w => match w with | .case way => some (.case (way ++ [1000])) | _ => none)
  ++ changed "early" (fun _ w => match w with | .case (i :: way) => some (.case ((i :: way).dropLast)) | _ => none)

def spoil (source : String) (step : Nat) : MetaM Unit := do
  let mut other : List (List libXV.Root × List Failure) := []
  for (c, _) in ← missed source step do
    if other.all (·.1 != c.tbl.names) then other := (c.tbl.names, c.tbl.names.map (seek (env c) c.body)) :: other
  for ((c, term), i) in (← requests source).zipIdx do
    if i % step == 0 && c.plain && !misses c then
      if let some (_, ws) := other.find? (·.1 == c.tbl.names) then
        unless (← cost term ``byFailures #[toExpr ws]).isNone do throwError "{c.key}: evidence of another request was accepted"
        IO.println s!"SPOIL\t{source}\t{c.key}\tother request\trefused"
  for (c, term) in ← missed source step do
    let ws := c.tbl.names.map (seek (env c) c.body)
    for (what, ws') in controls c.tbl.names ws do
      let refused := (← cost term ``byFailures #[toExpr ws']).isNone
      unless refused do throwError "{c.key}: {what} was accepted"
      IO.println s!"SPOIL\t{source}\t{c.key}\t{what}\trefused"

syntax "m67_cost " str num num : command
syntax "m67_controls " str num : command
elab_rules : command
  | `(m67_cost $s:str $k:num $n:num) => liftTermElabM (costs s.getString k.getNat n.getNat)
  | `(m67_controls $s:str $k:num) => liftTermElabM (spoil s.getString k.getNat)

end M67
