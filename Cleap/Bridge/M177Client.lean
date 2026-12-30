import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.M177Convert

/-!
# Cleap.Bridge.M177Client: queries whose tables answer by cases, and a command that converts the evidence (step M177, an experiment)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. `#logic_m177 ans` takes the evidence out of the table's answer `ans` about one value, converts it, and lets Lean's kernel check the tree **on the answer's own query, input and value**. It
prints what the tree excludes. Where nothing is converted it says why. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M177Client

/-! ## Queries -/

/-- A multiple of 5, or one more: `5x ≤ a ≤ 5x + 1`. The numbers 2, 3 and 4 are in a gap, between results. -/
@[logic] def gap : N :=
  let a : N := free; let x : N := free
  atom!(5 * x ≤ a) &> atom!(a ≤ 5 * x + 1) &> a
#logic_graph gap
#logic_neg_table gap rules [guardAtom, letFree, valueClash, guardsClash]

/-- A guard to share out: `3 ≤ x + y`, and the result is at least both. So it is at least 2. -/
@[logic] def least : N :=
  let a : N := free; let x : N := free; let y : N := free
  atom!(3 ≤ x + y) &> atom!(x ≤ a) &> atom!(y ≤ a) &> a
#logic_graph least
#logic_neg_table least rules [guardAtom, letFree, valueClash, guardsClash]

/-- **The sides of a gap by cases**: `1 ≤ x + y`. With an `x` the result is at most `2k`, and with a `y` it is at least `2k + 5`. So 1 to 4 above `2k` are no results. `x` and `y` are at most 1. -/
@[logic] def twoWays : N :=
  let k : N := free
  let a : N := free; let x : N := free; let y : N := free
  atom!(1 ≤ x + y) &> atom!(a + 9 * x ≤ 2 * k + 9) &> atom!(2 * k + 5 * y ≤ a) &> atom!(x ≤ 1) &> atom!(y ≤ 1) &> a
#logic_graph twoWays public k
#logic_neg_table twoWays rules [guardAtom, letFree, valueClash, guardsClash]

/-- As `least`, with two guards that play no part and one guard twice. -/
@[logic] def repeated : N :=
  let a : N := free; let x : N := free; let y : N := free
  atom!(x ≤ 9) &> atom!(3 ≤ x + y) &> atom!(x ≤ a) &> atom!(x ≤ a) &> atom!(3 ≤ x + y) &> atom!(y ≤ a) &> a
#logic_graph repeated
#logic_neg_table repeated rules [guardAtom, letFree, valueClash, guardsClash]

/-- Two guards to share out, one in the cases of the other: `k ≤ x + y` and `k ≤ u + v`, with `x + u ≤ a` and `y + v ≤ a`. So the result is at least `k`. -/
@[logic] def deep : N :=
  let k : N := free
  let a : N := free; let x : N := free; let y : N := free; let u : N := free; let v : N := free
  atom!(k ≤ x + y) &> atom!(k ≤ u + v) &> atom!(x + u ≤ a) &> atom!(y + v ≤ a) &> a
#logic_graph deep public k
#logic_neg_table deep rules [guardAtom, letFree, valueClash, guardsClash]

def runG : RunReport gap.ctx gap.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport least.ctx least.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport twoWays.ctx twoWays.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport repeated.ctx repeated.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runD : RunReport deep.ctx deep.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M177Convert
open Cleap.Bridge.AbsCases (numD)
open Cleap.Bridge.M168Split (Joint)

/-! ## The words -/

def _root_.Cleap.Bridge.M177Tree.Why.text : Why → String
  | .noEvidence => "the table has no evidence against this value"
  | .absence => "an absence rule has no rows with multipliers"
  | .otherRule => "this rule goes over the numbers that give the value, so there is no climb to follow"
  | .value => "the result isn't an unknown, or one more or less, so the value has no rows"
  | .choice => "the evidence is for the alternatives of a choice, and each has its own guards"
  | .cycle => "a cycle among the guards may use rounded bounds, and no sum of rows does"
  | .malformed => "the nodes don't fit the guards"

def sideText (value : Nat) : Joint → String
  | .every => "every result"
  | .upTo => s!"every result up to {value}"
  | .from => s!"every result from {value} on"
  | .only => s!"only {value}"

def assumedText (a : Assume) : String := if a.above then s!"unknown {a.unknown} ≥ {a.k + 1}" else s!"unknown {a.unknown} ≤ {a.k}"

def list (xs : List String) : String := if xs.isEmpty then "none" else ", ".intercalate xs

def _root_.Cleap.Bridge.M177Convert.Converted.text (form : String) (value : Nat) (c : Converted) : String :=
  let numbers (gs : List Nat) := list (gs.map (toString <| · + 1))
  let case (assumed : List Assume) (gs : List Nat) (rest : String) := s!"\n- if {list (assumed.map assumedText)}: guards {numbers gs}{rest}"
  let (scope, shown, cases) : String × List Nat × List String := match c.says with
    | .value x => (sideText value x.scope, x.shown.guards, x.cases.map fun (k : Case) => case k.assumed k.guards s!", excludes {sideText value (ofScope k.scope)}")
    | .nothing x => ("every result", x.shown, x.cases.map fun (k : List Assume × List Nat) => case k.1 k.2 "")
  s!"{form}, {c.nodes} nodes: {size c.tree} leaves, at most {depth c.tree} assumptions\nexcluded: {scope}, by guards {numbers shown}, whatever the others are{"".intercalate cases}"

open Lean Elab in
/-- `#logic_m177 ans`: the evidence of the table's answer `ans` as a tree of splits, and what it excludes. -/
elab "#logic_m177 " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask e `logic_m177
      let (form, r) ← convertAnswer a
      let value ← if a.isValue then do pure ((← NegFind.read? Nat (← mkAppM ``numD #[← mkAppM ``Request.v #[a.request]])).getD 0) else pure 0
      match r with
      | .ok c => logInfo (c.text form value)
      | .error (.why w) => logInfo s!"{form}: not converted: {w.text}"
      | .error (.refused r) => logInfo s!"{form}: converted, but {r.text}"
      | .error .kernel => throwError "#logic_m177: the kernel refuses the explanation"

end Cleap.Bridge.M177Client
