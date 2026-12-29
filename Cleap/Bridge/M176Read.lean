import Cleap.Bridge.M176Written
import Cleap.Bridge.M176Compact

/-!
# Cleap.Bridge.M176Read: two terms for evidence (step M176, an experiment)

doc/TASK-LEAN-AFTER-1314.md M176; doc/reports/REPORT-M176.md. The step compared two ways to elaborate a long derivation in less time.

* `written% w`: **the evidence `w`, written as before.** The term is the same as Lean's (the tests compare them), so the theorem is too. Whatever isn't written out, such as a number bound by `let`, a name or a call, goes to Lean's elaborator as a whole, with its messages.
* `sparse% n ⟨[⟨.div 12 (.row 0), ([(0, -1)], 4)⟩, …], .line 9⟩`: **a derivation over `n` unknowns without its zeros.** A row has pairs of a position and a number. The term is the expansion, `M176Compact.derivationOf`, which is proved exact. A position from `n` on or named twice is an error at that pair. Here everything has to be written out.

Both are terms, so any command takes them. Since step M176A `#logic_neg_confirm` reads its evidence as `written%` does (`M176Written`). **No public command uses this module.** Nothing here is trusted: a term that is built wrongly is other evidence, which the kernel checks and the theorem shows.
-/

namespace Cleap.Bridge.M176Read

open Lean Meta Elab Term
open Cleap.Bridge.M23Round
open Cleap.Bridge.M176Written
open Cleap.Bridge.M150Sparse (Terms ThinLine ThinDerivation)
open Cleap.Bridge.M176Compact

/-! ## Evidence as it is written today -/

/-- `written% w`: the evidence `w`, read faster if it is a derivation that is written out. If a number can't be built here, Lean elaborates `w` as a whole too, with its own messages. Experimental (step M176). -/
syntax (name := writtenEvidence) "written% " term:max : term

@[term_elab writtenEvidence]
def elabWritten : TermElab := fun stx _ => do
  let w : Term := ⟨stx[1]⟩
  if let some e ← read? w then return e
  elabTermEnsuringType w (mkConst ``M19Cert.Evidence)

/-! ## A derivation without its zeros -/

/-- A part that has to be written out, or an error there. -/
def need {α : Type} (what : String) (read : Term → Option α) (x : Term) : TermElabM α :=
  match read x with
  | some a => return a
  | none => throwErrorAt x "{what} has to be written out here"

/-- The pairs of a row, and where each is written. -/
def pairs (x : Term) : TermElabM (Terms × Array Term) := do
  let `([$ps,*]) := x | throwErrorAt x "the row has to be written out here, as a list of pairs (position, number)"
  let ts ← ps.getElems.toList.mapM fun (p : Term) => do
    let `(($i, $c)) := p | throwErrorAt p "this has to be a pair (position, number)"
    return (← need "the position" nat? i, ← need "the number" int? c)
  return (ts, ps.getElems)

def thinLine (x : Term) : TermElabM (ThinLine × Array Term) := do
  let `(⟨$how, ($ps, $k)⟩) := x | throwErrorAt x "the line has to be written out here, as ⟨rule, (pairs, constant)⟩"
  let (ts, at_) ← pairs ps
  return (⟨← need "the rule" rule? how, (ts, ← need "the constant" int? k)⟩, at_)

/-- Where a flaw is written: the first pair outside, or the second one at the same position. -/
def placeOf (ts : Terms) : Flaw → Nat
  | .outside i => ts.findIdx (·.1 == i)
  | .twice i => let first := ts.findIdx (·.1 == i); first + 1 + (ts.drop (first + 1)).findIdx (·.1 == i)

def Flaw.text (n : Nat) : Flaw → String
  | .outside i => s!"there is no unknown {i}: the derivation is over {n}, counted from 0"
  | .twice i => s!"unknown {i} already has a number in this row"

/-- `sparse% n D`: a derivation over `n` unknowns, whose rows are lists of pairs (position, number) and have 0 elsewhere. Experimental (step M176). -/
syntax (name := sparseDerivation) "sparse% " num ppSpace term:max : term

@[term_elab sparseDerivation]
def elabSparse : TermElab := fun stx _ => do
  let n := (⟨stx[1]⟩ : NumLit).getNat
  let x : Term := ⟨stx[2]⟩
  let `(⟨[$ls,*], $last⟩) := x | throwErrorAt x "the derivation has to be written out here, as ⟨[lines], end⟩"
  let lines ← ls.getElems.mapM thinLine
  match derivationOf n ⟨lines.toList.map (·.1), ← need "the end" src? last⟩ with
  | .ok D => derivationExpr D
  | .error ⟨i, flaw⟩ =>
    let some (l, at_) := lines[i]? | throwErrorAt x "line {i}: {Flaw.text n flaw}"
    throwErrorAt (at_[placeOf l.says.1 flaw]?.getD x) "line {i}: {Flaw.text n flaw}"

end Cleap.Bridge.M176Read
