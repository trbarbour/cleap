import Cleap.Bridge.M19Cert
import Cleap.Bridge.M176Compact

/-!
# Cleap.Bridge.M176Read: evidence read without solving for the type of each number (step M176, an experiment)

doc/TASK-LEAN-AFTER-1314.md M176; doc/reports/REPORT-M176.md. Lean elaborates a derivation as it does any term: it solves for the type and the instance of each number. A confirmation of 91 days has more than 8,000 of them, nearly all 0, and this is most of the time before the check.
Here a derivation that is written out is read from its syntax into a value of `Derivation`, and the term is built from that.

* `written% w`: **the evidence `w`, written as before.** The term is the same as Lean's (the tests compare them), so the theorem is too. Whatever isn't written out, such as a number bound by `let`, a name or a call, goes to Lean's elaborator as a whole, with its messages.
* `sparse% n ⟨[⟨.div 12 (.row 0), ([(0, -1)], 4)⟩, …], .line 9⟩`: **a derivation over `n` unknowns without its zeros.** A row has pairs of a position and a number. The term is the expansion, `M176Compact.derivationOf`, which is proved exact. A position from `n` on or named twice is an error at that pair. Here everything has to be written out.

Both are terms, so any command takes them. **No public command uses this module, and none is changed.** Nothing here is trusted: a term that is built wrongly is other evidence, which the kernel checks and the theorem shows.
-/

namespace Cleap.Bridge.M176Read

open Lean Meta Elab Term
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse (Terms ThinLine ThinDerivation)
open Cleap.Bridge.M176Compact

/-! ## From syntax to a value

Lean's own quotations decide what the syntax is. `none`: not written out. -/

/-- Without the brackets around it, up to 16 pairs. With more it doesn't count as written out. -/
def bare (x : Term) : Term := Id.run do
  let mut x := x
  for _ in [0:16] do
    let `(($y)) := x | return x
    x := y
  return x

/-- A number that is written with digits. -/
def nat? (x : Term) : Option Nat :=
  match bare x with
  | `($n:num) => some n.getNat
  | _ => none

/-- With a sign, if it has one. `-0` isn't read, since it is another term than `0`. -/
def int? (x : Term) : Option Int :=
  match bare x with
  | `(-$n:num) => if n.getNat = 0 then none else some (-(n.getNat : Int))
  | `($n:num) => some n.getNat
  | _ => none

def src? (x : Term) : Option Src :=
  match bare x with
  | `(.row $i) => .row <$> nat? i
  | `(.line $i) => .line <$> nat? i
  | `(.unknown $i) => .unknown <$> nat? i
  | _ => none

def rule? (x : Term) : Option Rule :=
  match bare x with
  | `(.sum [$ps,*]) => .sum <$> ps.getElems.toList.mapM fun (p : Term) => match p with
    | `(($m, $s)) => return (← int? m, ← src? s)
    | _ => none
  | `(.div $d $s) => return .div (← nat? d) (← src? s)
  | _ => none

/-- The numbers of a row, with all zeros. -/
def ints? : Term → Option (List Int)
  | `([$cs,*]) => cs.getElems.toList.mapM int?
  | _ => none

def line? : Term → Option Line
  | `(⟨$how, ($cs, $k)⟩) => return ⟨← rule? how, (← ints? cs, ← int? k)⟩
  | _ => none

def derivation? : Term → Option Derivation
  | `(⟨[$ls,*], $last⟩) => return ⟨← ls.getElems.toList.mapM line?, ← src? last⟩
  | _ => none

/-- The two kinds of evidence that are derivations. -/
inductive Kind where | guards | value

def Kind.name : Kind → Name | .guards => ``M19Cert.Evidence.guards | .value => ``M19Cert.Evidence.value

def evidence? (x : Term) : Option (Kind × Derivation) :=
  match bare x with
  | `(.guards $D) => return (.guards, ← derivation? D)
  | `(.value $D) => return (.value, ← derivation? D)
  | _ => none

/-! ## From a value to the term

The numbers are elaborated by Lean, each value once, so they are what Lean makes of them here. Lists are built as Lean's notation does it: over 32 entries in parts that are bound by `let`. -/

/-- The numbers of type `Nat` and those of type `Int` so far. It is a pair, because a structure over a `HashMap` gets theorems that need the axiom of choice. -/
abbrev Known : Type := Std.HashMap Nat Expr × Std.HashMap Int Expr

abbrev Build := StateT Known TermElabM

def number (type : Name) (stx : Term) : TermElabM Expr := do
  let e ← elabTermEnsuringType stx (mkConst type)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "`{e}` isn't a number that can be built once"
  return e

def natExpr (n : Nat) : Build Expr := do
  if let some e := (← get).1[n]? then return e
  let e ← number ``Nat (quote n)
  modify fun (nats, ints) => (nats.insert n e, ints)
  return e

def intExpr (i : Int) : Build Expr := do
  if let some e := (← get).2[i]? then return e
  let n : Term := quote i.natAbs
  let e ← number ``Int (← if i < 0 then `(-$n) else pure n)
  modify fun (nats, ints) => (nats, ints.insert i e)
  return e

/-- `%[xs | k]`, as Lean's macro expands it. The entries may name local variables, such as an instance, but nothing that these parts bind. `y` is the name of the bound parts. The first number is how often a part may be halved: the length is always enough. -/
def chunks (y : Name) (type : Expr) (halvings : Nat) (xs : Array Expr) (k : Expr) : Expr :=
  let entries := fun _ : Unit => xs.foldr (fun x k => mkApp3 (mkConst ``List.cons [0]) type x k) k
  match halvings with
  | 0 => entries ()
  | halvings + 1 =>
    if xs.size < 8 then entries ()
    else
      let m := xs.size / 2
      .letE y (mkApp (mkConst ``List [0]) type) (chunks y type halvings (xs.extract m xs.size) k) (chunks y type halvings (xs.extract 0 m) (.bvar 0)) false

/-- `[xs]`, as Lean's macro expands it. -/
def listExpr (type : Expr) (xs : List Expr) : Build Expr := do
  let nil := mkApp (mkConst ``List.nil [0]) type
  if xs.length ≤ 32 then return xs.foldr (fun x k => mkApp3 (mkConst ``List.cons [0]) type x k) nil
  return chunks (← withFreshMacroScope (MonadQuotation.addMacroScope `y)) type xs.length xs.toArray nil

def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def int : Expr := mkConst ``Int
def ints : Expr := mkApp (mkConst ``List [0]) int

def srcExpr : Src → Build Expr
  | .row i => return mkApp (mkConst ``Src.row) (← natExpr i)
  | .line i => return mkApp (mkConst ``Src.line) (← natExpr i)
  | .unknown i => return mkApp (mkConst ``Src.unknown) (← natExpr i)

def ruleExpr : Rule → Build Expr
  | .sum ps => do
    let src := Lean.mkConst ``Src
    let ps ← ps.mapM fun (m, s) => return pair int src (← intExpr m) (← srcExpr s)
    return mkApp (mkConst ``Rule.sum) (← listExpr (mkApp2 (mkConst ``Prod [0, 0]) int src) ps)
  | .div d s => return mkApp2 (mkConst ``Rule.div) (← natExpr d) (← srcExpr s)

def lineExpr (l : Line) : Build Expr := do
  let how ← ruleExpr l.how
  let cs ← l.says.1.mapM intExpr
  return mkApp2 (mkConst ``Line.mk) how (pair ints int (← listExpr int cs) (← intExpr l.says.2))

def derivationExpr (D : Derivation) : TermElabM Expr := StateT.run' (s := ({}, {})) do
  let ls ← D.lines.mapM lineExpr
  return mkApp2 (mkConst ``Derivation.mk) (← listExpr (mkConst ``Line) ls) (← srcExpr D.last)

/-! ## Evidence as it is written today -/

/-- `written% w`: the evidence `w`, read faster if it is a derivation that is written out. If a number can't be built here, Lean elaborates `w` as a whole too, with its own messages. Experimental (step M176). -/
syntax (name := writtenEvidence) "written% " term:max : term

@[term_elab writtenEvidence]
def elabWritten : TermElab := fun stx _ => do
  let w : Term := ⟨stx[1]⟩
  if let some (kind, D) := evidence? w then
    if let some e ← observing? (withoutErrToSorry (derivationExpr D)) then return mkApp (mkConst kind.name) e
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
