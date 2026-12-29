import Cleap.Bridge.M19Cert

/-!
# Cleap.Bridge.M176Written: the evidence of `#logic_neg_confirm`, read from its syntax (steps M176 and M176A)

doc/reports/REPORT-M176.md, REPORT-M176A.md. Lean elaborates a derivation as it does any term: it solves for the type and the instance of each number. A confirmation of 91 days has more than 8,000 of them, and this was most of the time before the check.
Here a derivation that is written out is read from its syntax into a value of `Derivation`, and the term is built from that. **The term is the one that Lean gives** (`Cleap/Tests/M176Tests.lean` compares them), so the theorem is too. Whatever isn't written out, such as a number bound by `let`, a name or a call, goes to Lean's elaborator as a whole, with its messages.

* `elabEvidence`: how `#logic_neg_confirm` elaborates its evidence.
* `elabByLean`: how it did until step M176A, which is still the way for everything that isn't written out.

Nothing here is trusted: a term that is built wrongly is other evidence, which the kernel checks and the theorem shows.
-/

namespace Cleap.Bridge.M176Written

open Lean Meta Elab Term
open Cleap.Bridge.M23Round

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

/-! ## The evidence of a command -/

/-- The term of evidence that is written out. `none`: it isn't, or a number can't be made here. -/
def read? (w : Term) : TermElabM (Option Expr) := do
  let some (kind, D) := evidence? w | return none
  let some e ← observing? (withoutErrToSorry (derivationExpr D)) | return none
  return some (mkApp (mkConst kind.name) e)

/-- By Lean alone. -/
def elabByLean (w : Term) : TermElabM Expr := withoutErrToSorry do
  let e ← elabTermEnsuringType w (mkConst ``M19Cert.Evidence)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- **Read from the syntax if it is a derivation that is written out, or else elaborated by Lean as a whole.** The term is the same. -/
def elabEvidence (w : Term) : TermElabM Expr := do
  if let some e ← read? w then return e
  elabByLean w

end Cleap.Bridge.M176Written
