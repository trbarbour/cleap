import Cleap.Bridge.M19Cert

/-!
# Cleap.Bridge.M176Written: the evidence of `#logic_neg_confirm`, read from its syntax (steps M176 and M176A)

doc/reports/REPORT-M176.md, REPORT-M176A.md. Lean elaborates a derivation as it does any term: it solves for the type and the instance of each number. A confirmation of 91 days has more than 8,000 of them, and this was most of the time before the check.
Here a derivation that is written out is read from its syntax into a value of `Derivation`, and the term is built from that. **The term is the one that Lean gives** (`Cleap/Tests/M176Tests.lean` compares them), so the theorem is too. Whatever isn't written out, such as a number bound by `let`, a name or a call, and evidence in a notation that a client has redefined, goes to Lean's elaborator as a whole, with its messages.

* `elabEvidence`: how `#logic_neg_confirm` elaborates its evidence.
* `elabByLean`: how it did until step M176A, which is still the way for everything that isn't written out.

**An editor shows what it shows for Lean's own reading**: types, descriptions and definitions at each part.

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

/-- The brackets that `bare` takes off, the outermost first. -/
def brackets (x : Term) : Array Term := Id.run do
  let mut x := x
  let mut all := #[]
  for _ in [0:16] do
    let `(($y)) := x | return all
    all := all.push x
    x := y
  return all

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

/-- The numbers of type `Nat` and those of type `Int` so far, and what an editor shall show where. It is a tuple, because a structure over a `HashMap` gets theorems that need the axiom of choice. -/
abbrev Known : Type := Std.HashMap Nat Expr × Std.HashMap Int Expr × Array (Syntax × Expr)

abbrev Build := StateT Known TermElabM

/-! ### What an editor shows

A value can come with the syntax that it was read from, `x?`. Then each part is noted with its term, as Lean's elaborator does it, so an editor shows types and descriptions and finds definitions there. -/

/-- The parts of a list, a pair, a structure in brackets, a rule or a source. -/
def below (x : Term) : Array Term :=
  match bare x with
  | `([$xs,*]) => xs.getElems
  | `(⟨$xs,*⟩) => xs.getElems
  | `(($x, $y)) => #[x, y]
  | `(.div $d $s) => #[d, s]
  | `(.sum $x) | `(.row $x) | `(.line $x) | `(.unknown $x) => #[x]
  | _ => #[]

/-- The entries of a list with their syntax. No entry is left out if the syntax is of something else. -/
def each {α : Type} (x? : Option Term) (as : List α) : List (α × Option Term) :=
  match x? with
  | none => as.map (·, none)
  | some x => let xs := below x; as.mapIdx fun i a => (a, xs[i]?)

/-- Tells the editor. The macro of a bracket is where its definition is found. -/
def tell (notes : Array (Syntax × Expr)) : TermElabM Unit := do
  let env ← getEnv
  for (x, e) in notes do
    addTermInfo' x e (elaborator := ((macroAttribute.getEntries env x.getKind).head?.map (·.declName)).getD .anonymous)

/-- The syntax of the `i`th part. -/
def part (x? : Option Term) (i : Nat) : Option Term := x?.bind fun x => (below x)[i]?

def noteAt (x : Syntax) (e : Expr) : Build Unit := modify fun (nats, ints, notes) => (nats, ints, notes.push (x, e))

/-- Notes the term `e` of `x?`, also at the brackets around it. `head?`: the constructor, which the notation `⟨…⟩` or `.name …` leaves out or shortens. -/
def note (x? : Option Term) (e : Expr) (head? : Option Name := none) : Build Expr := do
  let some x := x? | return e
  let inner := bare x
  for outer in brackets x do noteAt outer e
  match head? with
  | none => noteAt inner e
  | some head =>
    -- `.name …` is an application whose function is written; `⟨…⟩` has only its brackets.
    if inner.raw.isOfKind ``Parser.Term.app then
      noteAt inner e
      noteAt inner.raw[0] (mkConst head)
    else noteAt inner (mkConst head)
  return e

def number (type : Name) (stx : Term) : TermElabM Expr := do
  let e ← elabTermEnsuringType stx (mkConst type)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "`{e}` isn't a number that can be built once"
  return e

def natExpr (n : Nat) (x? : Option Term := none) : Build Expr := do
  if let some e := (← get).1[n]? then return ← note x? e
  let e ← number ``Nat (quote n)
  modify fun (nats, rest) => (nats.insert n e, rest)
  note x? e

def intExpr (i : Int) (x? : Option Term := none) : Build Expr := do
  let e ← match (← get).2.1[i]? with
    | some e => pure e
    | none => do
      let n : Term := quote i.natAbs
      let e ← number ``Int (← if i < 0 then `(-$n) else pure n)
      modify fun (nats, ints, notes) => (nats, ints.insert i e, notes)
      pure e
  -- The number after the sign has a term of its own.
  if let some x := x? then
    if let `(-$n:num) := bare x then
      if let .app _ k := e then noteAt n k
  note x? e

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

def srcExpr (s : Src) (x? : Option Term := none) : Build Expr := do
  let (name, i) := match s with
    | .row i => (``Src.row, i)
    | .line i => (``Src.line, i)
    | .unknown i => (``Src.unknown, i)
  note x? (mkApp (mkConst name) (← natExpr i (part x? 0))) name

def ruleExpr (how : Rule) (x? : Option Term := none) : Build Expr := do
  match how with
  | .sum ps =>
    let src := Lean.mkConst ``Src
    let ps' ← (each (part x? 0) ps).mapM fun ((m, s), y?) => do note y? (pair int src (← intExpr m (part y? 0)) (← srcExpr s (part y? 1)))
    let ps ← note (part x? 0) (← listExpr (mkApp2 (mkConst ``Prod [0, 0]) int src) ps')
    note x? (mkApp (mkConst ``Rule.sum) ps) ``Rule.sum
  | .div d s => note x? (mkApp2 (mkConst ``Rule.div) (← natExpr d (part x? 0)) (← srcExpr s (part x? 1))) ``Rule.div

def lineExpr (l : Line) (x? : Option Term := none) : Build Expr := do
  let how ← ruleExpr l.how (part x? 0)
  let says? := part x? 1
  let cs ← (each (part says? 0) l.says.1).mapM fun (c, y?) => intExpr c y?
  let cs ← note (part says? 0) (← listExpr int cs)
  let says ← note says? (pair ints int cs (← intExpr l.says.2 (part says? 1)))
  note x? (mkApp2 (mkConst ``Line.mk) how says) ``Line.mk

/-- The term. With the syntax `x?` that `D` was read from, also what an editor shows there. -/
def derivationExpr (D : Derivation) (x? : Option Term := none) : TermElabM Expr := do
  let (e, _, _, notes) ← StateT.run (s := ({}, {}, #[])) do
    let ls ← (each (part x? 0) D.lines).mapM fun (l, y?) => lineExpr l y?
    let ls ← note (part x? 0) (← listExpr (mkConst ``Line) ls)
    note x? (mkApp2 (mkConst ``Derivation.mk) ls (← srcExpr D.last (part x? 1))) ``Derivation.mk
  tell notes
  return e

/-! ## The evidence of a command -/

/-- `D` in `.guards D` or `.value D`. -/
def argument (x : Term) : Option Term :=
  match bare x with
  | `(.guards $D) | `(.value $D) => some D
  | _ => none

/-- The notation that the reader takes to mean what it means in Lean: brackets, pairs, lists (long ones in parts), `⟨…⟩`, `.name …`, and a number with its sign. Lean elaborates each number, but in decimal digits, and another meaning may depend on how it is written. -/
def notations : List Name := [``Parser.Term.paren, ``Parser.Term.tuple, ``«term[_]», ``«term%[_|_]», ``Parser.Term.anonymousCtor, ``Parser.Term.app, ``Parser.Term.dotIdent, numLitKind, ``«term-_»]

/-- **Whether that notation has only Lean's own meaning here.** Every macro and elaborator for it has to come from Lean's own modules. A client can add one, by `macro_rules` for example, and Lean's term follows that. -/
def ownNotation (env : Environment) : Bool :=
  let own (decl : Name) : Bool :=
    match env.getModuleIdxFor? decl with
    | some i => (env.header.moduleNames[i.toNat]?.map (·.getRoot)).any (· ∈ [`Init, `Lean])
    -- Declared in this file, or built into Lean and not imported.
    | none => !env.contains decl
  notations.all fun kind => (macroAttribute.getEntries env kind).all (own ·.declName) && (termElabAttribute.getEntries env kind).all (own ·.declName)

/-- The term of evidence that is written out. `none`: it isn't, a client has given its notation another meaning, or a number can't be made here. -/
def read? (w : Term) : TermElabM (Option Expr) := do
  let some (kind, D) := evidence? w | return none
  unless ownNotation (← getEnv) do return none
  -- Where nothing collects what an editor shows, nothing is noted.
  let x? := if (← getInfoState).enabled then some w else none
  let some D ← observing? (withoutErrToSorry (derivationExpr D (x?.bind argument))) | return none
  let (e, _, _, notes) ← StateT.run (s := ({}, {}, #[])) (note x? (mkApp (mkConst kind.name) D) kind.name)
  tell notes
  return some e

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
