import Finders

/-!
# The replies of step M33 as theorems about the requests, checked by the kernel

Three commands, for the files that `run.sh` writes. They are private to this directory.

* `m33_check SOURCE`: for every request and for each of the two finders alone, a theorem from its evidence. It logs the time in the kernel.
* `m33_one SOURCE KEY WAY MODE`: a request as a definition, and a theorem from one way. MODE is `evidence`: the search runs outside the kernel, in Lean's
  interpreter as in any command that isn't compiled, and the kernel checks what it found; or `replay`: the kernel runs the whole search, as `#logic_neg_show` does; or
  `none`: the request alone. Today's command always replays, also where it finds nothing.
* `m33_command`: whether the way `table` answers as the generated commands do, on every checked-in request.

A theorem says `¬ Yes …` or `Yes …` of the request, and `Yes` is `Derives`, for a value or for some total one. An axiom other than `propext` and `Quot.sound` is an error.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp)
open Cleap.Bridge.M23Round (Src Rule Line Derivation)
open Cleap.Bridge.M33First

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for M33.Way

namespace M33

abbrev Case.Yes (c : Case) : Prop := M33First.Yes (Inp.env c.input) c.body c.ask

/-! ## What the kernel checks -/

theorem byDerivation (c : Case) (D : Derivation) (h : (Against.derivation D).ok (Inp.env c.input) c.body c.ask = true) : ¬ c.Yes := Against.no h
theorem byGuards (c : Case) (n : Nat) (ls : List Int) (h : (Against.cert (.rule (.inl (.freeN n ls)))).ok (Inp.env c.input) c.body c.ask = true) : ¬ c.Yes := Against.no h
theorem byEquation (c : Case) (ls : List Int) (h : (Against.cert (.sum ls)).ok (Inp.env c.input) c.body c.ask = true) : ¬ c.Yes := Against.no h
theorem byPoint (c : Case) (us : List Nat) (h : reaches (Inp.env c.input) c.body us c.ask = true) : c.Yes := reaches_yes h
theorem replayedNo (c : Case) (w : Way) (h : ((w.run c).answer == some false) = true) : ¬ c.Yes :=
  fun hy => nomatch (Reply.says (eq_of_beq h)).mpr hy
/-- Today's command confirms by the kernel also that it has no answer. -/
theorem replayedOpen (c : Case) (w : Way) (h : ((w.run c).answer == none) = true) : (w.run c).answer = none := eq_of_beq h
theorem asCommand (c : Case) (real : Option Bool) (h : ((Way.table.run c).answer == real) = true) : (Way.table.run c).answer = real := eq_of_beq h
theorem replayedYes (c : Case) (w : Way) (h : ((w.run c).answer == some true) = true) : c.Yes := (Reply.says (eq_of_beq h)).mp rfl

/-- The theorem that applies to a reply, with the evidence as its arguments. -/
def byEvidence {c : Case} : c.Answered → Option (Name × Array Expr)
  | .no (.derivation D) _ => some (``byDerivation, #[toExpr D])
  | .no (.cert (.rule (.inl (.freeN n ls)))) _ => some (``byGuards, #[toExpr n, toExpr ls])
  | .no (.cert (.sum ls)) _ => some (``byEquation, #[toExpr ls])
  | .yes us _ => some (``byPoint, #[toExpr us])
  | _ => none

/-- The proof, whose only premise is computed by the kernel, and its type. -/
def proof (c : Expr) (thm : Name) (args : Array Expr) : MetaM (Expr × Expr) := do
  let unfinished := mkAppN (mkConst thm) (#[c] ++ args)
  let .forallE _ ok type _ ← whnfCore (← inferType unfinished) | throwError "no premise"
  return (mkApp unfinished (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

/-- Microseconds in the kernel. -/
def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def noOtherAxiom (key : String) (thm : Name) : MetaM Unit := do
  for ax in ← collectAxioms thm do
    unless [``propext, ``Quot.sound].contains ax do throwError "{key}: {ax}"

/-! ## Requests, with the term that stands for each -/

def Written.expr (w : Written) : Expr := mkAppN (mkConst ``system) #[toExpr w.name, toExpr w.unknowns, toExpr w.guards, toExpr w.value]

unsafe def requestsUnsafe (source : String) : MetaM (Array (Case × Expr)) := do
  if source != "client" then return (← readLines source).map fun w => (w.case, w.expr)
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for name in clientCases.getState (← getEnv) do
    let c ← evalConst Case name
    if seen.contains c.key then continue
    seen := seen.insert c.key
    out := out.push (c, mkConst (name ++ `given))
  return out

@[implemented_by requestsUnsafe] opaque requests (source : String) : MetaM (Array (Case × Expr))

/-! ## The commands -/

def raised (l : Line) : Line := { l with says := (l.says.1, l.says.2 + 1) }

/-- Evidence that must be refused: a last line that says more, no multipliers but zeros, no numbers. -/
def spoiled {c : Case} : c.Answered → Option (Name × Array Expr)
  | .no (.derivation D) _ =>
    if D.lines.isEmpty then none else
    some (``byDerivation, #[toExpr (Derivation.mk (D.lines.dropLast ++ (D.lines.getLast?.map raised).toList) D.last)])
  | .no (.cert (.rule (.inl (.freeN n ls)))) _ => some (``byGuards, #[toExpr n, toExpr (ls.map fun _ => (0 : Int))])
  | .no (.cert (.sum ls)) _ => some (``byEquation, #[toExpr (ls.map fun _ => (0 : Int))])
  | _ => none

def check (source : String) : MetaM Unit := do
  let mut n := 0
  let mut controls : NameSet := {}
  for (c, given) in ← requests source do
    for w in [Way.elim, Way.bound] do
      let r := w.run c
      let some (thm, args) := byEvidence r | continue
      if !controls.contains thm then
        if let some (thm, args) := spoiled r then
          controls := controls.insert thm
          let (value, type) ← proof given thm args
          let refused ← try discard <| add `control type value; pure false catch _ => pure true
          unless refused do throwError "{c.key}: wrong evidence was accepted"
      let (value, type) ← proof given thm args
      let name := Name.mkSimple s!"answer{n}"
      n := n + 1
      let t ← add name type value
      noOtherAxiom c.key name
      IO.println s!"{c.key}\t{w.name}\t{thm.getString!}\t{t}"

def one (source key : String) (w : Way) (mode : String) : MetaM Unit := do
  let some (c, given) := (← requests source).find? (·.1.key == key) | throwError "no such request"
  addDecl (.defnDecl { name := `request, levelParams := [], type := mkConst ``Case, value := given, hints := .abbrev, safety := .safe })
  if mode == "none" then IO.println "none\t0\t0"; return
  let t0 ← IO.monoNanosNow
  let r := w.run c
  let how := match r.answer with
    | some b => some ((if mode == "evidence" then byEvidence r else none).getD (if b then ``replayedYes else ``replayedNo, #[toExpr w]))
    | none => if w == .table then some (``replayedOpen, #[toExpr w]) else none
  let t1 ← if how.isSome then IO.monoNanosNow else IO.monoNanosNow -- the condition forces the reply
  let some (thm, args) := how | do IO.println s!"open\t{(t1 - t0) / 1000}\t0"; return
  let (value, type) ← proof (mkConst `request) thm args
  let t ← add `answer type value
  noOtherAxiom key `answer
  IO.println s!"{thm.getString!}\t{(t1 - t0) / 1000}\t{t}"

/-- **`table` against the generated commands themselves**, on every request of the checked-in files, by the kernel. -/
def command : MetaM Unit := do
  let mut others := #[]
  let cases := clientCases.getState (← getEnv)
  for (name, i) in cases.zipIdx do
    let (value, type) ← proof (mkConst (name ++ `given)) ``asCommand #[mkConst (name ++ `real)]
    try discard <| add (Name.mkSimple s!"same{i}") type value catch _ => others := others.push name
  IO.println s!"{cases.size} requests; `table` answers otherwise than the command on: {others}"
  unless others.isEmpty do throwError "table isn't the command"

elab "m33_command" : command => liftTermElabM command

elab "m33_check " source:str : command => liftTermElabM <| check source.getString

elab "m33_one " source:str key:str way:str mode:str : command => liftTermElabM do
  let some w := Way.ofName way.getString | throwError "no such way"
  one source.getString key.getString w mode.getString

end M33
