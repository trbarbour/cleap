import Cleap.Bridge.REP7Read
import Cleap.Bridge.REP15Name
import Cleap.Bridge.REP30Origin

/-!
# Cleap.Tests.REP30Tools: a producer and an inspector for the five queries of one written pair (step REP30)

doc/TASK-LEAN-AFTER-588.md, REP30; doc/DESIGN.md D24, D29, Q22. **For tests.** No command is added: `produce` and
`inspect` are called by `run_cmd`.

**The producer** takes a name `p` and the text of a closed pair of `Bool`s, as a string, and parses it once. It declares
`p.whole`, `p.first`, `p.second`, `p.seen` and `p.reverse`, all with that one piece of syntax, and then **the record**
`p.text`, which is the string. The string is all that is kept, since the rest can be computed again from it.

**The inspector** is asked whether `p` has the origin `text`, and whether a bundle (step REP26) holds the five programs
of `p`. What it looks at, in this order (`Refusal` has the ways to fail):

| Part | Check | By |
| --- | --- | --- |
| text | it parses, it is in the language of step REP7, and `<\|>` stands at each recorded byte | the reader, a program |
| record | `p.text` is this text | equal strings |
| names | each of the five is declared, in the module of the record | the environment |
| meaning | Lean's elaboration of `p.whole` is the text, node by node | `declaredAs` (step REP7) |
| slots | the bundle has the constant `p.first.L` in the place of the first projection, and so on | the bundle's own definitions unfolded, no program unfolded |
| term | the bundle's index is the term of the text, with the labels | the kernel evaluates `Block.candidate` |
| bodies | each lifted body, with every function of its own, is what the generator writes **now** for this text | written again under another name, and compared as expressions |

The table of places isn't in the list, because it needs no program: `Five.origins` is a proof for the bundle's term, and
`Five.place_written` leads from there to the record.

**What an acceptance means**: these five programs are what the generator writes for this one text, and the bundle is
about them and about the term of this text. It is a check by a program, and no theorem. It doesn't say that `produce` has
made them. `Cleap/Tests/REP30Origin.lean` has the cases.

**`pairOf`** needs no text and no record. It says what the five lifted bodies alone show: that all of them observe one
and the same generated pair, each with a function of its own.
-/

namespace Cleap.Tests.REP30Tools

open Lean Meta Elab Command
open Cleap.Trace

/-! ## Names -/

/-- The five observations of step REP9. -/
inductive Role where
  | whole | first | second | seen | reverse
  deriving DecidableEq, Repr

def Role.all : List Role := [.whole, .first, .second, .seen, .reverse]

/-- Nobody is left out. -/
theorem Role.mem_all : ∀ r : Role, r ∈ Role.all := by intro r; cases r <;> decide

def Role.name : Role → String
  | .whole => "whole"
  | .first => "first"
  | .second => "second"
  | .seen => "seen"
  | .reverse => "reverse"

/-- **Which definition makes which observation.** -/
abbrev Family := Role → Name

/-- The names that the producer gives. -/
def Family.of (root : Name) : Family := fun r => root ++ Name.mkSimple r.name

/-- The name of the record. -/
def recordOf (root : Name) : Name := root ++ `text

/-! ## Refusals -/

inductive Refusal where
  /-- The text isn't that of a closed pair in the language of step REP7. -/
  | notRead (why : String)
  /-- There is no `p.text`, or it isn't a string that is written out. -/
  | noRecord
  /-- The record has another text. -/
  | otherText (found : String)
  /-- The query of this observation isn't declared, or its lift isn't. -/
  | missing (role : Role)
  /-- The lift isn't declared where the record is. -/
  | otherModule (role : Role)
  /-- Lean gave the text another meaning. -/
  | otherMeaning (what : String)
  /-- The generator doesn't write this constant so for the text. -/
  | otherBody (role : Role) (constant : Name)
  /-- The five lifts don't observe one pair. -/
  | otherPair (role : Role)
  /-- The bundle has another program in this place. -/
  | otherProgram (role : Role) (found : Option Name)
  /-- The bundle is about another term. -/
  | otherTerm
  deriving DecidableEq, Repr

/-! ## The text -/

/-- What was read: the syntax for Lean, and the text with its places for us. -/
structure Written where
  stx : Term
  block : Block

/-- Whether `<|>` is written at this byte. -/
def operatorAt (text : String) (byte : Nat) : Bool :=
  (text.toUTF8.extract byte (byte + 3)).data == "<|>".toUTF8.data

/-- **The reader.** Places are counted from the first byte of the string. -/
def read (env : Environment) (text : String) : Except Refusal Written := do
  let stx ← (Parser.runParserCategory env `term text "<pair>").mapError .notRead
  let body ← (Bridge.REP7Read.readBody 0 Bridge.REP7Read.readFuel stx).mapError fun (_, why) => .notRead why
  let block := pairBlock "pair" body
  if let .error why := block.candidate then throw (.notRead (Bridge.REP7Read.showRefusal why))
  if block.origins.isEmpty then throw (.notRead "it makes no choice, so its lift takes no supply")
  unless block.origins.Nodup do throw (.notRead "internal: two choices have one place")
  unless block.origins.all (fun p => operatorAt text p.offset) do
    throw (.notRead "internal: a place without an operator")
  return { stx := ⟨stx⟩, block }

/-! ## The producer -/

/-- **The five definitions**, around one piece of syntax. -/
def definition (e : Term) (name : Name) : Role → CommandElabM (TSyntax `command)
  | .whole => `(@[logic] def $(mkIdent name) : Bool × Bool := $e)
  | .first => `(@[logic] def $(mkIdent name) : Bool := match $e:term with | (a, _) => a)
  | .second => `(@[logic] def $(mkIdent name) : Bool := match $e:term with | (_, b) => b)
  | .seen => `(@[logic] def $(mkIdent name) : Bool := match $e:term with | (_, _) => false)
  | .reverse => `(@[logic] def $(mkIdent name) : Bool × Bool := let p := $e; (p.2, p.1))

/-- Declares the five in the current namespace. -/
def define (e : Term) (root : Name) : CommandElabM Unit := do
  for r in Role.all do elabCommand (← definition e (Family.of root r) r)

/-- Whether Lean's elaboration of the definition `q` is the text. -/
def meaning (env : Environment) (q : Name) (w : Written) : CoreM (Except Refusal Unit) := do
  let some e := (env.find? (Cleap.Meta.skelRoot ++ q)).bind Cleap.Meta.valueOrProof? | return .error (.missing .whole)
  return (Bridge.REP7Read.declaredAs (Cleap.Meta.skelRoot ++ Name.mkSimple ·) [] w.block.query.body
    (← Cleap.Meta.withoutMarks e)).mapError .otherMeaning

/-- **`p.whole` … `p.reverse` from one text, and the record `p.text`.** All or nothing. -/
def produce (root : Name) (text : String) : CommandElabM Unit := Cleap.Meta.Atomic.atomically do
  let w ← match read (← getEnv) text with
    | .ok w => pure w
    | .error why => throwError "{repr why}"
  define w.stx root
  let whole := (← getCurrNamespace) ++ Family.of root .whole
  if let .error why ← liftCoreM (meaning (← getEnv) whole w) then throwError "{repr why}"
  -- Last, so that a record stands only beside five definitions.
  elabCommand (← `(def $(mkIdent (recordOf root)) : String := $(quote text)))

/-! ## The inspector -/

/-- An expression with every `match_n` of Lean's replaced by its body. **The names of these say nothing about the
origin**: Lean keeps one for each form, so `p.second` may well use `p.first.M1.L.match_1`, or one of another module, and
which one depends on what was declared before. The functions `q.M1.L` of the generator aren't shared like that. -/
def withoutMatchers (env : Environment) (e : Expr) : Expr := e.replace fun
  | .const n ls => if isMatcherCore env n then
      (env.find? n).bind fun c => (Cleap.Meta.valueOrProof? c).map (·.instantiateLevelParams c.levelParams ls)
    else none
  | _ => none

/-- The first constant in which the programs `here` and `there` differ, up to these two names: the lifts, and every
constant of their own that they use, with types and bodies. Names of bound variables don't count. -/
def differ (env : Environment) (here there : Name) : Option Name := Id.run do
  let plain := withoutMatchers env
  let rename := fun (e : Expr) => e.replace fun
    | .const n ls => if there.isPrefixOf n then some (.const (n.replacePrefix there here) ls) else none
    | _ => none
  let mut seen : NameSet := {}
  let mut todo := [there ++ `L]
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let m := n.replacePrefix there here
    let some old := env.find? m | return some m
    let some new := env.find? n | return some m
    let some a := Cleap.Meta.valueOrProof? old | return some m
    let some b := Cleap.Meta.valueOrProof? new | return some m
    unless old.levelParams == new.levelParams && old.type == rename new.type && plain a == rename (plain b) do return some m
    todo := todo ++ (new.type.getUsedConstants ++ (plain b).getUsedConstants).toList.filter there.isPrefixOf
  return none

/-- **Whether the five programs are what the generator writes for this text**, whoever has made them. Nothing stays. -/
def written (f : Family) (w : Written) : CommandElabM (Except Refusal Unit) := Cleap.Meta.Atomic.dryRun do
  let scratch := `REP30Again
  define w.stx scratch
  let again := Family.of ((← getCurrNamespace) ++ scratch)
  let env ← getEnv
  for r in Role.all do
    unless env.contains (again r ++ `L) do throwError "internal: the generator wrote nothing for {r.name}"
    if let some c := differ env (f r) (again r) then return .error (.otherBody r c)
  return .ok ()

/-- The program that a bundle has in one place, by name: the bundle's own definitions are unfolded, and a lift `q.L`
never is. -/
def slot (bundle : Expr) (r : Role) : MetaM (Option Name) := do
  let four := mkAppM ``Five.Five.four #[bundle]
  let e ← match r with
    | .whole => mkAppM ``See.Queries.whole #[← four]
    | .first => mkAppM ``See.Queries.first #[← four]
    | .second => mkAppM ``See.Queries.second #[← four]
    | .reverse => mkAppM ``See.Queries.reverse #[← four]
    | .seen => do mkAppM ``Five.Fifth.test #[← mkAppM ``Five.Five.fifth #[bundle]]
  let mut e := e
  for _ in [0:100] do
    e ← whnfCore e
    if let .const n@(.str _ "L") _ := e then return some n
    let some next ← unfoldDefinition? e | return none
    e := next
  return none

/-- **Whether the bundle `b : ∀ n, Five e n` has the programs of `f`, and the term of the text.** -/
def holds (f : Family) (w : Written) (b : Name) : MetaM (Except Refusal Unit) := do
  let .forallE _ nat body _ ← inferType (← mkConstWithFreshMVarLevels b) | throwError "`{b}` isn't a family of bundles"
  withLocalDeclD `n nat fun n => do
    let type := body.instantiate1 n
    unless type.isAppOfArity ``Five.Five 2 do throwError "`{b}` isn't a family of bundles"
    let bundle := mkApp (← mkConstWithFreshMVarLevels b) n
    for r in Role.all do
      let found ← slot bundle r
      unless found == some (f r ++ `L) do return .error (.otherProgram r found)
    -- Data against data: the kernel runs the resolver of step REP7 on the text.
    let term ← mkAppOptM ``Except.ok #[mkConst ``Cleap.Trace.Refusal, none, type.getArg! 0]
    let candidate := mkApp (mkConst ``Block.candidate) (Bridge.REP7Read.quoteBlock w.block)
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) candidate term | return .error .otherTerm
    return .ok ()

/-- **The inspector.** `root` is a full name. -/
def inspect (root : Name) (text : String) (bundle : Option Name := none) :
    CommandElabM (Except Refusal Unit) := ExceptT.run do
  let env ← getEnv
  let f := Family.of root
  let w ← ExceptT.mk (pure (read env text))
  let some (.lit (.strVal found)) := (env.find? (recordOf root)).bind Cleap.Meta.valueOrProof? | throwThe Refusal .noRecord
  unless found == text do throwThe Refusal (.otherText found)
  for r in Role.all do
    unless env.contains (f r ++ `L) do throwThe Refusal (.missing r)
    unless env.getModuleIdxFor? (f r ++ `L) == env.getModuleIdxFor? (recordOf root) do throwThe Refusal (.otherModule r)
  ExceptT.mk (liftCoreM (meaning env (f .whole) w))
  if let some b := bundle then ExceptT.mk (liftTermElabM (holds f w b))
  ExceptT.mk (written f w)

/-! ## Without a text -/

/-- The pair that a lifted body observes, if it is written as the generator writes this observation: the pair is bound
once, and taken apart by the one function of the query's own, or by the two projections. The level and the supply are
the variables 1 and 0 in the answer. -/
def observed (env : Environment) (q : Name) (r : Role) : Option Expr := do
  let .lam _ _ (.lam _ _ body _) _ ← (env.find? (q ++ `L)).bind Cleap.Meta.valueOrProof? | none
  if r == .whole then return body
  let .letE _ _ e rest _ := body | none
  let bit := mkConst ``_root_.Bool.L
  if r == .reverse then
    let project := fun (f : Name) => mkApp4 (mkConst f) bit bit (mkConst ``_root_.Bool.L.instNonDet) (.bvar 0)
    guard (rest == mkApp4 (mkConst ``Prod.L.mk) bit bit (project ``Prod.L.sndO) (project ``Prod.L.fstO))
    return e
  -- Step REP15's list of the query's own `match` functions, with the arguments that are written there.
  let [(_, [level, arm, pair])] := Bridge.REP15Name.uses q rest [] | none
  guard (level == .bvar 2 && pair == .bvar 0)
  let expected : Expr := match r with
    | .seen => .lam `_u (mkConst ``Unit) (mkConst ``_root_.Bool.L.false) .default
    | _ => .lam `_x bit (.bvar 0) .default
  guard (arm == expected)
  return e

/-- **What the five bodies show by themselves**: the one pair that all of them observe, or the first that doesn't. -/
def pairOf (env : Environment) (f : Family) : Except Refusal Expr := do
  let some e := observed env (f .whole) .whole | throw (.missing .whole)
  for r in Role.all do
    unless env.contains (f r ++ `L) do throw (.missing r)
    unless observed env (f r) r == some e do throw (.otherPair r)
  return e

end Cleap.Tests.REP30Tools
