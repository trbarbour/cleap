import Cleap.Bridge.REP6Follows
import Cleap.Bridge.REP7Read
import Cleap.Bridge.REP8Text
library_module bridge

/-!
# Cleap.Bridge.REP8Read: from a written `match` to a proof about the generated query (step REP8)

doc/TASK-LEAN-AFTER-476.md, REP8; doc/DESIGN.md D6, D24, D29, D42, Q16, Q22. Experimental, beside `#logic_written`
(step REP7) and `#logic_follows_match` (step REP6), which stay as they are.

```
#logic_written_match as follows
@[logic] def q : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end
```

declares `q` as it would be without the command, and adds

* `q.written : MBlock`, the text of the block, read from the syntax alone;
* `q.follows.reads`: at every level, the function that the generator wrote for the `match` satisfies the five
  equations of `Reads` for the field that **the text** names;
* `q.follows : ∀ n, Follows (Own.outputs a) (q.L n Supply.root) q.written.source n`.

**What is read** is the table of `Cleap/Bridge/REP7Read.lean`, and in a body also
`match e with | (l, r) => x`, where `l` and `r` are names or `_`, and `x` is one of the names. A block has exactly one
such `match`, in any of its declarations.

**A request fails in one of four ways, with different words.**

| Words | Meaning |
| --- | --- |
| *not read* | the text isn't in the language. Nothing was declared, and Lean hasn't elaborated anything |
| *no correspondence* | Lean's body, Lean's matcher or the generated function isn't what the text says |
| *refuted* | the kernel computes a difference between the generated query and the term of the text |
| *no proof found* | neither a proof nor a difference |

A fifth, *not supported*, is a query that takes no supply, because it makes no choice. Each leaves nothing behind.

**The `match` and its function.** The text gives the occurrence: the declaration `d` and the field. The function that
belongs to it is `d.M1.L`, and `d` must have no `d.M2.L`. The command finds its use in `d.L`, and takes the arm from
there. Which field the text names is what `q.follows.reads` states, so a function that reads the other one has no proof.
-/

namespace Cleap.Bridge.REP8Read

open Lean Meta Elab
open Cleap.Trace
open Cleap.Trace.Demand (Reads)
open Cleap.Bridge.REP7Read (Read readFuel isWritten outside mustBeBlank readName readBinder readTwo readType
  readModifiers quoteTy)
open Cleap.Bridge.GraphGen (refuseG addGenDef addGenThm addGenClaim)
open Cleap.Bridge.REP2Follows (Compared refuteLevel refuteDepth describe)
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def writtenMatchCmd : Name := .mkSimple "#logic_written_match"

/-! ## From syntax to text: a function of the syntax alone -/

/-- One part of the pattern. -/
def readSlot (start : String.Pos.Raw) (stx : Syntax) : Read Slot := do
  let some p := stx.getPos? | .error (stx, "a part of the pattern has no place in the text")
  let at_ := p.byteIdx - start.byteIdx
  match stx with
  | .node _ ``Parser.Term.hole _ => return .wild at_
  | .ident _ _ `true _ | .ident _ _ `false _ =>
    .error (stx, "a value in a pattern: the `match` would have more than one arm. Only names and `_` are read")
  | .ident .. => return .named (← readName stx) at_
  | .node _ ``Parser.Term.tuple _ | .node _ ``Parser.Term.paren _ | .node _ ``Parser.Term.anonymousCtor _ =>
    .error (stx, "a pattern inside a pattern")
  | _ => outside "pattern" stx

/-- The pattern `(l, r)`. -/
def readPattern (start : String.Pos.Raw) (stx : Syntax) : Read (Slot × Slot) := do
  let .node _ ``Parser.Term.tuple #[_, parts, _] := stx
    | .error (stx, "only the pattern `(l, r)` of a pair is read")
  let (l, r) ← readTwo parts
  let l ← readSlot start l
  let r ← readSlot start r
  if let some x := l.name? then if r.name? == some x then .error (stx, s!"the pattern binds `{x}` twice")
  return (l, r)

/-- What the arm returns, by its name. Every other arm is refused in words. -/
def readArm (start : String.Pos.Raw) : Nat → Syntax → Read (String × Nat)
  | 0, stx => .error (stx, "the arm is nested too deeply")
  | n + 1, stx => match stx with
    | .ident _ _ `true _ | .ident _ _ `false _ =>
      .error (stx, "a constant arm: only an arm that returns a name of its pattern is read")
    | .ident .. => do
      let some p := stx.getPos? | .error (stx, "the arm has no place in the text")
      return (← readName stx, p.byteIdx - start.byteIdx)
    | .node _ ``Parser.Term.paren #[_, a, _] => readArm start n a
    | .node _ ``Parser.Term.match _ => .error (stx, "a nested `match`, in the arm of another")
    | _ =>
      if stx.getKind == choiceKind then outside "arm" stx
      else .error (stx, "an arm that computes: only an arm that returns a name of its pattern is read")

/-- The parts of a `match` with one value and one arm: the value, the pattern, the arm. -/
def readMatchParts (stx : Syntax) : Read (Syntax × Syntax × Syntax) := do
  let .node _ ``Parser.Term.match #[_, options, motive, discrs, _, alts] := stx | outside "term" stx
  mustBeBlank options "an option of `match`"
  mustBeBlank motive "a motive of a `match`"
  let #[.node _ ``Parser.Term.matchDiscr #[proof, e]] := discrs.getSepArgs
    | .error (discrs, "a `match` on several values: only one is read")
  mustBeBlank proof "a proof bound by `match`"
  let .node _ ``Parser.Term.matchAlts #[alts] := alts | outside "list of arms" alts
  let #[.node _ ``Parser.Term.matchAlt #[_, patterns, _, arm]] := alts.getArgs
    | .error (alts, s!"a `match` with {alts.getNumArgs} arms: only one arm is read")
  let #[pattern] := patterns.getSepArgs | .error (patterns, "an arm with several patterns: only one is read")
  let #[pattern] := pattern.getSepArgs | .error (pattern, "a pattern for several values: only one is read")
  return (e, pattern, arm)

/-- Whether a `match` is written in a text. -/
def hasMatch (w : MText) : Bool := !(w.occurrences 0).isEmpty

/-- A body, whose first character is at `start`. -/
def readMBody (start : String.Pos.Raw) : Nat → Syntax → Read MText
  | 0, stx => .error (stx, "the body is nested too deeply")
  | n + 1, stx => match stx with
    | .ident _ _ `true _ => .ok (.lit true)
    | .ident _ _ `false _ => .ok (.lit false)
    | .ident .. => .name <$> readName stx
    | .node _ ``«term_<|>_» #[a, op, b] => do
      let some p := op.getPos? | .error (op, "the operator has no place in the text")
      return .choice (p.byteIdx - start.byteIdx) (← readMBody start n a) (← readMBody start n b)
    | .node _ ``Parser.Term.paren #[_, a, _] => readMBody start n a
    | .node _ ``Parser.Term.tuple #[_, parts, _] => do
      let (a, b) ← readTwo parts
      return .pair (← readMBody start n a) (← readMBody start n b)
    | .node _ ``Parser.Term.let #[_, config, .node _ ``Parser.Term.letDecl #[decl], _, b] => do
      mustBeBlank config "an option of `let`"
      let .node _ ``Parser.Term.letIdDecl #[x, binders, type, _, e] := decl | outside "binding" decl
      mustBeBlank binders "a function bound by `let`"
      mustBeBlank type "a type on a `let`"
      let .node _ ``Parser.Term.letId #[x] := x | outside "binder" x
      return .letIn (← readBinder x) (← readMBody start n e) (← readMBody start n b)
    | .node _ ``Parser.Term.match _ => do
      let some p := stx.getPos? | .error (stx, "the `match` has no place in the text")
      let (e, pattern, arm) ← readMatchParts stx
      let w ← readMBody start n e
      if hasMatch w then .error (e, "a nested `match`, in the value that another takes apart")
      let (l, r) ← readPattern start pattern
      let (x, q) ← readArm start readFuel arm
      return .matchPair (p.byteIdx - start.byteIdx) w l r x q
    | _ => outside "term" stx

/-- One declaration: as `REP7Read.readDecl`, with the larger language for its body. -/
def readMDecl (stx : Syntax) : Read MDecl := do
  unless isWritten readFuel stx do .error (stx, "some of this isn't written in the file: a macro made it")
  let .node _ ``Parser.Command.declaration #[mods, defn] := stx | outside "command" stx
  readModifiers mods
  let .node _ ``Parser.Command.definition #[_, id, sig, val, der] := defn | outside "declaration" defn
  let .node _ ``Parser.Command.declId #[x, univs] := id | outside "name" id
  mustBeBlank univs "a universe parameter"
  let .node _ ``Parser.Command.optDeclSig #[args, type] := sig | outside "signature" sig
  mustBeBlank args "an argument of the definition"
  let #[type] := type.getArgs | .error (x, "the definition has no written type")
  let .node _ ``Parser.Term.typeSpec #[_, type] := type | outside "type" type
  let .node _ ``Parser.Command.declValSimple #[_, body, suffix, wheres] := val | outside "definition" val
  mustBeBlank suffix "a termination hint"
  mustBeBlank wheres "a `where`"
  mustBeBlank der "a `deriving`"
  let some start := body.getPos? | .error (body, "the body has no place in the text")
  return { name := ← readBinder x, type := ← readType readFuel type, body := ← readMBody start readFuel body }

/-- **The reader**, for any number of `match`es beside one another. -/
def readMBlock (block : Syntax) (decls : Array Syntax) : Read MBlock := do
  let ds ← decls.toList.mapM readMDecl
  let some query := ds.getLast? | .error (block, "there is no declaration in the block")
  return { defs := ds.dropLast, query }

/-- The one `match` of a block. -/
def theOccurrence (stx : Syntax) (b : MBlock) : Read Occurrence := match b.occurrences with
  | [o] => .ok o
  | [] => .error (stx, "the block has no `match`; `#logic_written` reads it")
  | os => .error (stx, s!"the block has {os.length} `match`es: exactly one is read")

def showMRefusal : MRefusal → String
  | .unbound x => s!"no binder and no earlier declaration of the block has the name `{x}`"
  | .operands p => s!"the operands of the choice at byte {p} of its body have different types"
  | .declared x => s!"the body of `{x}` isn't of the type that is written"
  | .scrutinee p => s!"the `match` at byte {p} of its body doesn't take a pair of two `Bool`s apart"
  | .capture x p => s!"the arm at byte {p} of its body captures `{x}` from outside the `match`: only an arm that \
      returns a name of its pattern is read"

/-! ## Text against what Lean declared -/

/-- **Whether a function takes a pair of `Bool`s apart as the text says**: for variables `x`, `y` and `f`, the kernel
computes `m (fun _ => Bool) (x, y) f` to `f x y`. Lean's own record of matchers isn't asked. -/
def opensPair (m : Expr) : MetaM Bool := do
  let bool := mkConst ``Bool
  let pair := mkApp2 (mkConst ``Prod [0, 0]) bool bool
  let arm ← mkArrow bool (← mkArrow bool bool)
  withLocalDeclD `x bool fun x => withLocalDeclD `y bool fun y => withLocalDeclD `f arm fun f => do
      let p := mkApp4 (mkConst ``Prod.mk [0, 0]) bool bool x y
      let t := mkApp3 m (.lam `_x pair bool .default) p f
      let (env, lctx) := (← getEnv, ← getLCtx)
      -- The kernel's own checks: that the application has a type, and the equation.
      let .ok type := Kernel.check env lctx t | return false
      let .ok true := Kernel.isDefEq env lctx type bool | return false
      let .ok true := Kernel.isDefEq env lctx t (mkApp2 f x y) | return false
      return true

/-- **Whether the skeleton's body `e` is the text `w`, node by node**, as `REP7Read.declaredAs` says it. For a
`match`: a function that `opens` accepts, the value, and an arm that binds two names and returns the one at the
recorded side. The names have to be those of the pattern; Lean makes one up for a wildcard. -/
def declaredAsM (opens : Expr → Bool) (skel : String → Name) :
    List (Option String) → MText → Expr → Except String Unit
  | _, .lit b, e =>
    if e.isConstOf (if b then ``true else ``false) then .ok () else .error s!"the value `{b}`"
  | locals, .name x, e => match locals.findIdx? (· == some x) with
    | some i => if e == .bvar i then .ok () else .error s!"the bound name `{x}`"
    | none => if e.isConstOf (skel x) then .ok () else .error s!"the definition `{x}`"
  | locals, .choice p l r, e => match e with
    | .app (.app (.app (.app (.const ``Logic.choice _) _) _) a) (.lam _ (.const ``Unit _) b _) => do
      declaredAsM opens skel locals l a
      declaredAsM opens skel (none :: locals) r b
    | _ => .error s!"the choice at byte {p}"
  | locals, .pair l r, e => match e with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b => do
      declaredAsM opens skel locals l a
      declaredAsM opens skel locals r b
    | _ => .error "a pair"
  | locals, .letIn x v w, e => match e with
    | .letE y _ a b _ => do
      unless y.eraseMacroScopes == .mkSimple x do .error s!"the binding of `{x}`"
      declaredAsM opens skel locals v a
      declaredAsM opens skel (some x :: locals) w b
    | _ => .error s!"the binding of `{x}`"
  | locals, .matchPair p v l r x _, e => match e with
    | .app (.app (.app m _) a) (.lam y (.const ``Bool _) (.lam z (.const ``Bool _) b _) _) => do
      unless opens m do .error s!"the `match` at byte {p}, and the function there doesn't take a pair apart"
      for (slot, name) in [(l, y), (r, z)] do
        if let some s := slot.name? then
          unless name.eraseMacroScopes == .mkSimple s do .error s!"the binder `{s}` of the pattern at byte {slot.offset}"
      let i := match field? l r x with
        | some .first => 1
        | some .second => 0
        | none => 2
      unless b == .bvar i do .error s!"the name `{x}` in the arm of the `match` at byte {p}"
      declaredAsM opens skel locals v a
    | _ => .error s!"the `match` at byte {p}"

/-- Refuses: what Lean or the generator made isn't what the text says. -/
def noCorrespondence {α : Type} (why : MessageData) : MetaM α := refuseG writtenMatchCmd m!"no correspondence: {why}"

/-- Every constant of `e` that takes a pair apart. -/
def pairOpeners (e : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  (e.foldConsts (init := #[]) fun n ns => ns.push n).filterMapM fun n => do
    -- A matcher has one universe, that of its motive.
    let some info := env.find? n | return none
    let m := mkConst n (info.levelParams.map fun _ => 1)
    return if info.levelParams.length ≤ 1 && (← opensPair m) then some m else none

/-- Compares each declared skeleton with the text. -/
def checkMBodies (ns : Name) (block : MBlock) : MetaM Unit := do
  let env ← getEnv
  let skel := fun (x : String) => Cleap.Meta.skelRoot ++ (ns ++ Name.mkSimple x)
  for c in block.decls do
    let some e := (env.find? (skel c.name)).bind Cleap.Meta.valueOrProof?
      | refuseG writtenMatchCmd m!"internal: `{ns ++ Name.mkSimple c.name}` has no declared body"
    let e ← Cleap.Meta.withoutMarks e
    let openers ← pairOpeners e
    if let .error what := declaredAsM openers.contains skel [] c.body e then
      noCorrespondence m!"Lean gave the text of `{c.name}` another meaning. The text has {what}, and the declared \
        body is{indentExpr e}\nA macro or another declaration of the same name can do that"

/-! ## The text as a term -/

def quoteSlot : Slot → Expr
  | .wild p => mkApp (mkConst ``Slot.wild) (mkNatLit p)
  | .named x p => mkApp2 (mkConst ``Slot.named) (mkStrLit x) (mkNatLit p)

def quoteMText : MText → Expr
  | .lit b => mkApp (mkConst ``MText.lit) (toExpr b)
  | .name x => mkApp (mkConst ``MText.name) (mkStrLit x)
  | .choice p l r => mkApp3 (mkConst ``MText.choice) (mkNatLit p) (quoteMText l) (quoteMText r)
  | .pair l r => mkApp2 (mkConst ``MText.pair) (quoteMText l) (quoteMText r)
  | .letIn x e b => mkApp3 (mkConst ``MText.letIn) (mkStrLit x) (quoteMText e) (quoteMText b)
  | .matchPair p e l r x q => mkAppN (mkConst ``MText.matchPair)
    #[mkNatLit p, quoteMText e, quoteSlot l, quoteSlot r, mkStrLit x, mkNatLit q]

def quoteMDecl (c : MDecl) : Expr :=
  mkApp3 (mkConst ``MDecl.mk) (mkStrLit c.name) (quoteTy c.type) (quoteMText c.body)

def quoteMBlock (b : MBlock) : Expr :=
  let decl := mkConst ``MDecl
  let cons := fun c l => mkApp3 (mkConst ``List.cons [0]) decl (quoteMDecl c) l
  mkApp2 (mkConst ``MBlock.mk) (b.defs.foldr cons (mkApp (mkConst ``List.nil [0]) decl)) (quoteMDecl b.query)

/-! ## The generated function of the `match` -/

def sideText : Side → String
  | .first => "first"
  | .second => "second"

/-- **The function that the generator wrote for the one `match` of the definition `owner`**, as its lift uses it, if it
returns the field `side` of the text. What isn't so is said. The field is read here for the message; it is proved in
`addReads`. -/
def tie (owner : Name) (side : Side) : MetaM REP6Follows.Found := do
  let env ← getEnv
  let fn := owner ++ `M1.L
  unless env.contains fn do noCorrespondence m!"the generator wrote no `{fn}` for the `match` of `{owner}`"
  if env.contains (owner ++ `M2.L) then
    noCorrespondence m!"`{owner}` has one `match` in the text, and the generator wrote more than one function"
  let some (.lam _ (.const ``Nat _) value _) := (env.find? (owner ++ `L)).bind Cleap.Meta.valueOrProof?
    | noCorrespondence m!"`{owner ++ `L}` isn't a function of a level"
  let bit := mkConst ``_root_.Bool.L
  let pair := mkApp2 (mkConst ``Prod.L) bit bit
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    -- Outermost first, so this is the whole application.
    let some use := (value.instantiate1 n).find? fun e => e.isApp && e.getAppFn.isConstOf fn
      | noCorrespondence m!"`{owner ++ `L}` doesn't use `{fn}`"
    let #[level, arm, _] := use.getAppArgs | noCorrespondence m!"`{fn}` doesn't have one arm and one value"
    unless level == n && !arm.hasLooseBVars do
      noCorrespondence m!"`{fn}` is used at another level, or with an arm that isn't closed"
    let head := mkApp2 use.getAppFn n arm
    unless ← isDefEq (← inferType head) (← mkArrow pair bit) do
      noCorrespondence m!"`{fn}` doesn't take a pair of bits to a bit"
    withLocalDeclD `x bit fun x => withLocalDeclD `y bit fun y => do
      let r ← whnf (mkApp (mkApp2 use.getAppFn (mkNatLit 0) arm) (mkApp4 (mkConst ``Prod.L.mk) bit bit x y))
      unless r == side.pick x y do
        noCorrespondence m!"the text names the {sideText side} field, and `{fn}` returns \
          {if r == x then m!"the first" else if r == y then m!"the second" else m!"something else:{indentExpr r}"}"
    return { fn, at_ := ← mkLambdaFVars #[n] head, side := match side with | .first => .first | .second => .second }

/-- The helper: the five equations of `Reads` at every level, for the field of the text. -/
def addReads (f : REP6Follows.Found) (side : Side) (name : Name) : TermElabM Unit := do
  let m ← Term.exprToSyntax f.at_
  let stmt ← match side with
    | .first => `(∀ n, Reads (fun x _ => x) ($m n))
    | .second => `(∀ n, Reads (fun _ y => y) ($m n))
  addGenClaim writtenMatchCmd name stmt (← `(reads_levels
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩))

/-! ## The proof -/

/-- What is proved: that the query `q` follows the term of `block`, whose quotation is the constant `written`, with
the function of `owner` for its one `match`. The command takes the owner from the recorded occurrence. It is an argument,
as the others are, so that a test can exchange one of them. -/
structure Request where
  q : Name
  block : MBlock
  written : Name
  owner : Name
  name : Name

/-- The definitions of the block that make no choice: their lifts take no supply. C6 numbers every call, and the
generator only a call that takes a supply, so the two may number what comes later differently. -/
def withoutSupply (r : Request) : MetaM (List String) :=
  (r.block.defs.map (·.name)).filterM fun x => do
    let .forallE _ _ (.forallE _ (.const ``KicsLean.Supply _) _ _) _ ←
      inferType (← mkConstWithFreshMVarLevels (r.q.getPrefix ++ Name.mkSimple x ++ `L)) | return true
    return false

/-- Neither proof was found. -/
def refuse {α : Type} (r : Request) (c : Compared) : TermElabM α := do
  let n := mkNatLit refuteLevel
  let sides := m!"At level {refuteLevel} the generated program begins with {← describe (← whnf (c.at_ n))}, and the \
    term of the text with {← describe (← whnf (c.translation n))}."
  let numbering := do
    let free ← withoutSupply r
    if free.isEmpty then return m!"" else
      return m!"\nWithout a choice: {", ".intercalate (free.map (s!"`{·}`"))}. A call of such a definition takes a number in C6's language and none in the \
        generated program, so later choices may have other numbers"
  if let some d ← c.differs? then
    refuseG writtenMatchCmd m!"refuted: `{r.q}` doesn't follow the term of `{r.written}`. The kernel computes, at \
      level {refuteLevel}, that after {d} decision(s) the two ask for different things or end with different values \
      (`{``not_follows}`).\n{sides}{← numbering}"
  refuseG writtenMatchCmd m!"no proof found: `{r.q}` and the term of `{r.written}` aren't equal by computation. \
    {sides}\nThis refutes nothing: at level {refuteLevel} no difference was found within {refuteDepth} decisions"

/-- Adds the helper and the theorem, and says which function belongs to the `match`. -/
def prove (r : Request) : TermElabM REP6Follows.Found := do
  let reads := r.name ++ `reads
  for n in [r.name, reads] do
    if (← getEnv).contains n then
      refuseG writtenMatchCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let [o] := r.block.occurrences | refuseG writtenMatchCmd m!"internal: the text doesn't have one `match`"
  let some side := o.side? | refuseG writtenMatchCmd m!"internal: the arm names no field"
  let .forallE _ _ (.forallE _ (.const ``KicsLean.Supply _) _ _) _ ← inferType (← mkConstWithFreshMVarLevels (r.q ++ `L))
    | refuseG writtenMatchCmd m!"not supported: `{r.q}` makes no choice, so its lift takes no supply"
  let c ← REP6Follows.readRequest r.q (← `($(mkCIdent r.written).source))
  let f ← tie r.owner side
  -- A function with the same equations may belong to another `match`: the record says which definition it has to be.
  let expected := match r.block.defs[o.place.decl]? with
    | some c => r.q.getPrefix ++ Name.mkSimple c.name
    | none => r.q
  unless r.owner == expected do
    noCorrespondence m!"the `match` is written in `{expected}`, and `{f.fn}` belongs to `{r.owner}`"
  addReads f side reads
  -- A test hook: a failure between the helper and the theorem.
  Cleap.Meta.Atomic.checkpoint "reads"
  let some pf ← REP6Follows.proveMatch? c f reads | refuse r c
  let stmt ← withLocalDeclD `n (mkConst ``Nat) fun n => mkForallFVars #[n] (c.claim n)
  addGenThm writtenMatchCmd r.name stmt pf
  return f

/-! ## The command -/

/-- A `match`, in words. -/
def showOccurrence (block : MBlock) (o : Occurrence) : String :=
  let owner := ((block.decls)[o.place.decl]?.map (·.name)).getD "?"
  let slot : Slot → String
    | .wild p => s!"`_` at byte {p}"
    | .named x p => s!"`{x}` at byte {p}"
  s!"Its `match`: in `{owner}` at byte {o.place.offset}, with the binders {slot o.left} and {slot o.right}, returns \
    the {(o.side?.map sideText).getD "?"} field, by `{o.arm}` at byte {o.armAt}"

/-- The places of the choices, in words. -/
def showMOrigins (block : MBlock) : String :=
  let one := fun (p : Pos) (i : Nat) =>
    s!"{i + 1} in `{((block.decls)[p.decl]?.map (·.name)).getD "?"}` at byte {p.offset}"
  if block.origins.isEmpty then "It has no choice" else
    "Its choices: " ++ ", ".intercalate (block.origins.zipIdx.map fun (p, i) => one p i)

/-- **`#logic_written_match as name … #logic_written_match_end`**: declares the logic definitions of the block, adds
the text of the last one with those before it as `q.written`, and proves as `q.name` that the lift of `q` follows the
term of that text, at every level. All or nothing. Experimental (step REP8). -/
syntax (name := logicWrittenMatch) "#logic_written_match" " as " ident (ppLine command)* ppLine
  "#logic_written_match_end" : command

@[command_elab logicWrittenMatch]
def elabLogicWrittenMatch : Command.CommandElab := fun stx => Cleap.Meta.Atomic.atomically do
  let decls := stx[3].getArgs
  -- 1. The text, from the syntax alone, whether it has a candidate, and its one `match`.
  let (block, o) ← match (do let b ← readMBlock stx[0] decls; return (b, ← theOccurrence stx[0] b)) with
    | .ok r => pure r
    | .error (at_, why) => throwErrorAt at_ m!"{writtenMatchCmd}: not read: {why}"
  if let .error why := block.candidate then throwError m!"{writtenMatchCmd}: not read: {showMRefusal why}"
  unless block.origins.Nodup do throwError m!"{writtenMatchCmd}: internal: two choices have one place"
  let some owner := (block.decls)[o.place.decl]? | throwError m!"{writtenMatchCmd}: internal: no such declaration"
  let ns ← getCurrNamespace
  let q := ns ++ Name.mkSimple block.query.name
  let written := q ++ `written
  let name := q ++ stx[2].getId
  for n in [written, name, name ++ `reads] do
    if (← getEnv).contains n then
      throwError m!"{writtenMatchCmd}: `{n}` already exists; the generator does not overwrite or reuse it"
  -- 2. The same syntax, to the elaborator that it would go to without this command.
  let errors := Cleap.Meta.Atomic.errorCount (← get).messages
  for d in decls do
    Command.elabCommand d
    if Cleap.Meta.Atomic.errorCount (← get).messages > errors then return
  -- 3. What Lean declared, against the text. 4. What the generator made, against the text.
  let f ← Command.liftTermElabM do
    checkMBodies ns block
    addGenDef writtenMatchCmd written (mkConst ``MBlock) (quoteMBlock block)
    compileDecls #[written]
    prove { q, block, written, owner := ns ++ Name.mkSimple owner.name, name }
  logInfo m!"{writtenMatchCmd}: `{name}`: at every level, `{q}` follows the term of its text, `{written}`. \
    {showMOrigins block}. {showOccurrence block o}, and `{f.fn}` does so at every level: `{name ++ `reads}`"

end Cleap.Bridge.REP8Read
