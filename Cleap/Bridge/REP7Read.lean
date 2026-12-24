import Cleap.Bridge.REP7Text
import Cleap.Bridge.GraphGen
library_module bridge

/-!
# Cleap.Bridge.REP7Read: a reader of written logic definitions, for tests (step REP7)

doc/TASK-LEAN-AFTER-451.md, REP7; doc/DESIGN.md D6, D24, D29, Q16, Q22.

```
#logic_written
@[logic] def pick : Bool := false <|> true
@[logic] def q : Bool × Bool := (pick, pick)
#logic_written_end
```

declares `pick` and `q` as they would be without the command, and adds `q.written : Block`, which is the text of the
two. `q.written.source` is then a term for `#logic_follows q against …`, and `q.written.origins` says where its
choices stand (`Cleap/Bridge/REP7Text.lean`).

**The order of work keeps the reader independent.** `readBlock` is a function of the syntax alone: it has no
environment, so it can't look at a skeleton, a normal form or a lift. It runs before Lean elaborates anything. The
same syntax object then goes to the elaborator that every logic definition goes to, unchanged.

**What is read** (everything else is refused, with its place, and nothing is guessed):

| Part | Accepted |
| --- | --- |
| declaration | `@[logic] def name : type := body`, with a doc comment or without; no arguments |
| type | `Bool`, `t × t`, parentheses |
| body | `true`, `false`, `a <\|> b`, `(a, b)`, `let x := a; b`, a name, parentheses |

A name is one part (no dots), and isn't `true` or `false` when it binds. It means its innermost `let`, or else an
earlier declaration **of the same block**. So a definition from elsewhere is refused, since its text isn't there. Also
refused: syntax that Lean parsed in several ways, and syntax that a macro wrote.

**The declared body is compared as well** (`declaredAs`). Lean's elaborator decides what a notation means, and a macro
of the client's may change it. After the elaboration the command compares each skeleton with the text, node by node.
This is a check by a program, and no theorem. It never changes what was read: it accepts or refuses.
-/

namespace Cleap.Bridge.REP7Read

open Lean Meta Elab
open Cleap.Trace (Ty Text Decl Block Refusal Pos)

/-- The command's name in messages. -/
def writtenCmd : Name := .mkSimple "#logic_written"

/-! ## From syntax to text: a function of the syntax alone -/

/-- What was read, or the piece of syntax that is refused, and why. -/
abbrev Read (α : Type) : Type := Except (Syntax × String) α

/-- How deep a body may be nested. A deeper one is refused. -/
def readFuel : Nat := 1000

/-- Whether nothing is written in `stx`: a node whose parts are all like that. -/
def isBlank : Nat → Syntax → Bool
  | n + 1, .node _ _ args => args.all (isBlank n)
  | _, _ => false

/-- Whether every token of `stx` was written in the file. A macro's tokens weren't. -/
def isWritten : Nat → Syntax → Bool
  | n + 1, .node _ _ args => args.all (isWritten n)
  | _, .atom (.original ..) _ => true
  | _, .ident (.original ..) _ _ _ => true
  | _, _ => false

/-- The refusal of a piece of syntax that isn't in the language. -/
def outside {α : Type} (what : String) (stx : Syntax) : Read α :=
  if stx.getKind == choiceKind then .error (stx, s!"Lean reads this {what} in several ways")
  else .error (stx, s!"a {what} of the kind `{stx.getKind}` isn't in the written language")

/-- The part must be blank. -/
def mustBeBlank (stx : Syntax) (what : String) : Read Unit :=
  if isBlank readFuel stx then .ok () else .error (stx, s!"{what} isn't in the written language")

/-- A name of one part. -/
def readName (stx : Syntax) : Read String := match stx with
  | .ident _ _ (.str .anonymous x) _ => .ok x
  | _ => .error (stx, "only a name of one part is read")

/-- A name that is being bound. -/
def readBinder (stx : Syntax) : Read String := do
  let x ← readName stx
  if x == "true" || x == "false" then .error (stx, s!"`{x}` can't be bound: it is read as a value") else return x

/-- Exactly two parts of a tuple. -/
def readTwo (stx : Syntax) : Read (Syntax × Syntax) := match stx.getArgs with
  | #[a, _, rest] => match rest.getArgs with
    | #[b] => .ok (a, b)
    | _ => .error (stx, "only pairs are read; write a longer tuple as nested pairs")
  | _ => .error (stx, "only pairs are read")

def readType : Nat → Syntax → Read Ty
  | 0, stx => .error (stx, "the type is nested too deeply")
  | n + 1, stx => match stx with
    | .ident _ _ `Bool _ => .ok .bit
    | .node _ ``«term_×_» #[a, _, b] => return .pair (← readType n a) (← readType n b)
    | .node _ ``Parser.Term.paren #[_, a, _] => readType n a
    | _ => outside "type" stx

/-- A body, whose first character is at `start`. -/
def readBody (start : String.Pos.Raw) : Nat → Syntax → Read Text
  | 0, stx => .error (stx, "the body is nested too deeply")
  | n + 1, stx => match stx with
    | .ident _ _ `true _ => .ok (.lit true)
    | .ident _ _ `false _ => .ok (.lit false)
    | .ident .. => .name <$> readName stx
    | .node _ ``«term_<|>_» #[a, op, b] => do
      let some p := op.getPos? | .error (op, "the operator has no place in the text")
      return .choice (p.byteIdx - start.byteIdx) (← readBody start n a) (← readBody start n b)
    | .node _ ``Parser.Term.paren #[_, a, _] => readBody start n a
    | .node _ ``Parser.Term.tuple #[_, parts, _] => do
      let (a, b) ← readTwo parts
      return .pair (← readBody start n a) (← readBody start n b)
    | .node _ ``Parser.Term.let #[_, config, .node _ ``Parser.Term.letDecl #[decl], _, b] => do
      mustBeBlank config "an option of `let`"
      let .node _ ``Parser.Term.letIdDecl #[x, binders, type, _, e] := decl | outside "binding" decl
      mustBeBlank binders "a function bound by `let`"
      mustBeBlank type "a type on a `let`"
      let .node _ ``Parser.Term.letId #[x] := x | outside "binder" x
      return .letIn (← readBinder x) (← readBody start n e) (← readBody start n b)
    | _ => outside "term" stx

/-- The modifiers: `@[logic]` alone, and possibly a doc comment. -/
def readModifiers (stx : Syntax) : Read Unit := do
  let .node _ ``Parser.Command.declModifiers parts := stx | outside "modifier" stx
  let some attrs := parts[1]? | outside "modifier" stx
  for part in parts.extract 2 parts.size do mustBeBlank part "a modifier other than `@[logic]`"
  let #[attrs] := attrs.getArgs | .error (stx, "only definitions marked `@[logic]` are read")
  match (attrs.getArg 1).getSepArgs with
  | #[a] => unless Cleap.Meta.isLogicAttr a && isBlank readFuel a[0] do .error (a, "only `@[logic]` is read")
  | _ => .error (attrs, "only `@[logic]` alone is read")

/-- One declaration. -/
def readDecl (stx : Syntax) : Read Decl := do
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
  return { name := ← readBinder x, type := ← readType readFuel type, body := ← readBody start readFuel body }

/-- **The reader**: the declarations of a block, the last of which is the query. -/
def readBlock (block : Syntax) (decls : Array Syntax) : Read Block := do
  let ds ← decls.toList.mapM readDecl
  let some query := ds.getLast? | .error (block, "there is no declaration in the block")
  return { defs := ds.dropLast, query }

/-- A refusal of the resolver, in words. -/
def showRefusal : Refusal → String
  | .unbound x => s!"no `let` and no earlier declaration of the block has the name `{x}`"
  | .operands p => s!"the operands of the choice at byte {p} of its body have different types"
  | .declared x => s!"the body of `{x}` isn't of the type that is written"

/-! ## Text against what Lean declared -/

/-- **Whether the skeleton's body `e` is the text `w`, node by node.** `skel` gives the skeleton of a declaration
of the block. `locals` has the binders in scope, innermost first; the one that a suspended alternative adds has no
name. The site number that the notation gives to a choice isn't looked at, since the lift doesn't depend on it. `e` has
no metadata (`Cleap.Meta.withoutMarks`). -/
def declaredAs (skel : String → Name) : List (Option String) → Text → Expr → Except String Unit
  | _, .lit b, e =>
    if e.isConstOf (if b then ``true else ``false) then .ok () else .error s!"the value `{b}`"
  | locals, .name x, e => match locals.findIdx? (· == some x) with
    | some i => if e == .bvar i then .ok () else .error s!"the bound name `{x}`"
    | none => if e.isConstOf (skel x) then .ok () else .error s!"the definition `{x}`"
  | locals, .choice p l r, e => match e with
    | .app (.app (.app (.app (.const ``Logic.choice _) _) _) a) (.lam _ (.const ``Unit _) b _) => do
      declaredAs skel locals l a
      declaredAs skel (none :: locals) r b
    | _ => .error s!"the choice at byte {p}"
  | locals, .pair l r, e => match e with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b => do
      declaredAs skel locals l a
      declaredAs skel locals r b
    | _ => .error "a pair"
  | locals, .letIn x v w, e => match e with
    | .letE y _ a b _ => do
      unless y.eraseMacroScopes == .mkSimple x do .error s!"the binding of `{x}`"
      declaredAs skel locals v a
      declaredAs skel (some x :: locals) w b
    | _ => .error s!"the binding of `{x}`"

/-! ## The text as a term -/

def quoteTy : Ty → Expr
  | .bit => mkConst ``Ty.bit
  | .pair a b => mkApp2 (mkConst ``Ty.pair) (quoteTy a) (quoteTy b)

def quoteText : Text → Expr
  | .lit b => mkApp (mkConst ``Text.lit) (toExpr b)
  | .name x => mkApp (mkConst ``Text.name) (mkStrLit x)
  | .choice p l r => mkApp3 (mkConst ``Text.choice) (mkNatLit p) (quoteText l) (quoteText r)
  | .pair l r => mkApp2 (mkConst ``Text.pair) (quoteText l) (quoteText r)
  | .letIn x e b => mkApp3 (mkConst ``Text.letIn) (mkStrLit x) (quoteText e) (quoteText b)

def quoteDecl (c : Decl) : Expr :=
  mkApp3 (mkConst ``Decl.mk) (mkStrLit c.name) (quoteTy c.type) (quoteText c.body)

def quoteBlock (b : Block) : Expr :=
  let decl := mkConst ``Decl
  let cons := fun c l => mkApp3 (mkConst ``List.cons [0]) decl (quoteDecl c) l
  mkApp2 (mkConst ``Block.mk) (b.defs.foldr cons (mkApp (mkConst ``List.nil [0]) decl)) (quoteDecl b.query)

/-! ## The command -/

/-- Compares each declared skeleton with the text. -/
def checkBodies (ns : Name) (block : Block) : CoreM Unit := do
  let env ← getEnv
  let skel := fun (x : String) => Cleap.Meta.skelRoot ++ (ns ++ Name.mkSimple x)
  for c in block.defs ++ [block.query] do
    let some e := (env.find? (skel c.name)).bind Cleap.Meta.valueOrProof?
      | throwError m!"{writtenCmd}: internal: `{ns ++ Name.mkSimple c.name}` has no declared body"
    if let .error what := declaredAs skel [] c.body (← Cleap.Meta.withoutMarks e) then
      throwError m!"{writtenCmd}: refused: Lean gave the text of `{c.name}` another meaning. The text has {what}, and \
        the declared body is{indentExpr e}\nA macro or another declaration of the same name can do that"

/-- The places of the choices, in words. -/
def showOrigins (block : Block) : String :=
  let names := (block.defs ++ [block.query]).map (·.name)
  let one := fun (p : Pos) (i : Nat) =>
    s!"{i + 1} in `{(names[p.decl]?).getD "?"}` at byte {p.offset}"
  if block.origins.isEmpty then "It has no choice" else
    "Its choices: " ++ ", ".intercalate (block.origins.zipIdx.map fun (p, i) => one p i)

/-- **`#logic_written … #logic_written_end`**: declares the logic definitions of the block, and adds the text of the
last one, with those before it, as `q.written`. All or nothing. -/
syntax (name := logicWritten) "#logic_written" (ppLine command)* ppLine "#logic_written_end" : command

@[command_elab logicWritten]
def elabLogicWritten : Command.CommandElab := fun stx => Cleap.Meta.Atomic.atomically do
  let decls := stx[1].getArgs
  -- 1. The text, from the syntax alone, and whether it has a candidate.
  let block ← match readBlock stx decls with
    | .ok b => pure b
    | .error (at_, why) => throwErrorAt at_ m!"{writtenCmd}: not read: {why}"
  if let .error why := block.candidate then throwError m!"{writtenCmd}: not read: {showRefusal why}"
  unless block.origins.Nodup do throwError m!"{writtenCmd}: internal: two choices have one place"
  let ns ← getCurrNamespace
  let name := ns ++ Name.mkSimple block.query.name ++ `written
  if (← getEnv).contains name then
    throwError m!"{writtenCmd}: `{name}` already exists; the generator does not overwrite or reuse it"
  -- 2. The same syntax, to the elaborator that it would go to without this command.
  let errors := Cleap.Meta.Atomic.errorCount (← get).messages
  for d in decls do
    Command.elabCommand d
    if Cleap.Meta.Atomic.errorCount (← get).messages > errors then return
  -- 3. What Lean declared, against the text.
  Command.liftTermElabM do
    checkBodies ns block
    Cleap.Bridge.GraphGen.addGenDef writtenCmd name (mkConst ``Block) (quoteBlock block)
    -- So that `#eval` and `#guard` can run it.
    compileDecls #[name]
  logInfo m!"{writtenCmd}: `{name}` is the text of `{ns ++ Name.mkSimple block.query.name}`. {showOrigins block}"

end Cleap.Bridge.REP7Read
