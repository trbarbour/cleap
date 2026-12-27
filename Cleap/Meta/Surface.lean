import Cleap.Meta.Body
import Cleap.Meta.ChoiceScope
import Cleap.Meta.Names
library_module generator

/-!
# Cleap.Meta.Surface: `@[logic] def`, the tier attributes and `#logic_tier` (D6, D7, D20)

Metaprogram module (exempt from the text check by name).

## `@[logic] def` (TASK-3y Y2)

An elaborator registered for Lean's own `declaration` syntax, and one for `mutual`, take
declarations marked `@[logic]` before the stock elaborators; every other declaration falls
through unchanged (`throwUnsupportedSyntax`). `logic` is never a reserved word (REPORT-3x
finding 1). A logic definition `P` goes through three steps:

1. **Elaborate at the public name, with stubs** (`Names`). The `def` is elaborated as written,
   at `P`, `noncomputable`, with `<|>`, `failed`, `free`, `=:=` and `&>` meaning the
   placeholders, and with a
   temporary stub at the public name of every other visible logic definition. Recursion and
   mutual recursion resolve as in any Lean definition, and every message, including a
   termination error, names `P` (REPORT-3x finding 4).
2. **Restore and rename.** The pre-definition (`Structural.eqnInfoExt`) or value of each
   member, and the auxiliary declarations it uses (its matchers), are read; the environment is
   restored, so no plain-typed `P` and no stub remains; references are renamed: `P ↦
   LogicSkel.P`, every stub to its skeleton, `P.match_1 ↦ LogicSkel.P.match_1`. The matchers
   are re-added under their new names, and the skeletons are declared from the renamed
   pre-definitions by Lean's own `addPreDefinitions`, so they are compiled by structural
   recursion again. Lean must not change a body on the way: see "Redexes over a recursive call".
3. **Lift.** The skeletons are recorded (D6) and declared tier 1 (D20), and lifted (`Lift`).
   Attributes other than `logic` are applied to the public lifted declaration `P.L`
   (`@[logic, simp]` keeps `simp`), and a doc comment goes to `P.L` too.

`@[logic]` on anything other than `def` is rejected with a message, as is a `mutual` block
with only some members marked.

## Tiers (D20)

* `attribute [logic_narrowing] f` derives the tier 1 lift of an existing definition and its
  group, and records tier 1. A failed derivation records nothing and leaves no declaration.
* `attribute [logic_rigid] f` records tier 2. It generates nothing: TASK-T2 provides the
  combinator, and step 3i wires it in.
* `#logic_tier f` prints the tier.
* A logic definition is tier 1. An existing definition with no declaration is tier 2; a call
  of one from a logic body is an error naming it (`Lift.noLiftError`).
* A recorded tier is never changed.
-/

open Lean Elab Command Meta

namespace Logic.Surface

/-- `a =:= b`: an equational constraint (D10; TASK-3i I2), at the precedence of `=`, so
`x + y =:= z` reads `(x + y) =:= z`.

The syntax is **scoped**: the token exists only where `Logic.Surface` is open, and Cleap opens
it only while it parses a declaration marked `@[logic]` (`logicDecl` below). Elsewhere, in
files that import Cleap too, `=:=` is not a token, so existing code that writes `=` then `:=`
adjacently, or that defines its own `=:=`, is unaffected (Tim's decision, 2026-12-15).
`priority := high` makes this syntax win over another library's global `=:=` inside a logic
definition, instead of an ambiguous parse. -/
scoped syntax:50 (name := unifyStx) (priority := high) term:51 " =:= " term:51 : term

/-- `b &> x`: `x` under the constraint `b` (TASK-3i I2). Binds looser than `=:=` and `∧`, and
associates to the right, so `c₁ &> c₂ &> x` reads `c₁ &> (c₂ &> x)`. Scoped, as `=:=`. -/
scoped syntax:25 (name := ensureStx) (priority := high) term:26 " &> " term:25 : term

/-! ### `atom!` (step C3d)

`atom!(lhs rel rhs)`: a linear integer atom over Peano operands (D37). `rel` is one of `≤`, `<`,
`≥`, `>`, `=`; each side is a sum `t₁ + … + tₙ` of numerals, operands, and `num * operand`.
Numerals, `+`, `*` and the relation are tokens of this grammar, read by the macro and never
elaborated, so no `LE`, `HAdd` or `OfNat` instance of the operands' type is consulted. The
macro normalises to `lhs - rhs ≤ 0` (`<` adds one; `≥` and `>` swap the sides) or `= 0`, keeps
the operands in written order and merges nothing. Scoped, as `=:=`. -/

/-- One summand of a side of `atom!`. -/
declare_syntax_cat logicLinTerm
/-- A numeral or an operand. -/
scoped syntax (name := linOne) term:max : logicLinTerm
/-- A numeral coefficient times an operand. -/
scoped syntax (name := linMul) term:max " * " term:max : logicLinTerm

/-- The relation of `atom!`. -/
declare_syntax_cat logicRel
scoped syntax (name := relLe) " ≤ " : logicRel
scoped syntax (name := relLt) " < " : logicRel
scoped syntax (name := relGe) " ≥ " : logicRel
scoped syntax (name := relGt) " > " : logicRel
scoped syntax (name := relEq) " = " : logicRel

/-- `atom!(lhs rel rhs)`. -/
scoped syntax:max (name := atomStx) (priority := high) "atom!(" sepBy1(logicLinTerm, " + ")
  logicRel sepBy1(logicLinTerm, " + ") ")" : term

/-- An integer literal for the placeholder spine. -/
def intLit (i : Int) : MacroM Term :=
  match i with
  | .ofNat n => `(Int.ofNat $(quote n))
  | .negSucc n => `(Int.negSucc $(quote n))

/-- The summands of one side, with sign `sgn`, added to the operands and the constant. -/
def linSide (sgn : Int) (side : Array Syntax) (ops : Array (Int × Term)) (k : Int) :
    MacroM (Array (Int × Term) × Int) := do
  let mut ops := ops
  let mut k := k
  for t in side do
    if t.getKind == ``linOne then
      match t[0].isNatLit? with
      | some n => k := k + sgn * n
      | none => ops := ops.push (sgn, ⟨t[0]⟩)
    else if t.getKind == ``linMul then
      match t[0].isNatLit? with
      | some n => ops := ops.push (sgn * n, ⟨t[2]⟩)
      | none => Macro.throwErrorAt t[0] "atom!: a coefficient must be a numeral"
    else Macro.throwErrorAt t "atom!: unexpected summand"
  return (ops, k)

/-- The expansion of `atom!`. -/
@[scoped macro atomStx] def expandAtom : Macro := fun stx => do
    let l := stx[1].getSepArgs
    let r := stx[2]
    let m := stx[3].getSepArgs
    -- `le` with the sides in the order `first - second (+ extra) ≤ 0`, or `eq`.
    let (rel, first, second, extra) ← match r.getKind with
      | ``relLe => pure (``Logic.Rel.le, l, m, (0 : Int))
      | ``relLt => pure (``Logic.Rel.le, l, m, 1)
      | ``relGe => pure (``Logic.Rel.le, m, l, 0)
      | ``relGt => pure (``Logic.Rel.le, m, l, 1)
      | ``relEq => pure (``Logic.Rel.eq, l, m, 0)
      | _ => Macro.throwErrorAt r "atom!: unexpected relation"
    -- the operands in written order
    let (ops, k) ← if r.getKind == ``relGe || r.getKind == ``relGt then do
        let (ops, k) ← linSide (-1) second #[] 0
        linSide 1 first ops k
      else do
        let (ops, k) ← linSide 1 first #[] 0
        linSide (-1) second ops k
    let mut spine ← `(Logic.Lin.nil $(← intLit (k + extra)))
    for (c, x) in ops.reverse do
      spine ← `(Logic.Lin.cons $(← intLit c) $x $spine)
    `(Logic.atom $(mkIdent rel) $spine)

/-- D7: a scoped macro rule. Macros are expanded before term elaborators, and the newest
matching macro is tried first, so this rule overrides the core `<|>` macro wherever
`Logic.Surface` is open, and only there (REPORT-3x finding 2). The site number is a fresh
macro scope, unique within the module. -/
scoped macro_rules
  | `($a <|> $b) => do
      let n ← withFreshMacroScope MonadQuotation.getCurrMacroScope
      `(Logic.choice $(quote n) $a (fun _ => $b))

scoped macro_rules
  | `($a =:= $b) => `(Logic.unify $a $b)
  | `($b &> $x) => `(Logic.ensure $b $x)

end Logic.Surface

namespace Cleap.Meta

/-! ## Parsing logic declarations with the logic syntax

A `@[logic]` declaration must be parsed with the scoped syntax of `Logic.Surface` active,
but attributes act only after parsing. `logicDecl` is a command parser tried before the stock
one on commands that start with a doc comment or `@[`: it parses the declaration modifiers,
and if they carry `logic` it rewinds and parses the whole declaration as
`open scoped Logic.Surface in` would. Otherwise it fails without consuming input, and the
stock `declaration` parser runs as if Cleap weren't there. The result is an ordinary
`declaration` node, so the elaborators below are unchanged. Members of a `mutual` block are
parsed as commands, so each marked member goes through here too. -/

open Lean Parser in
/-- The parser function of `logicDecl`. -/
def logicDeclFn : ParserFn := fun c s =>
  let iniSz := s.stackSize
  let iniPos := s.pos
  let s1 := (Command.declModifiers false).fn c s
  if s1.hasError then
    s1.restore iniSz iniPos |>.mkUnexpectedError "" (pushMissing := true)
  else
    let mods := s1.stxStack.back
    let attrs := mods[1]
    let insts := if attrs.getNumArgs == 0 then #[] else attrs[0][1].getSepArgs
    if insts.any isLogicAttr then
      let openStx := mkNode ``Command.openScoped #[mkAtom "scoped", mkNullNode #[mkIdent `Logic.Surface]]
      withOpenDeclFnCore openStx Command.declaration.fn c (s1.restore iniSz iniPos)
    else
      s1.restore iniSz iniPos |>.mkUnexpectedError "" (pushMissing := true)

open Lean Parser in
/-- `p` with the logic syntax active when `p`'s modifiers carry `@[logic]`; `p` is
`Command.declaration`, named so that the formatter and parenthesizer can delegate to it. -/
def withLogicScope (_p : Parser) : Parser :=
  { fn := logicDeclFn, info := (optional Command.docComment >> symbol "@[").info }

open Lean PrettyPrinter in
@[combinator_formatter withLogicScope]
def withLogicScope.formatter (p : Formatter) : Formatter := p

open Lean PrettyPrinter in
@[combinator_parenthesizer withLogicScope]
def withLogicScope.parenthesizer (p : Parenthesizer) : Parenthesizer := p

open Lean Parser in
/-- A declaration marked `@[logic]`, parsed with the logic syntax. -/
@[command_parser 5000] def logicDecl : Parser := withLogicScope Command.declaration

end Cleap.Meta

namespace Cleap.Meta

/-! ## Tiers -/

/-- Refuses to change an existing tier declaration (D20). -/
def checkTier {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (src : Name) (tier : Tier) : m Unit := do
  if let some t := findIn tierExt (← getEnv) src then
    unless t == tier do
      throwError "logic: `{src}` is already declared {t.describe}; a recorded tier is never changed (D20)"

/-- Records `tier` for `src` (after `checkTier`). -/
def declareTier {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (src : Name) (tier : Tier) : m Unit := do
  checkTier src tier
  if (findIn tierExt (← getEnv) src).isNone then
    modifyEnv fun env => tierExt.addEntry env (src, tier)

/-- `logic_narrowing`: derive the tier 1 lift of an existing definition and its group. -/
def deriveNarrowing (src : Name) : CoreM Unit := do
  if (← getEnv).find? src matches some (.inductInfo _) then
    throwError "logic: `logic_narrowing` applies to functions; for a type use `deriving instance Lifted for {src}`"
  checkTier src .narrowing
  if (findIn tierExt (← getEnv) src).isSome then return
  let ok ← try liftCommandElabM (liftGroup src)
    catch e => throwError "logic: the tier 1 derivation of `{src}` failed, so no tier is recorded: {e.toMessageData}"
  unless ok do throwError "logic: the tier 1 derivation of `{src}` failed, so no tier is recorded"
  let names := match Structural.eqnInfoExt.find? (← getEnv) src with
    | some info => info.declNames
    | none => #[src]
  for n in names do declareTier n .narrowing

initialize registerBuiltinAttribute {
  name := `logic_narrowing
  descr := "tier 1 (D20): derive the narrowing lift of an existing definition from its case tree"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do throwError "logic: `logic_narrowing` must be global"
    Atomic.atomically (deriveNarrowing decl) }

initialize registerBuiltinAttribute {
  name := `logic_rigid
  descr := "tier 2 (D20): logic code calls this definition rigidly, with its arguments made known first"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do throwError "logic: `logic_rigid` must be global"
    if (← getEnv).find? decl matches some (.inductInfo _) then
      throwError "logic: `logic_rigid` applies to functions, not types"
    Atomic.atomically (declareTier decl .rigid) }

syntax (name := logicTierCmd) "#logic_tier " ident : command

@[command_elab logicTierCmd] def elabLogicTier : CommandElab := fun stx => do
  let src ← resolveLogicName ⟨stx[1]⟩
  let env ← getEnv
  let shown := publicName env src
  match findIn tierExt env src with
  | some t => logInfo m!"{shown}: {t.describe}"
  | none => logInfo m!"{shown}: no tier declared, so logic code uses it as tier 2 (rigid)"

/-! ## `@[logic] def` -/

/-- One member of a logic group, as parsed. -/
structure LogicMember where
  /-- The declaration, with `@[logic]` removed and `noncomputable` added. -/
  decl : Syntax
  pub : Name
  skel : Name
  /-- Attribute instances other than `logic`, for the lifted declaration. -/
  attrs : Array Syntax
  doc? : Option (TSyntax ``Parser.Command.docComment)
  ref : Syntax

/-- The attribute instances of a declaration's modifiers. -/
def declAttrInstances (decl : Syntax) : Array Syntax :=
  let opt := decl[0][1]
  if opt.getNumArgs == 0 then #[] else opt[0][1].getSepArgs

/-- The kind of declaration, for messages. -/
def declKindName (defn : Syntax) : String :=
  match defn.getKind with
  | ``Parser.Command.theorem => "theorem"
  | ``Parser.Command.instance => "instance"
  | ``Parser.Command.abbrev => "abbrev"
  | ``Parser.Command.opaque => "opaque"
  | ``Parser.Command.structure => "structure"
  | ``Parser.Command.inductive => "inductive"
  | ``Parser.Command.example => "example"
  | ``Parser.Command.axiom => "axiom"
  | k => k.toString

/-- The member of a `@[logic]` declaration, or `none` if it has no `logic` attribute. -/
def logicMember? (decl : Syntax) : CommandElabM (Option LogicMember) := do
  let insts := declAttrInstances decl
  let logics := insts.filter isLogicAttr
  if logics.isEmpty then return none
  unless logics.size == 1 do throwErrorAt logics[1]! "logic: `logic` appears twice"
  let inst := logics[0]!
  unless inst[0].isNone || inst[0][0].isNone do
    throwErrorAt inst "logic: `logic` can't be `local` or `scoped`"
  let mods := decl[0]
  let defn := decl[1]
  unless defn.getKind == ``Parser.Command.definition do
    throwErrorAt defn "logic: `@[logic]` applies only to `def`, not to `{declKindName defn}`"
  -- Keep a doc comment and attributes; reject other modifiers (small and reversible).
  for i in [2:mods.getNumArgs] do
    unless mods[i].isNone do
      throwErrorAt mods[i] "logic: modifiers other than a doc comment and attributes are not supported on a logic definition"
  let declId := defn[1]
  let shortName := declId[0].getId
  if shortName.isAnonymous || (`_root_).isPrefixOf shortName then
    throwErrorAt declId "logic: the name must be relative to the current namespace"
  let pub := (← getCurrNamespace) ++ shortName
  let env ← getEnv
  if env.contains pub then
    throwErrorAt declId m!"logic: `{pub}` is already a declaration"
  if (findIn skeletonExt env pub).isSome then
    throwErrorAt declId m!"logic: `{pub}` is already a logic definition"
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if mods[0].isNone then none else some ⟨mods[0][0]⟩
  -- `declModifiers` has no quotation category; take the node from a quoted declaration.
  let ncMods := (← `(command| noncomputable def x := 0)).raw[0]
  let decl' := decl.setArg 0 ncMods
  return some { decl := decl', pub, skel := skelRoot ++ pub,
                attrs := insts.filter (!isLogicAttr ·), doc?, ref := decl }

/-- The constants that `roots` use, transitively, that are not in `env0` and not in `skip`, in
dependency order (a constant after those it uses). -/
partial def newConstants (env0 env1 : Environment) (skip : NameSet) (roots : Array Expr) : Array Name :=
  let rec visit (n : Name) (st : NameSet × Array Name) : NameSet × Array Name :=
    let (seen, out) := st
    if seen.contains n || env0.contains n || skip.contains n then (seen, out) else
    let seen := seen.insert n
    match env1.find? n with
    | none => (seen, out)
    | some ci =>
      let uses := ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[])
      let (seen, out) := uses.foldl (fun st m => visit m st) (seen, out)
      (seen, out.push n)
  let uses := roots.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  (uses.foldl (fun st m => visit m st) ({}, #[])).2

/-- Renames constants in `e` by `ren`. -/
def renameConsts (ren : NameMap Name) (e : Expr) : Expr :=
  e.replace fun sub => match sub with
    | .const n ls => (ren.find? n).map (Expr.const · ls)
    | _ => none

/-! ### Redexes over a recursive call (D27, Q16)

Before it compiles a recursion, Lean's `addPreDefinitions` beta-reduces every redex `(fun x => b) a`
whose arguments are all applications of the constants being defined (`betaReduceLetRecApps`; it is
meant for the applications that a `let rec` leaves). In a logic definition that turns one shared call
into several. An application that the elaborator marked as a recursive call isn't reduced, so an
ordinary definition keeps its redexes. Three things keep them here:

* `markRecArgs` marks the arguments again before the skeletons are declared, since the pre-definitions
  that step 1 gives back carry no marks;
* `lostRedex?` refuses a redex whose argument the elaborator itself left unmarked in step 1 (it does
  for `k |>.f`): Lean has reduced that one before anything here can read it;
* `checkDeclared` compares each declared skeleton with the body it was declared from, and refuses any
  difference, whichever step of Lean's made it. -/

/-- `e` with the arguments of every redex that are applications of one of `names` marked as recursive
calls, as Lean's elaborator marks them. The marks are erased when the definition is declared. -/
def markRecArgs (names : Array Name) (ref : Syntax) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    if e.isApp && e.getAppFn.isLambda then
      let mark := fun (a : Expr) =>
        if a.getAppFn.constName?.any names.contains then mkRecAppWithSyntax a ref else a
      return .done (mkAppN e.getAppFn (e.getAppArgs.map mark))
    return .continue)

/-- `e` without what `addPreDefinitions` may change and the lifter doesn't read: metadata, and whether
a `let` is marked non-dependent. -/
def withoutMarks (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => return .done <| match e with
    | .mdata _ b => b
    | .letE n t v b _ => .letE n t v b false
    | e => e)

/-- Refuses if Lean declared the skeleton `skel` with another body than `intended`. -/
def checkDeclared (pub skel : Name) (intended : Expr) : CoreM Unit := do
  let env ← getEnv
  let declared? := match Structural.eqnInfoExt.find? env skel with
    | some info => some info.value
    | none => (env.find? skel).bind (·.value?)
  let some declared := declared? | throwError "logic: internal: the skeleton of `{pub}` was not declared"
  unless (← withoutMarks declared) == (← withoutMarks intended) do
    throwError "logic: Lean changed the body of `{pub}` while declaring it, which could lose the \
      sharing of a value (D27). The body written:{indentExpr intended}\nThe body declared:{indentExpr declared}"

/-- A redex of the source whose arguments are all calls of the definitions being elaborated, with none
of them marked as a recursive call: `addPreDefinitions` has reduced it. Read from the elaborator's
information trees, which hold every term as it was elaborated. -/
def lostRedex? (trees : PersistentArray InfoTree) : Option Syntax :=
  trees.foldl (init := none) fun found? t => t.foldInfo (init := found?) fun ctx info found? =>
    match info with
    | .ofTermInfo i =>
      let e := (Lean.instantiateMVarsCore ctx.mctx i.expr).1
      let isRec := fun (a : Expr) => match a.getAppFn with
        | .fvar x => (i.lctx.find? x).any (·.isAuxDecl)
        | _ => false
      if e.isApp && e.getAppFn.isLambda && e.getAppArgs.all isRec then
        -- The innermost syntax with a position: outer terms may elaborate to the same redex.
        if i.stx.getPos?.isSome then some i.stx else found? <|> some i.stx
      else found?
    | _ => found?

/-- Elaborates a logic group (see the module doc). `cmd` is the declaration or `mutual` block
to elaborate in step 1. -/
def elabLogicGroupCore (cmd : Syntax) (members : Array LogicMember) : CommandElabM Unit := do
  let env0 ← getEnv
  let errors0 := Atomic.errorCount (← get).messages
  let pubs : NameSet := members.foldl (fun s m => s.insert m.pub) {}
  -- Step 1: elaborate at the public names, with stubs for every other logic definition.
  let wrapped ← `(command| open Logic.Surface in $(⟨cmd⟩):command)
  let surface := [OpenDecl.explicit `failed ``Logic.failed, OpenDecl.explicit `free ``Logic.free]
  let result? ← withStubs pubs cmd do
    let stubs := (← getEnv)
    let trees0 := (← getInfoTrees).size
    withScope (fun sc => { sc with openDecls := surface ++ sc.openDecls }) (elabCommand wrapped)
    if Atomic.errorCount (← get).messages > errors0 then return none
    let trees := (← getInfoTrees).toArray.toSubarray trees0 |>.toArray.toPArray'
    if let some stx := lostRedex? trees then
      throwErrorAt stx "logic: Lean reduces this application of a written function to a recursive \
        call, which would lose the sharing of the call's value (D27). Write the call as `f x`, or bind \
        it with `let`"
    let env1 ← getEnv
    let mut infos : Array (LogicMember × ConstantInfo × Expr) := #[]
    for m in members do
      let some ci := env1.find? m.pub | throwError "logic: `{m.pub}` was not declared"
      if let some info := WF.eqnInfoExt.find? env1 m.pub then
        -- Step A10.1 (Z2): the call at fault, where it is found.
        let why? ← try liftTermElabM (rebuiltCallText? m.pub (members.map (·.pub)) info.value)
          catch e => if e.isRuntime || e.isInterrupt then throw e else pure none
        throwErrorAt m.ref (m!"logic: `{m.pub}` is not structurally recursive; a logic definition must be \
          (L3, D3)" ++ (why?.map (m!". " ++ ·)).getD m!"")
      let value ← match Structural.eqnInfoExt.find? env1 m.pub with
        | some info => pure info.value
        | none => match ci.value? with
          | some v => pure v
          | none => throwError "logic: `{m.pub}` has no value"
      infos := infos.push (m, ci, value)
    -- The stubs are exactly the constants of `stubs` that are not in `env0`.
    let skip := (members.map (·.pub)).foldl (·.insert ·) ({} : NameSet)
    let stubNames := (skeletonExt.getState env0).toList.filterMap fun (p, _) =>
      if stubs.contains p && !env0.contains p then some p else none
    let skip := stubNames.foldl (·.insert ·) skip
    let roots := infos.foldl (fun acc (_, ci, v) => acc.push ci.type |>.push v) #[]
    let aux := newConstants env0 env1 skip roots
    let auxInfos ← aux.mapM fun n => do
      let some ci := env1.find? n | throwError "logic: `{n}` vanished"
      return (n, ci, Match.Extension.getMatcherInfo? env1 n, getReducibilityStatusCore env1 n)
    return some (infos, auxInfos, stubNames)
  let some (infos, auxInfos, stubNames) := result? | return
  -- Step 2: rename, re-add the auxiliary declarations, declare the skeletons. Only the public
  -- names that were stubbed are renamed: a plain declaration that now owns a logic definition's
  -- public name keeps its meaning.
  let mut ren : NameMap Name := stubNames.foldl (init := {}) fun m p =>
    match findIn skeletonExt env0 p with
    | some s => m.insert p s
    | none => m
  for m in members do ren := ren.insert m.pub m.skel
  for (n, _, _, _) in auxInfos do
    let n' := match members.find? (·.pub.isPrefixOf n) with
      | some m => n.replacePrefix m.pub m.skel
      | none => skelRoot ++ n
    ren := ren.insert n n'
  do
    for (n, ci, mi?, red) in auxInfos do
      let some n' := ren.find? n | unreachable!
      if mi?.isNone && (Structural.eqnInfoExt.find? (← getEnv) n).isSome then
        throwError "logic: auxiliary recursive definitions (`where`, `let rec`) are not supported yet: `{n}`"
      let decl ← match ci with
        | .defnInfo v =>
          let v' : DefinitionVal := { v with name := n', type := renameConsts ren v.type, value := renameConsts ren v.value }
          pure (Declaration.defnDecl v')
        | .thmInfo v =>
          let v' : TheoremVal := { v with name := n', type := renameConsts ren v.type, value := renameConsts ren v.value }
          pure (Declaration.thmDecl v')
        | _ => throwError "logic: unexpected auxiliary declaration `{n}`"
      liftCoreM <| addDecl decl
      if let some mi := mi? then modifyEnv fun env => Match.Extension.addMatcherInfo env n' mi
      setReducibilityStatus n' red
    let preDefs := infos.map fun (m, ci, v) =>
      ({ ref := m.ref, kind := .def, levelParams := ci.levelParams,
         modifiers := { computeKind := .noncomputable }, declName := m.skel, binders := mkNullNode,
         type := renameConsts ren ci.type, value := renameConsts ren v,
         termination := .none } : PreDefinition)
    let skels := members.map (·.skel)
    liftTermElabM do
      let marked ← preDefs.mapM fun d => return { d with value := ← markRecArgs skels d.ref d.value }
      addPreDefinitions (← getLCtx, ← getLocalInstances) marked
    if Atomic.errorCount (← get).messages > errors0 then return
    for (m, d) in members.zip preDefs do
      liftCoreM <| withRef m.ref <| checkDeclared m.pub m.skel d.value
  -- Step 3: record, declare tier 1, lift, apply the other attributes to the lifted declaration.
  for m in members do
    modifyEnv fun env => skeletonExt.addEntry env (m.pub, m.skel)
    modifyEnv fun env => tierExt.addEntry env (m.skel, .narrowing)
  -- A marked `mutual` block may hold several dependency groups: lift each member, callees
  -- first (a depth-first post-order over the calls between members; a cycle is one recursive
  -- group, lifted whole by its first member). `liftGroup` does nothing for a member already
  -- lifted with an earlier one's group.
  let env1 ← getEnv
  let skels := members.map (·.skel)
  let uses : NameMap (Array Name) ← members.foldlM (init := {}) fun uses m =>
    return uses.insert m.skel
      (((env1.find? m.skel).map (·.type.getUsedConstants)).getD #[] ++ (← bodyUses m.skel))
  let callees := fun (m : LogicMember) =>
    let used := (uses.find? m.skel).getD #[]
    members.filter fun c => c.skel != m.skel && used.contains c.skel
  let mut order : Array LogicMember := #[]
  let mut started : NameSet := {}
  for root in members do
    -- An explicit stack: (member, whether its callees were pushed).
    let mut stack : Array (LogicMember × Bool) := #[(root, false)]
    repeat
      let some (m, expanded) := stack.back? | break
      stack := stack.pop
      if expanded then
        unless order.any (·.skel == m.skel) do order := order.push m
      else if !started.contains m.skel then
        started := started.insert m.skel
        stack := stack.push (m, true)
        for c in callees m do
          unless started.contains c.skel do stack := stack.push (c, false)
  unless order.size == skels.size do throwError "logic: internal error ordering the mutual block"
  for m in order do
    unless ← liftGroup m.skel do return
  for m in members do
    let lifted := m.pub ++ `L
    if let some doc := m.doc? then
      addDocStringCore lifted (← getDocStringText doc)
    unless m.attrs.isEmpty do
      liftTermElabM do
        let attrs ← elabAttrs m.attrs
        Term.applyAttributes lifted attrs

/-- `elabLogicGroupCore`, all or none (doc/TASK-E8.md H1): any failure, an exception or a logged
error, leaves the environment as it was; the messages stay. -/
def elabLogicGroup (cmd : Syntax) (members : Array LogicMember) : CommandElabM Unit :=
  Atomic.atomically (elabLogicGroupCore cmd members)

/-- `@[logic] def f … := body`: intercepted before Lean's declaration elaborator, so no plain
`f` is declared (D6). Declarations without `@[logic]` fall through unchanged. -/
@[command_elab Lean.Parser.Command.declaration] def elabLogicDef : CommandElab := fun stx => do
  let some m ← logicMember? stx | throwUnsupportedSyntax
  elabLogicGroup m.decl #[m]

/-- `mutual @[logic] def f … @[logic] def g … end`: a group of logic definitions. Every member
must carry `@[logic]`; a block without any falls through unchanged. -/
@[command_elab Lean.Parser.Command.mutual] def elabLogicMutual : CommandElab := fun stx => do
  let decls := stx[1].getArgs
  let ms ← decls.mapM logicMember?
  if ms.all Option.isNone then throwUnsupportedSyntax
  let mut members : Array LogicMember := #[]
  for (d, m?) in decls.zip ms do
    let some m := m? | throwErrorAt d "logic: in a `mutual` block with `@[logic]` definitions, every member needs `@[logic]`"
    members := members.push m
  let cmd := mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode (members.map (·.decl)), mkAtom "end"]
  elabLogicGroup cmd members

/-- `set_option linter.cleap.choiceScope false` switches the warning for `g &> x <|> y` off. -/
register_option linter.cleap.choiceScope : Bool := {
  defValue := true
  descr := "warn where the guards before an unbracketed `<|>` hold for its left side only (step LU5)" }

/-- The `@[logic]` declarations of a command: itself, or the members of a `mutual` block. -/
def logicDecls (cmd : Syntax) : Array Syntax :=
  let decls := if cmd.isOfKind ``Parser.Command.mutual then cmd[1].getArgs else #[cmd]
  decls.filter fun d => d.isOfKind ``Parser.Command.declaration && (declAttrInstances d).any isLogicAttr

/-- **The warning for `g &> x <|> y`**, which means `(g &> x) <|> y` (step LU5, on by default by Tim's choice of 27 December 2026). It reads the text of a logic definition after the definition was elaborated, so it can't change a meaning. Other commands have no `&>`, and aren't read. -/
initialize addLinter {
  name := `linter.cleap.choiceScope
  run := withSetOptionIn fun cmd => do
    for d in logicDecls cmd do
      for b in Cleap.Meta.ChoiceScope.boundaries ``Logic.Surface.ensureStx d do
        Linter.logLintIf linter.cleap.choiceScope b.token b.text }

/-- **Naming a logic definition in `open … (…)`** (step E12.3, doc/TASK-E12.md F5, T5). A logic
definition `P` declares no plain constant at `P` (D6: its lift `P.L`, its group `P.G`, its skeleton
`LogicSkel.P`), so Lean refuses `open Ns (P)` as an unknown constant. This elaborator, registered
for Lean's own `open` syntax like `elabLogicDef` for declarations, takes only that failing case:
an `open Ns (x …)` where some `x` names no constant in any namespace `Ns` resolves to, and is the
public name of a logic definition there. It says what to write: the qualified name `Ns.x` in a
logic body, or `open Ns`. It declares nothing; every other `open` falls through unchanged
(`throwUnsupportedSyntax`), so a selective open that Lean accepts is never changed. No ordinary
constant is added only so that the selective open works (F5). -/
@[command_elab Lean.Parser.Command.open] def elabOpenLogicHint : CommandElab := fun stx => do
  let decl := stx[1]
  unless decl.isOfKind ``Lean.Parser.Command.openOnly do throwUnsupportedSyntax
  let env ← getEnv
  let some nss ← (try some <$> liftCoreM (resolveNamespace ⟨decl[0]⟩) catch _ => pure none)
    | throwUnsupportedSyntax
  for idStx in decl[2].getArgs do
    let x := idStx.getId
    if nss.any (fun ns => env.contains (ns ++ x)) then continue
    if let some ns := nss.find? fun ns => (findIn skeletonExt env (ns ++ x)).isSome then
      throwErrorAt idStx m!"logic: `{ns ++ x}` is a logic definition, which declares no plain \
        constant at its name (only `{ns ++ x ++ `L}`, its group and its skeleton), so \
        `open {ns} ({x})` can't name it. In a logic body write `{ns ++ x}`, or open the whole \
        namespace with `open {ns}` (step E12.3)"
  throwUnsupportedSyntax

end Cleap.Meta
