import Experiments.Placeholders
import Experiments.Meta.Ext

/-!
# Experiments.Meta.LogicDef: `@[logic] def` (X1, X2; D6, D7, Q13)

Metaprogram module (exempt from the text check by name).

`@[logic] def f … := body` elaborates `body` at plain types into the skeleton
`LogicSkel.<ns>.f` (`noncomputable`, never executed) and records `<ns>.f ↦ LogicSkel.<ns>.f`
in `skeletonExt`. The attribute is intercepted before Lean's declaration elaborator, so no
plain-typed `<ns>.f` is declared (D6). `mutual` blocks whose members all carry `@[logic]` do the
same for a group. `logic` is not a keyword (see `Ext`, the `logic` attribute surface).

While a body is elaborated:

* the scoped macro rule of `Logic.Surface` is active, so `a <|> b` becomes
  `Logic.choice n a (fun _ => b)` with a site number `n` unique in the module (D7);
* `failed` and `free` mean `Logic.failed` and `Logic.free`;
* name resolution sees skeletons, with Lean's priorities: see `skeletonOpens` (Q13). Locals
  shadow all of these as usual.
-/

open Lean Elab Command

namespace Logic.Surface

/-- D7, mechanism A (works): a scoped macro rule. Macros are expanded before term elaborators
(`Lean.Elab.Term.elabTermAux`), and the newest matching macro is tried first, so this rule
overrides the core `<|>` macro wherever `Logic.Surface` is open, and only there. The site
number is a fresh macro scope, unique within the module. -/
scoped macro_rules
  | `($a <|> $b) => do
      let n ← withFreshMacroScope MonadQuotation.getCurrMacroScope
      `(Logic.choice $(quote n) $a (fun _ => $b))

end Logic.Surface

namespace Exp.Meta

/-- Prefixes of a namespace, innermost first, ending with the root. -/
def namespacePrefixes : Name → List Name
  | .anonymous => [.anonymous]
  | n@(.str p _) => n :: namespacePrefixes p
  | n@(.num p _) => n :: namespacePrefixes p

/-- The relative name of `n` under the namespace `p`, if `p` is a proper prefix of `n`. -/
def relativeTo (p n : Name) : Option Name :=
  if p.isAnonymous then some n
  else if p.isPrefixOf n && p != n then some (n.replacePrefix p .anonymous)
  else none

/-- The open declarations added while a logic body is elaborated (Q13).

For each recorded logic definition `P` and each prefix `p` of the current namespace, innermost
first, the name of `P` relative to `p` is opened explicitly as its skeleton, unless an inner
prefix already gave that relative name. This reproduces Lean's rule that the innermost
namespace wins: plain `simple` opens of every prefix would make `f` ambiguous between `A.f` and
`A.B.f` inside `A.B` (tested). For each namespace `o` the user opened, `LogicSkel.o` is opened.
-/
def skeletonOpens (env : Environment) (ns : Name) (opens : List OpenDecl) : List OpenDecl := Id.run do
  let skels := (skeletonExt.getState env).toList
  let mut seen : NameSet := {}
  let mut explicit : Array OpenDecl := #[]
  for p in namespacePrefixes ns do
    let mut level : Array Name := #[]
    for (pub, skel) in skels do
      if let some rel := relativeTo p pub then
        unless seen.contains rel do
          explicit := explicit.push (OpenDecl.explicit rel skel)
          level := level.push rel
    seen := level.foldl (·.insert ·) seen
  let fromOpens := opens.filterMap fun
    | .simple o exs => some (OpenDecl.simple (skelRoot ++ o) exs)
    | .explicit .. => none
  let surface := [OpenDecl.explicit `failed ``Logic.failed, OpenDecl.explicit `free ``Logic.free]
  return surface ++ explicit.toList ++ fromOpens

/-- Runs `x` with skeletons visible to name resolution. -/
def withSkeletonScope {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let ns ← getCurrNamespace
  let env ← getEnv
  withScope (fun sc => { sc with openDecls := skeletonOpens env ns sc.openDecls ++ sc.openDecls }) x

/-- The public name and the rewritten declaration of one `def` inside `logic`. -/
def skeletonDecl (decl : Syntax) : CommandElabM (Name × Name × Syntax) := do
  let mods := decl[0]
  let defn := decl[1]
  unless defn.getKind == ``Parser.Command.definition do
    throwErrorAt defn "logic: only `def` is supported here"
  -- Keep a doc comment; reject other modifiers (small and reversible; recorded in REPORT-3x).
  for i in [1:mods.getNumArgs] do
    unless mods[i].isNone do
      throwErrorAt mods[i] "logic: modifiers other than a doc comment are not supported"
  let declId := defn[1]
  let shortName := declId[0].getId
  if shortName.isAnonymous || (`_root_).isPrefixOf shortName then
    throwErrorAt declId "logic: the name must be relative to the current namespace"
  let pub := (← getCurrNamespace) ++ shortName
  if (← getEnv).contains pub then
    throwErrorAt declId m!"logic: `{pub}` is already a plain declaration"
  let skel := skelRoot ++ pub
  let newId := mkIdentFrom declId[0] (`_root_ ++ skel)
  let declId' := declId.setArg 0 newId
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if mods[0].isNone then none else some ⟨mods[0][0]⟩
  -- `declModifiers` has no quotation category; take the node from a quoted declaration.
  let ncMods := (← `(command| noncomputable def x := 0)).raw[0]
  let mods' := match doc? with
    | some d => ncMods.setArg 0 (mkNullNode #[d.raw])
    | none => ncMods
  let decl' := (decl.setArg 0 mods').setArg 1 (defn.setArg 1 declId')
  return (pub, skel, decl')

/-- Elaborates skeleton declarations and records them. -/
def elabSkeletons (cmd : Syntax) (names : Array (Name × Name)) : CommandElabM Unit := do
  let wrapped ← `(command| open Logic.Surface in $(⟨cmd⟩):command)
  withSkeletonScope (elabCommand wrapped)
  -- Record only what was actually declared (an elaboration error leaves nothing to record).
  let env ← getEnv
  for (pub, skel) in names do
    if env.contains skel then
      modifyEnv fun env => skeletonExt.addEntry env (pub, skel)

/-- The attribute-free declaration of a `@[logic] def`, or `none` if it has no `logic`
attribute. `@[logic rigid]` is a tier declaration, not a definition form. -/
def logicDecl? (decl : Syntax) : CommandElabM (Option Syntax) := do
  let some rigid ← logicAttrOf? (declAttrInstances decl) | return none
  if rigid then
    throwErrorAt decl[0] "logic: `@[logic rigid]` declares the tier of an existing function; use `attribute [logic rigid] f`"
  return some (decl.setArg 0 (decl[0].setArg 1 mkNullNode))

/-- `@[logic] def f … := body`: intercepted before Lean's declaration elaborator, so no plain
`f` is declared (D6). Declarations without `@[logic]` fall through unchanged. -/
@[command_elab Lean.Parser.Command.declaration] def elabLogicDef : CommandElab := fun stx => do
  let some decl ← logicDecl? stx | throwUnsupportedSyntax
  let (pub, skel, decl') ← skeletonDecl decl
  elabSkeletons decl' #[(pub, skel)]

/-- `mutual @[logic] def f … @[logic] def g … end`: a group of logic definitions. Every member
must carry `@[logic]`; a block without any falls through unchanged. -/
@[command_elab Lean.Parser.Command.mutual] def elabLogicMutual : CommandElab := fun stx => do
  let members := stx[1].getArgs
  let stripped ← members.mapM logicDecl?
  if stripped.all Option.isNone then throwUnsupportedSyntax
  let mut decls : Array Syntax := #[]
  let mut names : Array (Name × Name) := #[]
  for (m, d?) in members.zip stripped do
    let some d := d? | throwErrorAt m "logic: in a mutual block with `@[logic]` definitions, every member needs `@[logic]`"
    let (pub, skel, d') ← skeletonDecl d
    decls := decls.push d'
    names := names.push (pub, skel)
  let mutualCmd := mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode decls, mkAtom "end"]
  elabSkeletons mutualCmd names

/-- Resolves an identifier as logic code sees it: a logic definition's public name resolves to
its skeleton, any other name to its constant. -/
def resolveLogicName (id : Ident) : CommandElabM Name :=
  withSkeletonScope <| liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id

/-- `#logic_skeleton f` prints the skeleton a name resolves to (X2). -/
elab "#logic_skeleton " id:ident : command => do
  let n ← resolveLogicName id
  logInfo m!"{id.getId} ↦ {n}"

end Exp.Meta
