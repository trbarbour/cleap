import Experiments.Prelude
import Experiments.Meta.Ext
import Experiments.Meta.Shape

/-!
# Experiments.Meta.LiftType: generated lifted types (X3; D2, Q5)

Metaprogram module (exempt from the text check by name).

`attribute [logic] T` generates, for the inductive type `T` and every type in its mutual group:

* `T.L`: the original constructors with lifted fields, plus the extra constructors of
  `Shape.extraCtors`. Parameters become `(α : Type)`; a parameter stands for the lifted element
  type. Fields of the group's types, and of types lifted earlier, are lifted; a nested
  occurrence such as `List Tree` becomes `List.L Tree.L`.
* `instance : Exp.NonDet (T.L α…)`, which needs nothing of `α`.
* `T.L.narrow : [Exp.NonDet α]… → (i : ID) → (T.L α… → β) → β`: one branch per constructor,
  with the arities, each building argument holes `hole (i.child t)` (D11); it needs
  `[Exp.NonDet α]` for every parameter, to build element holes.
* `T.L.choice?` and `T.L.branch`, small inspection functions for the tests.
* `T.L.embed : (α → α')… → T α… → T.L α'…`, defined with the recursor (so it is
  `noncomputable`), used only for the sanity checks of X4.

Restrictions (reported, small and reversible): parameters must be types and are lifted at
`Type`; no indices (D26 is out of scope); no function-typed or dependent fields; constructor
names must not clash with the extra constructors.
-/

open Lean Elab Command Meta

namespace Exp.Meta

/-- The lifted name of a type: `T ↦ T.L`. -/
def liftedTypeName (t : Name) : Name := t ++ `L

/-- An identifier for the absolute name `n`. Generated commands are elaborated at the root
namespace with no open declarations (`atRoot`), so the plain name is absolute: `_root_.T.L`
cannot be used, since Lean does not resolve it to the type being declared (tested). -/
def rootIdent (n : Name) : Ident := mkIdent n

/-- Runs `x` at the root namespace with no open declarations. -/
def atRoot {α : Type} (x : CommandElabM α) : CommandElabM α :=
  withScope (fun sc => { sc with currNamespace := .anonymous, openDecls := [] }) x

/-- Lifts a type, given as an expression over the parameters `ps` (fvars ↦ binder idents), to
syntax. `group` lists the types being lifted now. -/
partial def liftTypeSyntax (group : List Name) (ps : Array (Expr × Ident)) (t : Expr) :
    MetaM Term := do
  let t ← instantiateMVars t
  if let some (_, id) := ps.find? (·.1 == t) then return id
  match t.getAppFn with
  | .const c _ =>
    let lifted : Ident ←
      if group.contains c then pure (rootIdent (liftedTypeName c))
      else match findIn liftedTypeExt (← getEnv) c with
        | some info => pure (mkCIdent info.lifted)
        | none => throwError "logic: type `{c}` has no lifted type yet (use `attribute [logic] {c}`)"
    let args ← t.getAppArgs.mapM (liftTypeSyntax group ps)
    if args.isEmpty then return lifted
    `($lifted $args*)
  | _ =>
    if t.isArrow then
      throwError "logic: function-typed fields are not supported: {t}"
    throwError "logic: cannot lift the type {t}"

/-- Lifts a type to an expression: parameters by `ps` (orig fvar ↦ lifted fvar), constants
by `liftedTypeExt`. -/
partial def liftTypeExpr (ps : Array (Expr × Expr)) (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  if let some (_, p) := ps.find? (·.1 == t) then return p
  match t.getAppFn with
  | .const c _ =>
    let some info := findIn liftedTypeExt (← getEnv) c
      | throwError "logic: type `{c}` has no lifted type"
    let args ← t.getAppArgs.mapM (liftTypeExpr ps)
    return mkAppN (mkConst info.lifted) args
  | _ => throwError "logic: cannot lift the type {t}"

/-- A user-facing binder name: macro scopes erased, inaccessible names replaced. -/
def cleanName (n : Name) (fallback : String) (k : Nat) : Name :=
  let n := n.eraseMacroScopes
  if n.isAnonymous || n.hasNum || n.toString.any (· == '✝') then
    Name.mkSimple s!"{fallback}{k}"
  else n

/-- The fields of one constructor: names and lifted types. -/
def ctorFields (group : List Name) (iv : InductiveVal) (ctor : Name) :
    MetaM (Array (Name × Term) × Nat) := do
  let ci ← getConstInfoCtor ctor
  forallTelescopeReducing ci.type fun xs _ => do
    let params := xs[:iv.numParams].toArray
    let fields := xs[iv.numParams:].toArray
    let ps ← params.mapIdxM fun k p => do
      return (p, mkIdent (cleanName (← p.fvarId!.getUserName) "α" k))
    let mut out := #[]
    for h : k in [:fields.size] do
      let f := fields[k]
      let ty ← inferType f
      if ty.hasAnyFVar (fun v => fields.any (·.fvarId! == v)) then
        throwError "logic: dependent field in `{ctor}` is not supported"
      let name := cleanName (← f.fvarId!.getUserName) "a" k
      out := out.push (name, ← liftTypeSyntax group ps ty)
    return (out, fields.size)

/-- Checks that every parameter is a type, and returns the parameter names. -/
def typeParams (iv : InductiveVal) : MetaM (Array Name) := do
  forallTelescopeReducing iv.type fun xs _ => do
    unless iv.numIndices == 0 do
      throwError "logic: indexed families are not supported here (D26)"
    xs[:iv.numParams].toArray.mapIdxM fun k p => do
      unless (← inferType p).isSort do
        throwError "logic: parameter {p} of {iv.name} is not a type"
      return cleanName (← p.fvarId!.getUserName) "α" k

/-- Generates `T.L.embed` with the recursor of `T` (see the module doc). -/
def mkEmbed (t : Name) : MetaM Name := do
  let iv ← getConstInfoInduct t
  let recName := mkRecName t
  let rv ← getConstInfoRec recName
  let name := liftedTypeName t ++ `embed
  -- Levels: the motive's universe first (motives return `Type`), parameters at `Type`.
  let lvls := rv.levelParams.map fun _ => Level.zero
  let lvls := match lvls with
    | [] => []
    | _ :: rest => if rv.levelParams.length > iv.levelParams.length then Level.one :: rest else lvls
  let pnames ← typeParams iv
  let tyDecls (suffix : String) : Array (Name × BinderInfo × (Array Expr → MetaM Expr)) :=
    pnames.map fun n => (n.appendAfter suffix, BinderInfo.implicit, fun _ => pure (mkSort Level.one))
  withLocalDecls (tyDecls "") fun αs => do
  withLocalDecls (tyDecls "'") fun βs => do
  let eDecls : Array (Name × BinderInfo × (Array Expr → MetaM Expr)) :=
    (pnames.zip (αs.zip βs)).map fun (n, a, b) =>
      (Name.mkSimple s!"e_{n}", BinderInfo.default, fun _ => mkArrow a b)
  withLocalDecls eDecls fun es => do
    let ps := αs.zip βs
    let recC := mkConst recName lvls
    let recTy ← instantiateForall (← inferType recC) αs
    forallBoundedTelescope recTy (some (rv.numMotives + rv.numMinors)) fun mvs _ => do
      let motiveFVs := mvs[:rv.numMotives].toArray
      let minorFVs := mvs[rv.numMotives:].toArray
      -- Motives: `fun (_ : τ) => lift τ`.
      let motives ← motiveFVs.mapM fun m => do
        forallTelescope (← inferType m) fun ys _ => do
          let dom ← inferType ys.back!
          mkLambdaFVars #[ys.back!] (← liftTypeExpr ps dom)
      let motiveSubst := fun (e : Expr) => e.replaceFVars motiveFVs motives
      -- Minors.
      let minors ← minorFVs.mapM fun mn => do
        let ty := motiveSubst (← inferType mn)
        forallTelescope ty fun bs concl => do
          let concl ← whnfCore concl
          -- `concl` is `lift τ`; the constructor applied is in the original minor type.
          let origConcl ← forallTelescope (← inferType mn) fun _ c => pure c
          let ctorApp := origConcl.appArg!
          let some ctor := ctorApp.getAppFn.constName? | throwError "embed: no constructor in {ctorApp}"
          let cv ← getConstInfoCtor ctor
          let some tinfo := findIn liftedTypeExt (← getEnv) cv.induct
            | throwError "embed: {cv.induct} is not lifted"
          let some (_, lctor) := tinfo.ctors.find? (·.1 == ctor)
            | throwError "embed: no lifted constructor for {ctor}"
          let nf := cv.numFields
          let fields := bs[:nf].toArray
          let ihs := bs[nf:].toArray
          let ihFor (f : Expr) : MetaM (Option Expr) := ihs.findM? fun ih => do
            let ity ← inferType ih
            return ity.getAppArgs.back? == some f
          let ctorParams := ctorApp.getAppArgs[:cv.numParams].toArray
          -- Re-express the constructor's parameters over the minor's binders.
          let lparams ← ctorParams.mapM (liftTypeExpr ps)
          let vals ← fields.mapM fun f => do
            if let some ih ← ihFor f then return ih
            let fty ← inferType f
            if let some (_, e) := (αs.zip es).find? (·.1 == fty) then return mkApp e f
            match fty.getAppFn with
            | .const c _ =>
              let some finfo := findIn liftedTypeExt (← getEnv) c
                | throwError "embed: field type {fty} is not lifted"
              let args := fty.getAppArgs
              unless args.isEmpty do
                throwError "embed: non-recursive polymorphic field {fty} is not supported"
              return mkApp (mkConst finfo.embed) f
            | _ => throwError "embed: unsupported field type {fty}"
          let _ := concl
          mkLambdaFVars bs (mkAppN (mkConst lctor) (lparams ++ vals))
      let body := mkAppN recC (αs ++ motives ++ minors)
      let value ← mkLambdaFVars (αs ++ βs ++ es) body
      let type ← inferType value
      addDecl <| .defnDecl {
        name, levelParams := [], type, value
        hints := .abbrev, safety := .safe }
      modifyEnv (addNoncomputable · name)
      return name

/-- Generates the lifted types of `t`'s mutual group (see the module doc). Elaborated at the
root namespace. -/
def liftTypeGroup (t : Name) : CommandElabM Unit := atRoot (go t)

where go (t : Name) : CommandElabM Unit := do
  let iv ← liftTermElabM <| getConstInfoInduct t
  let group := iv.all
  for g in group do
    if (findIn liftedTypeExt (← getEnv) g).isSome then
      throwError "logic: {g} is already lifted"
  -- 1. The lifted inductive types.
  let mut decls : Array (TSyntax `command) := #[]
  let mut infos : Array (Name × Array (Name × Name × Nat) × Array Name) := #[]
  for g in group do
    let gv ← liftTermElabM <| getConstInfoInduct g
    let pnames ← liftTermElabM <| typeParams gv
    let lifted := liftedTypeName g
    let selfT : Term ← if pnames.isEmpty then pure (← `($(rootIdent lifted)))
      else `($(rootIdent lifted) $(pnames.map (fun p => (⟨(mkIdent p).raw⟩ : Term)))*)
    let mut ctors : Array (TSyntax ``Parser.Command.ctor) := #[]
    let mut cinfo : Array (Name × Name × Nat) := #[]
    for c in gv.ctors do
      let short := c.replacePrefix g .anonymous
      if Shape.extraNames.contains short then
        throwError "logic: constructor {c} clashes with an extra constructor of the lifted type"
      let (fields, n) ← liftTermElabM <| ctorFields group gv c
      let binders ← fields.mapM fun (fn, ft) =>
        `(Parser.Term.bracketedBinderF| ($(mkIdent fn) : $ft))
      ctors := ctors.push (← `(Parser.Command.ctor| | $(mkIdent short):ident $binders:bracketedBinder*))
      cinfo := cinfo.push (c, lifted ++ short, n)
    ctors := ctors ++ (← Shape.extraCtors selfT)
    let pbs ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| ($(mkIdent p) : Type))
    decls := decls.push (← `(command| inductive $(rootIdent lifted) $pbs:bracketedBinder* : Type where
      $ctors:ctor*))
    infos := infos.push (g, cinfo, pnames)
  let indCmd : Syntax := if decls.size == 1 then decls[0]!
    else mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode (decls.map (·.raw)), mkAtom "end"]
  elabCommand indCmd
  -- Record the types before generating the functions that use them.
  for (g, cinfo, pnames) in infos do
    let lifted := liftedTypeName g
    modifyEnv fun env => liftedTypeExt.addEntry env (g, {
      orig := g, lifted, ctors := cinfo.map fun (c, lc, _) => (c, lc), numParams := pnames.size
      narrow := lifted ++ `narrow, embed := lifted ++ `embed })
  -- 2. Instances, `narrow` and the inspection helpers.
  let mut generated : Array Name := #[]
  for (g, cinfo, pnames) in infos do
    let lifted := liftedTypeName g
    let selfT : Term ← if pnames.isEmpty then pure (← `($(mkCIdent lifted)))
      else `($(mkCIdent lifted) $(pnames.map (fun p => (⟨(mkIdent p).raw⟩ : Term)))*)
    let implicits ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| {$(mkIdent p) : Type})
    let instName := rootIdent (lifted ++ `instNonDet)
    elabCommand (← `(command| instance $instName:ident $implicits:bracketedBinder* :
      Exp.NonDet $selfT := $(← Shape.nonDetValue lifted)))
    generated := generated.push (lifted ++ `instNonDet)
  -- Narrowing needs the instances of the whole group (mutual types).
  for (g, cinfo, pnames) in infos do
    let lifted := liftedTypeName g
    let selfT : Term ← if pnames.isEmpty then pure (← `($(mkCIdent lifted)))
      else `($(mkCIdent lifted) $(pnames.map (fun p => (⟨(mkIdent p).raw⟩ : Term)))*)
    let implicits ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| {$(mkIdent p) : Type})
    let insts ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| [Exp.NonDet $(mkIdent p)])
    -- narrow: one branch per constructor; branch k builds constructor k with argument holes.
    let i : Ident ← `(i)
    let k : Ident ← `(k)
    let j : Ident ← `(j)
    let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for h : idx in [:cinfo.size] do
      let (_, lc, n) := cinfo[idx]
      let holes ← (List.range n).toArray.mapM fun t =>
        `(Exp.NonDet.hole (Exp.ID.child $(quote t) $i))
      let built : Term ← if holes.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $holes*)
      alts := alts.push (← `(Parser.Term.matchAltExpr| | $(quote idx):num => $k $built))
    alts := alts.push (← `(Parser.Term.matchAltExpr| | _ => Exp.NonDet.fail))
    let arityTerms : Array Term := cinfo.map fun (_, _, n) => quote n
    let arities ← `([$arityTerms,*])
    let β : Ident ← `(β)
    elabCommand (← `(command|
      def $(rootIdent (lifted ++ `narrow)):ident $implicits:bracketedBinder* $insts:bracketedBinder*
          {$β : Type} [Exp.NonDet $β] ($i : Exp.ID) ($k : $selfT → $β) : $β :=
        Exp.NonDet.choice $i $arities fun $j => match $j:ident with $alts:matchAlt*))
    generated := generated.push (lifted ++ `narrow)
    let x : Ident ← `(x)
    elabCommand (← `(command|
      def $(rootIdent (lifted ++ `choice?)):ident $implicits:bracketedBinder* ($x : $selfT) :
          Option (Exp.ID × List Nat) :=
        match $x:ident with
        | $(mkCIdent (lifted ++ `choice)) i ars _ => some (i, ars)
        | _ => none))
    elabCommand (← `(command|
      def $(rootIdent (lifted ++ `branch)):ident $implicits:bracketedBinder* ($x : $selfT) ($j : Nat) :
          $selfT :=
        match $x:ident with
        | $(mkCIdent (lifted ++ `choice)) _ _ alts => alts $j
        | y => y))
    generated := generated.push (lifted ++ `choice?) |>.push (lifted ++ `branch)
  -- 3. Embeddings, after all types of the group are recorded.
  for (g, _, _) in infos do
    let e ← liftTermElabM <| mkEmbed g
    generated := generated.push e
  recordGenerated generated

/-- `attribute [logic] T` for inductive types `T`: generates their lifted types. This
interceptor serves files that import `LiftType` without `Tier`; `Tier`'s interceptor, tried
first where both are loaded, also takes functions. Any other `attribute` command falls through
unchanged. -/
@[command_elab Lean.Parser.Command.attribute] def elabLogicTypeAttr : CommandElab := fun stx => do
  let some rigid ← logicAttrOf? stx[2].getSepArgs | throwUnsupportedSyntax
  let env ← getEnv
  let mut types : Array Name := #[]
  for id in stx[4].getArgs do
    let t? ← try some <$> liftTermElabM (realizeGlobalConstNoOverloadWithInfo id)
      catch _ => pure none
    let some t := t? | throwUnsupportedSyntax
    unless (env.find? t matches some (.inductInfo _)) do throwUnsupportedSyntax
    types := types.push t
  if rigid then throwErrorAt stx[2] "logic: `rigid` applies to functions, not types"
  for t in types do liftTypeGroup t

end Exp.Meta
