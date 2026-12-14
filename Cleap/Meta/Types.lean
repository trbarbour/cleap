import Cleap.Prelude
import Cleap.Meta.Ext
import Cleap.Meta.Shape

/-!
# Cleap.Meta.Types: `deriving Lifted` (D2; TASK-3y Y2, "Types")

Metaprogram module (exempt from the text check by name).

`deriving Lifted` on an `inductive` or `structure`, and `deriving instance Lifted for T₁, T₂`,
generate for `T` and every type in its mutual group:

* `T.L`: the original constructors with lifted fields, plus the extra constructors of
  `Shape.extraCtors`. Parameters become `(α : Type)`; a parameter stands for the lifted element
  type. A nested occurrence such as `List Tree` becomes `List.L Tree.L`.
* `instance : KicsLean.NonDet (T.L α…)`, which needs nothing of `α`.
* `T.L.narrow : [NonDet α]… → (i : ID) → (T.L α… → β) → β`: one branch per constructor, with
  the arities, each building argument holes `hole (ID.arg t i)` (D11). It agrees with the
  hand-written `KicsLean.*.L.narrow` (REPORT-3y, recommendations).
* `T.L.embed : (α → α')… → T α… → T.L α'…`, **structural and computable**: a mutual group with
  one function per type of the group and one per nested occurrence (`List Tree`), as
  REPORT-3x section 5 recommends. It replaces the experiments' recursor-based `embed`.
* `instance : Cleap.Lifted (T α…) (T.L α'…)` from `embed`.
* `T.L.choice?` and `T.L.branch`, small inspection functions for the tests.

Restrictions (rejected with a message, small and reversible): parameters must be types and are
lifted at `Type`; no indices (D26); no function-typed or dependent fields; constructor names
must not clash with the extra constructors; every field type must already be lifted or in the
group.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- The lifted name of a type: `T ↦ T.L`. -/
def liftedTypeName (t : Name) : Name := t ++ `L

/-- An identifier for the absolute name `n`. Generated commands are elaborated at the root
namespace with no open declarations (`atRoot`), so the plain name is absolute: `_root_.T.L`
can't be used, since Lean doesn't resolve it to the type being declared (REPORT-3x). -/
def rootIdent (n : Name) : Ident := mkIdent n

/-- Runs `x` at the root namespace with no open declarations. -/
def atRoot {α : Type} (x : CommandElabM α) : CommandElabM α :=
  withScope (fun sc => { sc with currNamespace := .anonymous, openDecls := [] }) x

/-- A user-facing binder name: macro scopes erased, inaccessible names replaced. -/
def cleanName (n : Name) (fallback : String) (k : Nat) : Name :=
  let n := n.eraseMacroScopes
  if n.isAnonymous || n.hasNum || n.toString.any (· == '✝') then
    Name.mkSimple s!"{fallback}{k}"
  else n

/-- Lifts a type, given as an expression over the parameters `ps` (fvar ↦ binder ident), to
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
        | none => throwError "logic: type `{c}` has no lifted type yet (use `deriving instance Lifted for {c}`)"
    let args ← t.getAppArgs.mapM (liftTypeSyntax group ps)
    if args.isEmpty then return lifted
    `($lifted $args*)
  | _ =>
    if t.isArrow then
      throwError "logic: function-typed fields are not supported: {t}"
    throwError "logic: cannot lift the type {t}"

/-- An original type as syntax, over the parameters `ps`. -/
partial def origTypeSyntax (ps : Array (Expr × Ident)) (t : Expr) : MetaM Term := do
  let t ← instantiateMVars t
  if let some (_, id) := ps.find? (·.1 == t) then return id
  match t.getAppFn with
  | .const c _ =>
    let args ← t.getAppArgs.mapM (origTypeSyntax ps)
    if args.isEmpty then return mkCIdent c
    `($(mkCIdent c) $args*)
  | _ => throwError "logic: cannot write the type {t}"

/-- The fields of one constructor: names and types (over the parameters `xs`). -/
def ctorFieldTypes (iv : InductiveVal) (ctor : Name) (params : Array Expr) :
    MetaM (Array (Name × Expr)) := do
  let ci ← getConstInfoCtor ctor
  let ty ← instantiateForall ci.type params
  forallTelescopeReducing ty fun fields _ => do
    let mut out := #[]
    for h : k in [:fields.size] do
      let f := fields[k]
      let fty ← inferType f
      if fty.hasAnyFVar (fun v => fields.any (·.fvarId! == v)) then
        throwError "logic: dependent field in `{ctor}` is not supported"
      out := out.push (cleanName (← f.fvarId!.getUserName) "a" k, fty)
    let _ := iv
    return out

/-- Checks that every parameter is a type, and returns the parameter names. -/
def typeParams (iv : InductiveVal) : MetaM (Array Name) := do
  forallTelescopeReducing iv.type fun xs _ => do
    unless iv.numIndices == 0 do
      throwError "logic: indexed families are not supported here (D26)"
    xs[:iv.numParams].toArray.mapIdxM fun k p => do
      unless (← inferType p).isSort do
        throwError "logic: parameter {p} of {iv.name} is not a type"
      return cleanName (← p.fvarId!.getUserName) "α" k

/-! ## The structural embedding

`embed` is generated as syntax and elaborated by Lean, so it is compiled by structural
recursion like any user function. Its units: one per type of the group (`T.L.embed`), and one
per nested occurrence of a group type inside another type (`List Tree`), numbered
`T.L.embed_n1`, … All units take the same leading parameters `{α…} {α'…} (e_α : α → α')…`. -/

/-- One unit of the embedding group. -/
structure EmbedUnit where
  /-- The generated function. -/
  name : Name
  /-- The original type it embeds, over the parameter fvars. -/
  ty : Expr
  deriving Inhabited

/-- State of the embedding generator: the units found so far. -/
structure EmbedState where
  units : Array EmbedUnit := #[]
  counter : Nat := 0

/-- Whether `t` mentions a type of the group. -/
def mentionsGroup (group : List Name) (t : Expr) : Bool :=
  (t.find? fun e => match e with
    | .const c _ => group.contains c
    | _ => false).isSome

/-- The embedding of a value of type `t` as a function term, registering nested units. `base`
names the group's first type, under which nested units are named. -/
partial def embedFun (group : List Name) (base : Name) (ps : Array (Expr × Ident × Ident))
    (callArgs : Array Term) (t : Expr) : StateRefT EmbedState MetaM Term := do
  let t ← instantiateMVars t
  if let some (_, _, e) := ps.find? (·.1 == t) then return e
  -- A unit already registered for exactly this type.
  if let some u := (← get).units.find? (·.ty == t) then
    return ← `($(rootIdent u.name) $callArgs*)
  match t.getAppFn with
  | .const c _ =>
    let args := t.getAppArgs
    if group.contains c then
      -- A type of the group applied to other arguments than its parameters: a nested unit.
      pure ()
    else if !mentionsGroup group t then
      let some info := findIn liftedTypeExt (← getEnv) c
        | throwError "logic: type `{c}` has no lifted type yet (use `deriving instance Lifted for {c}`)"
      let es ← args.mapM (embedFun group base ps callArgs)
      if es.isEmpty then return mkCIdent info.embed
      return ← `($(mkCIdent info.embed) $es*)
    -- Nested occurrence: a new unit, defined below by matching on `c`'s constructors.
    let k := (← get).counter + 1
    let name := liftedTypeName base ++ Name.mkSimple s!"embed_n{k}"
    modify fun s => { s with units := s.units.push { name, ty := t }, counter := k }
    `($(rootIdent name) $callArgs*)
  | _ => throwError "logic: cannot embed the type {t}"

/-- The lifted constructor of `ctor`, for a type of the group or a type lifted earlier. -/
def liftedCtorName (group : List Name) (ctor : Name) : MetaM Name := do
  let cv ← getConstInfoCtor ctor
  if group.contains cv.induct then
    return liftedTypeName cv.induct ++ ctor.replacePrefix cv.induct .anonymous
  let some info := findIn liftedTypeExt (← getEnv) cv.induct
    | throwError "logic: type `{cv.induct}` has no lifted type yet"
  let some (_, l) := info.ctors.find? (·.1 == ctor) | throwError "logic: no lifted {ctor}"
  return l

/-- The definitions of the embedding group of `group`, as one `mutual` block. -/
def embedCommands (group : List Name) : TermElabM (Array (TSyntax `command) × Array Name) := do
  let iv ← getConstInfoInduct group[0]!
  let pnames ← typeParams iv
  -- Parameters as fvars (Type), shared by all units.
  let decls := pnames.map fun n => (n, BinderInfo.implicit, fun (_ : Array Expr) => pure (mkSort levelOne))
  withLocalDecls decls fun αs => do
    let ps : Array (Expr × Ident × Ident) := (αs.zip pnames).map fun (a, n) =>
      (a, mkIdent n, mkIdent (Name.mkSimple s!"e_{n}"))
    let callArgs : Array Term := ps.map fun (_, _, e) => ⟨e.raw⟩
    let pIds : Array (Expr × Ident) := ps.map fun (a, n, _) => (a, n)
    let lIds : Array (Expr × Ident) := ps.map fun (a, n, _) => (a, mkIdent (n.getId.appendAfter "'"))
    let initUnits ← group.toArray.mapM fun g => do
      return ({ name := liftedTypeName g ++ `embed, ty := mkAppN (mkConst g [levelZero]) αs } : EmbedUnit)
    -- Level parameters: lifted at `Type`, so universe levels are set to zero.
    let initUnits ← initUnits.mapM fun u => do
      let gv ← getConstInfoInduct u.ty.getAppFn.constName!
      let lv := gv.levelParams.map fun _ => levelZero
      return { u with ty := mkAppN (mkConst gv.name lv) αs }
    let run : StateRefT EmbedState MetaM (Array (TSyntax `command) × Array Name) := do
      modify fun s => { s with units := initUnits }
      let mut out := #[]
      let mut names := #[]
      let mut i := 0
      repeat
        let some u := (← get).units[i]? | break
        names := names.push u.name
        i := i + 1
        let c := u.ty.getAppFn.constName!
        let cv ← getConstInfoInduct c
        let tyArgs := u.ty.getAppArgs
        let x : Ident := mkIdent `x
        let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
        for ctor in cv.ctors do
          let fields ← ctorFieldTypes cv ctor tyArgs[:cv.numParams]
          let fids : Array Ident := (List.range fields.size).toArray.map fun k => mkIdent (Name.mkSimple s!"f{k}")
          let mut vals : Array Term := #[]
          for (fid, (_, fty)) in fids.zip fields do
            let e ← embedFun group group[0]! ps callArgs fty
            vals := vals.push (← `($e $fid))
          let holes : Array Term ← tyArgs[:cv.numParams].toArray.mapM fun _ => `(_)
          let fts : Array Term := fids.map (⟨·.raw⟩)
          let pat : Term ← `(@$(mkCIdent ctor):ident $(holes ++ fts)*)
          let lc ← liftedCtorName group ctor
          let rhs : Term ← if vals.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $vals*)
          alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat => $rhs))
        let dom ← origTypeSyntax pIds u.ty
        let cod ← liftTypeSyntax group lIds u.ty
        let implicits ← (pIds ++ lIds).mapM fun (_, n) => `(Parser.Term.bracketedBinderF| {$n : Type})
        let eBinders ← ps.mapM fun (_, n, e) => do
          let n' := mkIdent (n.getId.appendAfter "'")
          `(Parser.Term.bracketedBinderF| ($e : $n → $n'))
        out := out.push (← `(command|
          def $(rootIdent u.name):ident $implicits:bracketedBinder* $eBinders:bracketedBinder*
              ($x : $dom) : $cod := match $x:ident with $alts:matchAlt*))
      return (out, names)
    let (r, _) ← (run.run {})
    return r

/-! ## The generator -/

/-- Generates the lifted types of `t`'s mutual group (see the module doc), at the root
namespace. -/
def liftTypeGroup (t : Name) : CommandElabM Unit := atRoot do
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
      let fields ← liftTermElabM <| forallTelescopeReducing gv.type fun xs _ => do
        let params := xs[:gv.numParams].toArray
        let ps ← params.mapIdxM fun k p => do
          return (p, mkIdent (cleanName (← p.fvarId!.getUserName) "α" k))
        let fs ← ctorFieldTypes gv c params
        fs.mapM fun (n, ty) => return (n, ← liftTypeSyntax group ps ty)
      let binders ← fields.mapM fun (fn, ft) =>
        `(Parser.Term.bracketedBinderF| ($(mkIdent fn) : $ft))
      ctors := ctors.push (← `(Parser.Command.ctor| | $(mkIdent short):ident $binders:bracketedBinder*))
      cinfo := cinfo.push (c, lifted ++ short, fields.size)
    ctors := ctors ++ (← Shape.extraCtors selfT)
    let pbs ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| ($(mkIdent p) : Type))
    decls := decls.push (← `(command| inductive $(rootIdent lifted) $pbs:bracketedBinder* : Type where
      $ctors:ctor*))
    infos := infos.push (g, cinfo, pnames)
  let indCmd : Syntax := if decls.size == 1 then decls[0]!
    else mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode (decls.map (·.raw)), mkAtom "end"]
  elabCommand indCmd
  if (← MonadLog.hasErrors) then return
  -- Record the types before generating the functions that use them.
  for (g, cinfo, pnames) in infos do
    let lifted := liftedTypeName g
    modifyEnv fun env => liftedTypeExt.addEntry env (g, {
      orig := g, lifted, ctors := cinfo.map fun (c, lc, _) => (c, lc), numParams := pnames.size
      narrow := lifted ++ `narrow, embed := lifted ++ `embed })
  -- 2. Instances, `narrow` and the inspection helpers.
  let mut generated : Array Name := #[]
  for (g, _, pnames) in infos do
    let lifted := liftedTypeName g
    let selfT : Term ← if pnames.isEmpty then pure (← `($(mkCIdent lifted)))
      else `($(mkCIdent lifted) $(pnames.map (fun p => (⟨(mkIdent p).raw⟩ : Term)))*)
    let implicits ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| {$(mkIdent p) : Type})
    let instName := rootIdent (lifted ++ `instNonDet)
    elabCommand (← `(command| instance $instName:ident $implicits:bracketedBinder* :
      KicsLean.NonDet $selfT := $(← Shape.nonDetValue lifted)))
    generated := generated.push (lifted ++ `instNonDet)
  for (g, cinfo, pnames) in infos do
    let lifted := liftedTypeName g
    let selfT : Term ← if pnames.isEmpty then pure (← `($(mkCIdent lifted)))
      else `($(mkCIdent lifted) $(pnames.map (fun p => (⟨(mkIdent p).raw⟩ : Term)))*)
    let implicits ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| {$(mkIdent p) : Type})
    let insts ← pnames.mapM fun p => `(Parser.Term.bracketedBinderF| [KicsLean.NonDet $(mkIdent p)])
    -- narrow: one branch per constructor; branch k builds constructor k with argument holes.
    let i : Ident ← `(i)
    let k : Ident ← `(k)
    let j : Ident ← `(j)
    let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for h : idx in [:cinfo.size] do
      let (_, lc, n) := cinfo[idx]
      let holes ← (List.range n).toArray.mapM fun t =>
        `(KicsLean.NonDet.hole (KicsLean.ID.child $(quote t) $i))
      let built : Term ← if holes.isEmpty then `($(mkCIdent lc)) else `($(mkCIdent lc) $holes*)
      alts := alts.push (← `(Parser.Term.matchAltExpr| | $(quote idx):num => $k $built))
    alts := alts.push (← `(Parser.Term.matchAltExpr| | _ => KicsLean.NonDet.fail))
    let arityTerms : Array Term := cinfo.map fun (_, _, n) => quote n
    let arities ← `([$arityTerms,*])
    let β : Ident ← `(β)
    elabCommand (← `(command|
      def $(rootIdent (lifted ++ `narrow)):ident $implicits:bracketedBinder* $insts:bracketedBinder*
          {$β : Type} [KicsLean.NonDet $β] ($i : KicsLean.ID) ($k : $selfT → $β) : $β :=
        KicsLean.NonDet.choice $i $arities fun $j => match $j:ident with $alts:matchAlt*))
    generated := generated.push (lifted ++ `narrow)
    let x : Ident ← `(x)
    elabCommand (← `(command|
      def $(rootIdent (lifted ++ `choice?)):ident $implicits:bracketedBinder* ($x : $selfT) :
          Option (KicsLean.ID × List Nat) :=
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
  -- 3. The structural embedding and the `Lifted` instances.
  let (embeds, embedNames) ← liftTermElabM <| embedCommands group
  elabCommand (if h : embeds.size = 1 then embeds[0].raw
    else mkNode ``Parser.Command.mutual #[mkAtom "mutual", mkNullNode (embeds.map (·.raw)), mkAtom "end"])
  generated := generated ++ embedNames
  for (g, _, pnames) in infos do
    let lifted := liftedTypeName g
    let ps := pnames.map mkIdent
    let ps' := pnames.map fun p => mkIdent (p.appendAfter "'")
    let implicits ← (ps ++ ps').mapM fun p => `(Parser.Term.bracketedBinderF| {$p : Type})
    let insts ← (ps.zip ps').mapM fun (p, p') => `(Parser.Term.bracketedBinderF| [Cleap.Lifted $p $p'])
    let origT : Term ← if ps.isEmpty then `($(mkCIdent g)) else `($(mkCIdent g) $(ps.map (⟨·.raw⟩))*)
    let liftT : Term ← if ps.isEmpty then `($(mkCIdent lifted)) else `($(mkCIdent lifted) $(ps'.map (⟨·.raw⟩))*)
    let embs : Array Term ← ps.mapM fun _ => `(Cleap.Lifted.embed)
    let body : Term ← if embs.isEmpty then `($(mkCIdent (lifted ++ `embed))) else `($(mkCIdent (lifted ++ `embed)) $embs*)
    elabCommand (← `(command| instance $(rootIdent (lifted ++ `instLifted)):ident $implicits:bracketedBinder*
      $insts:bracketedBinder* : Cleap.Lifted $origT $liftT := ⟨$body⟩))
  recordGenerated generated

/-- The deriving handler of `Lifted`: generates the lifted types of each named type's mutual
group, once per group. -/
def derivingLifted (types : Array Name) : CommandElabM Bool := do
  let mut done : NameSet := {}
  for t in types do
    unless (← getEnv).find? t matches some (.inductInfo _) do
      throwError "logic: `deriving Lifted` needs an inductive type or structure; `{t}` is not one"
    if done.contains t then continue
    let iv ← liftTermElabM <| getConstInfoInduct t
    liftTypeGroup t
    done := iv.all.foldl (·.insert ·) done
  return true

initialize registerDerivingHandler ``Cleap.Lifted derivingLifted

end Cleap.Meta

-- `deriving Lifted` names the class `Cleap.Lifted` without opening `Cleap`.
export Cleap (Lifted)
