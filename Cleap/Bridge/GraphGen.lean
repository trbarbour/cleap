import Cleap.Meta.PairGen
import Cleap.Bridge.Graph
import Cleap.Bridge.GraphPair
import Cleap.Meta.PairEnvEmit

/-!
# Cleap.Bridge.GraphGen: the generated graph of one query, in three requests (steps G1.3, G2, G3)

Metaprogram module. doc/TASK-G1.md G1.3, Y1; doc/TASK-G2.md G2.2–G2.4 (A4–A9, B1–B3);
doc/TASK-G3.md G3.1–G3.5 (S1–S10). For a number query `q` whose source term begins with unknowns
`let x := free; …`, some of which are named public, three requests (A6 of G2):

* **`#logic_graph q public x y …`: the selection, the graph and its typing.** Each name is a binder
  name of the query's definition, one of its leading unknowns (position decides nothing; a name
  that is not a leading unknown, or that two of them carry, is refused). The public binders are
  taken in **source order** (S5), whatever the order of the names. Emits:
  - `q.pubs : NumSel`, the selection as data (S1): per public binder, its gap and its root;
  - `q.sel : Sel := NumSel.sel q.pubs`, the positions and types `OpenAt` is indexed by;
  - `q.body`, the open term, and `q.opened : OpenAt q.sel (source% q) q.body`, checked by the
    kernel (S2: no later request reads anything off this proof);
  - `q.graph := queryN q.pubs q.body`; `q.pubsTyped` and `q.pubsNodup`, by `decide`;
  - at one input also G2's `q.pub` and `q.pubTyped`.

  **The roots come from allocation data** (S8): the site the lifter allocated to each leading
  unknown is read from the lifted program `q.L` (`have x := NonDet.hole (Supply.idAt k s)`), so
  the root is `[k]`, whether or not the program reads the unknown; where the translation fixed a
  root, the two must agree. The command prints, per public binder, its source name, position and
  root (S3), the private witnesses, and which part of the name-to-position mapping is the
  elaborator's (S4).
* **`#logic_graph_sound q`: soundness, needing no schedule fact.** Emits `q.sndAt`, the soundness
  half at the public environment, built by the pairing's emitter on the open term; `q.snd`, the
  closed half, *derived* from it (`snd_of_openN`) unless the closed route already emitted one;
  `q.graphSound`; `q.soundAt`, the user's soundness over input numerals (at several inputs over
  the named environment, S5).
* **`#logic_graph_covers q [at sch]`: coverage, at a schedule** (the query's stated one by
  default). Needs the schedule's resource growth. With the solver's progress along a leaf it uses
  that; without it, it uses `q.noAtom` (S9: the program posts no atom at any fuel, so the
  solver is never asked), proving it here when the reader classifies the program as binding;
  otherwise it refuses by name, leaving the first two requests' results in place. Emits `q.cmpAt`
  (shared across schedules), `q.cmpF` derived from it (`cmpF_of_openN`) unless already there,
  and `q.graphCovers`, `q.coversAt`, named `q.graphCovers_at.<sch>`, `q.coversAt_at.<sch>` at
  another schedule.

The pairing's emitters run once per half, on the hoisted term `let x := free; let y := free; …;
q.body` (the public binders first, in source order) with the translation's roots moved to its
positions. The closed-only route (`#logic_pairing`) stays for every query without a graph, and
for an opening outside this fragment (S10).
-/

namespace Cleap.Bridge.GraphGen

open Lean Meta Elab
open Cleap.Meta.PairGen

/-- The three commands, recorded as the origins of what they emit. -/
def graphCmd : Name := .mkSimple "#logic_graph"
def soundCmd : Name := .mkSimple "#logic_graph_sound"
def coversCmd : Name := .mkSimple "#logic_graph_covers"

/-- A refusal of one of the three commands. -/
def refuseG {α : Type} (cmd : Name) (msg : MessageData) : MetaM α :=
  throwError m!"{cmd}: {msg}"

/-- The names `#logic_graph q` emits, for `k` public binders. -/
def graphNames (q : Name) (k : Nat) : List Name :=
  ([`pubs, `sel, `body, `opened, `graph, `pubsTyped, `pubsNodup] ++
    (if k == 1 then [`pub, `pubTyped] else [])).map (q ++ ·)

/-- The names every graph query has (checked by the later requests). -/
def baseGraphNames (q : Name) : List Name :=
  [`pubs, `sel, `body, `opened, `graph, `pubsTyped, `pubsNodup].map (q ++ ·)

/-- Adds a generated definition and records it. -/
def addGenDef (cmd n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then refuseG cmd m!"internal: `{n}` is not fully determined"
  addDecl (Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe })
  Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.recordDeclOrigin n cmd

/-- Adds a generated theorem and records its origin. -/
def addGenThm (cmd n : Name) (ty val : Expr) : MetaM Unit := do
  addGenTheorem n ty val
  Cleap.Meta.recordDeclOrigin n cmd

/-- Elaborates `stmt` and `val`, checks one against the other, and adds a generated theorem. -/
def addGenClaim (cmd name : Name) (stmt val : Term) : TermElabM Unit := do
  let ty ← Term.withoutErrToSorry do
    let t ← Term.elabType stmt
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Term.withoutErrToSorry do
    let v ← Term.elabTermEnsuringType val ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  if ty.hasMVar || v.hasMVar || ty.hasSyntheticSorry || v.hasSyntheticSorry then
    refuseG cmd m!"internal: `{name}` is not fully determined"
  addGenThm cmd name ty v

/-! ## G3.1: the selection by names (S1, S3, S4, S5) -/

/-- The binder names of the leading unknowns of the query's definition, outermost first (its
skeleton, as the reader reads it: `let x : T := free` binders before anything else). -/
def leadingUnknowns (q : Name) : MetaM (Array Name) := do
  let skel := `LogicSkel ++ q
  let some ci := (← getEnv).find? skel
    | throwError "`{q}` has no skeleton `{skel}` (is it a `@[logic]` definition?)"
  let some v := ci.value? | throwError "`{skel}` has no value"
  let mut v := v
  let mut out := #[]
  repeat
    match v with
    | .letE n _ val b _ =>
      if val.getAppFn.isConstOf ``Logic.free then
        out := out.push n
        v := b
      else break
    | _ => break
  return out

/-- One public binder, as the first request resolves it: its source name, its position among the
leading unknowns, and its root. -/
structure PubBinder where
  name : Name
  pos : Nat
  root : List Nat

/-- The positions of the named public binders among the leading unknowns, in source order (S5).
A name is matched against the skeleton's binder names with macro scopes erased. -/
def publicPositions (q : Name) (xs : Array Name) : MetaM (List (Name × Nat)) := do
  let names ← leadingUnknowns q
  let erased := names.toList.map (·.eraseMacroScopes)
  let mut out : List (Name × Nat) := []
  for x in xs do
    if (xs.toList.filter (· == x)).length > 1 then
      refuseG graphCmd m!"`{x}` is named twice as public"
    match erased.idxOf? x with
    | none =>
      refuseG graphCmd m!"`{x}` is not a leading unknown of `{q}` (a binder `let {x} := free` \
        before anything else); its leading unknowns are {erased}"
    | some i =>
      if (erased.filter (· == x)).length > 1 then
        refuseG graphCmd m!"two leading unknowns of `{q}` are named `{x}`: the name does not \
          determine the public binder"
      out := out ++ [(x, i)]
  return out.mergeSort (fun a b => a.2 ≤ b.2)

/-- **The root of the `j`-th leading unknown, from allocation data** (S8): the site the lifter
allocated to it in `q.L` (`have x := NonDet.hole (Supply.idAt k s)`) gives the root `[k]`. The
binder's name in the lifted program must be the skeleton's. -/
def allocRoot (q : Name) (j : Nat) (x : Name) (cmd : Name := graphCmd) : MetaM (List Nat) := do
  let L := q ++ `L
  let some v := (← getConstInfo L).value? | refuseG cmd m!"internal: `{L}` has no value"
  -- `fun lvl s => …`
  let mut e := v
  for _ in [0:2] do
    match e with
    | .lam _ _ b _ => e := b
    | _ => refuseG cmd m!"`{L}` does not take a level and a supply: no allocation data"
  let mut i := 0
  repeat
    let (n, val, b) ← match e with
      | .letE n _ val b _ => pure (n, val, b)
      | _ =>
        if e.isAppOfArity ``letFun 4 then
          match e.appArg! with
          | .lam n _ b _ => pure (n, e.appFn!.appArg!, b)
          | _ => refuseG cmd m!"`{L}`: leading unknown {j} has no allocation in the lifted program"
        else refuseG cmd m!"`{L}`: leading unknown {j} has no allocation in the lifted program"
    if i == j then
      unless n.eraseMacroScopes == x do
        refuseG cmd m!"`{L}`: the allocation of leading unknown {j} binds `{n}`, not `{x}`"
      unless val.isAppOf ``KicsLean.NonDet.hole do
        refuseG cmd m!"`{L}`: leading unknown {j} (`{x}`) is not allocated as a hole:{indentExpr val}"
      let idE := val.appArg!
      unless idE.isAppOfArity ``Cleap.Supply.idAt 2 do
        refuseG cmd m!"`{L}`: leading unknown {j} (`{x}`) has no site:{indentExpr idE}"
      let some k ← evalNat idE.appFn!.appArg!
        | refuseG cmd m!"`{L}`: the site of leading unknown {j} is not a literal"
      return [k]
    i := i + 1
    e := b
  refuseG cmd m!"internal: unreachable"

/-- The open term of the selection whose positions are `pos` (sorted), counting leading unknowns
from `k`, and the proof of `OpenAt`. Structural in `fuel`, a bound on the leading binders still to
cross (the last public position plus one suffices). -/
def openSel : (fuel : Nat) → (e : Expr) → (pos : List Nat) → (k : Nat) → MetaM (Expr × Expr)
  | _, e, [], _ => return (e, ← mkAppM ``Cleap.Bridge.Graph.OpenAt.done #[e])
  | 0, _, _ :: _, _ => refuseG graphCmd m!"internal: the selection reaches past its bound"
  | fuel + 1, e, p :: rest, k => do
    let (c, args) ← viewTm e
    unless c == ``Cleap.Source.Tm.let_ do
      refuseG graphCmd m!"internal: the source term has fewer leading unknowns than its definition"
    let (c₁, _) ← viewTm args[3]!
    unless c₁ == ``Cleap.Source.Tm.free do
      refuseG graphCmd m!"internal: a leading binder of the source term is not an unknown"
    let b := args[4]!
    if p == k then
      unless (← whnf args[2]!).isConstOf ``Cleap.Source.Ty.nat do
        refuseG graphCmd m!"a public binder of type{indentExpr args[2]!}\nis outside the fragment \
          of step G3 (number inputs); the closed route stays for it (S10)"
      let (_, pf') ← openSel fuel b rest (k + 1)
      let pf ← mkAppM ``Cleap.Bridge.Graph.OpenAt.pub #[pf']
      return ((← whnf (← inferType pf)).appArg!, pf)
    else
      let (_, pf') ← openSel fuel b (p :: rest) (k + 1)
      let pf ← mkAppM ``Cleap.Bridge.Graph.OpenAt.priv #[pf']
      return ((← whnf (← inferType pf)).appArg!, pf)

/-- The path, innermost position first, of the `j`-th leading unknown. -/
def unknownPath (j : Nat) : Path := 0 :: List.replicate j 1

/-- Where the hoisted term `let x₁ := free; …; let xₘ := free; q.body` puts the `j`-th leading
unknown of the source: the public ones first, in source order, then the private ones in front of
the last public one, in order; every later position stays. -/
def hoistedPos (pos : List Nat) (j : Nat) : Nat :=
  match pos.idxOf? j with
  | some i => i
  | none =>
    match pos.getLast? with
    | some last => if j < last then pos.length + ((List.range j).filter (· ∉ pos)).length else j
    | none => j

/-- The roots of the hoisted term, from the translation's, with the public roots set from
allocation data. -/
def hoistRoots (roots : Roots) (pubs : List PubBinder) : MetaM Roots := do
  let pos := pubs.map (·.pos)
  let last := (pos.getLast?).getD 0
  let mut out : Roots := {}
  for (k, v) in roots.toList do
    let k' := match (List.range (last + 1)).find? (fun j => k == unknownPath j) with
      | some j => unknownPath (hoistedPos pos j)
      | none => k
    out := out.insert k' v
  for (pb, i) in pubs.zipIdx do
    out := out.insert (unknownPath i) (toExpr pb.root)
  return out

/-! ## The first request: the selection, the graph and its typing -/

/-- The `NumSel` literal of the public binders. -/
def pubsExpr (pubs : List PubBinder) : MetaM Expr := do
  let mut prev : Int := -1
  let mut items : List Expr := []
  for pb in pubs do
    let gap := (pb.pos : Int) - prev - 1
    prev := pb.pos
    items := items ++ [mkApp3 (mkConst ``Cleap.Bridge.Graph.NumPub.mk) (mkNatLit gap.toNat)
      (toExpr pb.root) (mkStrLit pb.name.eraseMacroScopes.toString)]
  mkListLit (mkConst ``Cleap.Bridge.Graph.NumPub) items

/-- **`#logic_graph q public x y …`.** -/
def runGraph (q : Name) (xs : Array Name) : TermElabM MessageData := do
  for n in graphNames q xs.size do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let named ← publicPositions q xs
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  let gen : Gen := { src, roots := target.roots, log := ← IO.mkRef #[] }
  -- S8: each root from allocation data; the translation's, where it fixed one, must agree.
  let mut pubs : List PubBinder := []
  let mut unread : List Name := []
  for (x, j) in named do
    let root ← allocRoot q j x
    let p ← instantiateMVars (← rootAt gen (unknownPath j))
    if p.hasMVar then
      unread := unread ++ [x]
    else
      unless ← withAtLeastTransparency .default <| isDefEq p (toExpr root) do
        refuseG graphCmd m!"the translation gives `{x}` the root{indentExpr p}\nbut the lifted \
          program allocated it at {root}"
    for (k, v) in target.roots.toList do
      if k != unknownPath j then
        let v ← instantiateMVars v
        if !v.hasMVar && (← withAtLeastTransparency .default <| isDefEq v (toExpr root)) then
          refuseG graphCmd m!"the root {root} of `{x}` is also the root of the allocation at \
            {toString k}"
    pubs := pubs ++ [{ name := x, pos := j, root }]
  let pos := pubs.map (·.pos)
  let (Q, pf) ← openSel ((pos.getLast?).getD 0 + 1) src pos 0
  -- The open term, in constructor form (the renamings of the private binders evaluated).
  let Qv ← withTransparency .all <| reduce Q
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctxN ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate pubs.length natTy)
  let tmTy := mkApp2 (mkConst ``Cleap.Source.Tm) ctxN natTy
  let pathTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  addGenDef graphCmd (q ++ `pubs) (mkConst ``Cleap.Bridge.Graph.NumSel) (← pubsExpr pubs)
  addGenDef graphCmd (q ++ `sel) (mkConst ``Cleap.Bridge.Graph.Sel)
    (mkApp (mkConst ``Cleap.Bridge.Graph.NumSel.sel) (mkConst (q ++ `pubs)))
  addGenDef graphCmd (q ++ `body) tmTy Qv
  let openTy ← mkAppM ``Cleap.Bridge.Graph.OpenAt #[mkConst (q ++ `sel), src, mkConst (q ++ `body)]
  addGenThm graphCmd (q ++ `opened) openTy pf
  addGenDef graphCmd (q ++ `graph)
    (← mkAppM ``KicsLean.Graph.Query #[mkApp (mkConst ``Cleap.Source.Val) natTy])
    (mkApp2 (mkConst ``Cleap.Bridge.Graph.queryN) (mkConst (q ++ `pubs)) (mkConst (q ++ `body)))
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenClaim graphCmd (q ++ `pubsTyped)
    (← `(∀ p ∈ Cleap.Bridge.Graph.NumSel.roots $(id `pubs),
      $(id `ctx) p = some (KicsLean.Site.data KicsLean.TypeCode.nat))) (← `(by decide))
  addGenClaim graphCmd (q ++ `pubsNodup)
    (← `((Cleap.Bridge.Graph.NumSel.roots $(id `pubs)).Nodup)) (← `(by decide))
  if let [pb] := pubs then
    addGenDef graphCmd (q ++ `pub) pathTy (toExpr pb.root)
    addGenClaim graphCmd (q ++ `pubTyped)
      (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data KicsLean.TypeCode.nat))) (← `(by decide))
  -- S3, S4: the report.
  let names ← leadingUnknowns q
  let lines := pubs.map fun pb =>
    let note := if unread.contains pb.name then m!" (not read by the program: an unconstrained input; root from allocation)" else m!""
    m!"\n  {pb.name}: leading unknown {pb.pos}, root {pb.root}{note}"
  let privs := (names.toList.zipIdx.filter fun (_, j) => j ∉ pos).map fun (n, j) =>
    m!"{n.eraseMacroScopes} ({j})"
  let hyg := (names.toList.filter (·.hasMacroScopes)).map (·.eraseMacroScopes)
  let hygLine := if hyg.isEmpty then m!"" else
    m!"\n  the names {hyg} are not in the source text: they were introduced by a macro, and their \
      binders are the elaborator's"
  return m!"#logic_graph {q}: {pubs.length} public binder(s), in source order (the order of the \
    public environment):{MessageData.joinSep lines ""}\n\
    private leading unknowns: {privs}\n\
    names: read off the binders of `{`LogicSkel ++ q}`, as the elaborator recorded them; positions \
    and roots are checked by the kernel (`{q ++ `opened}`, `{q ++ `pubsTyped}`){hygLine}\n\
    added: {graphNames q pubs.length}"

/-! ## The shared set-up of the second and third requests -/

/-- What the evidence requests share: the source, the shared target, the public binders (read off
the data `q.pubs`, S2), the hoisted term and its roots. -/
structure Setup where
  src : Expr
  target : Target
  pubs : List PubBinder
  hoisted : Expr
  roots : Roots
  body : Expr

/-- The public binders, read off the selection data `q.pubs` (S2: not off a proof). -/
def readPubs (q : Name) : MetaM (List PubBinder) := do
  let some v := (← getConstInfo (q ++ `pubs)).value? | throwError "internal: no selection"
  let mut e ← whnf v
  let mut out : List PubBinder := []
  let mut prev : Int := -1
  while e.isAppOfArity ``List.cons 3 do
    let item ← whnf e.appFn!.appArg!
    unless item.isAppOfArity ``Cleap.Bridge.Graph.NumPub.mk 3 do
      throwError "internal: `{q ++ `pubs}` is not a literal"
    let some gap ← evalNat item.appFn!.appFn!.appArg! | throwError "internal: a gap is not a literal"
    let .lit (.strVal nm) ← whnf item.appArg! | throwError "internal: a name is not a literal"
    let rootE ← instantiateMVars item.appFn!.appArg!
    let mut r ← whnf rootE
    let mut root : List Nat := []
    while r.isAppOfArity ``List.cons 3 do
      let some k ← evalNat r.appFn!.appArg! | throwError "internal: a root is not a literal"
      root := root ++ [k]
      r ← whnf r.appArg!
    let pos := (prev + 1 + gap).toNat
    prev := pos
    out := out ++ [{ name := nm.toName, pos, root }]
    e ← whnf e.appArg!
  return out

def setup (cmd q : Name) : MetaM Setup := do
  let missing := (baseGraphNames q).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG cmd m!"missing {missing}: run `#logic_graph {q} public x` first"
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  let pubs ← readPubs q
  -- The check against the skeleton (S3), on the data: each public binder's name is the name of the
  -- leading unknown at its position, and its root is that unknown's allocation (S8). A selection
  -- whose index moved while its name stayed is refused here (T2).
  let names := (← leadingUnknowns q).toList.map (·.eraseMacroScopes)
  for pb in pubs do
    match names[pb.pos]? with
    | none => refuseG cmd m!"the selection `{q ++ `pubs}` puts `{pb.name}` at leading unknown \
        {pb.pos}; `{q}` has {names.length} leading unknown(s) {names}"
    | some n =>
      unless n == pb.name do
        let hint : MessageData := match names.idxOf? pb.name with
          | some i => m!" (`{pb.name}` is leading unknown {i})"
          | none => m!""
        refuseG cmd m!"the selection `{q ++ `pubs}` puts `{pb.name}` at leading unknown {pb.pos}, \
          which the skeleton names `{n}`{hint}; the name and the position disagree"
      let r ← allocRoot q pb.pos pb.name cmd
      unless r == pb.root do
        refuseG cmd m!"the selection `{q ++ `pubs}` gives `{pb.name}` the root {pb.root}; its \
          allocation is {r}"
  let some body := (← getConstInfo (q ++ `body)).value? | throwError "internal: no body"
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let mut hoisted := body
  for i in (List.range pubs.length).reverse do
    let ctxI ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate i natTy)
    let free ← mkAppOptM ``Cleap.Source.Tm.free #[some ctxI, some natTy]
    hoisted ← mkAppM ``Cleap.Source.Tm.let_ #[free, hoisted]
  return { src, target, pubs, hoisted, roots := ← hoistRoots target.roots pubs, body }

/-- The bound terms of the public variables, innermost (the last in source order) first. -/
def Setup.holes (st : Setup) : List Expr :=
  (st.pubs.map fun pb => mkHoleProg (toExpr pb.root)).reverse

/-- The path of the open term in the hoisted term. -/
def Setup.bodyPath (st : Setup) : Path := List.replicate st.pubs.length 1

/-- The roots, in source order, as a term. -/
def Setup.rootsLit (st : Setup) : Term :=
  quote (st.pubs.map (·.root))

/-! ## The second request: soundness (no schedule fact) -/

def soundNames (q : Name) : List Name := [`sndAt, `graphSound, `soundAt].map (q ++ ·)

/-- The binder idents of the user's named environment (S5). -/
def binderIdents (q : Name) (pubs : List PubBinder) : MetaM (List Ident) := do
  let names ← leadingUnknowns q
  return pubs.map fun pb => mkIdent ((names[pb.pos]?.getD `x).eraseMacroScopes)

/-- **`#logic_graph_sound q`.** -/
def runSound (q : Name) : TermElabM MessageData := do
  for n in soundNames q do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let st ← setup soundCmd q
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG soundCmd m!"missing {missing}: the query's generated goodness and typing"
  let logS : RuleLog ← IO.mkRef #[]
  let gen : Gen := { src := st.hoisted, roots := st.roots, log := logS }
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let ctxN ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate st.pubs.length natTy)
  let (sndTy, sndVal) ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
    withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
      let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
      let mut envE ← mkAppOptM ``Cleap.Source.Env.nil #[]
      for t in st.holes.reverse do
        envE ← mkAppOptM ``Cleap.Source.Env.cons
          #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ t), some envE]
      let goalTy ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctxN, some σ, some envE, some st.body, some (mkApp (mkConst st.target.T) n)]
      let core ← mkFreshExprMVar (some goalTy)
      emitSnd gen hσ st.bodyPath st.holes n core.mvarId!
      let envPub ← mkAppM ``Cleap.Bridge.PairComplete.envOf
        #[σ, ← mkAppOptM ``Cleap.Bridge.Graph.NumSel.holes
          #[some (mkConst (q ++ `pubs)), some nilCtx, some (mkConst ``Cleap.Bridge.PairComplete.TEnv.nil)]]
      let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctxN, some σ, some envPub, some (mkConst (q ++ `body)), some run]
      let val ← mkAppOptM ``Cleap.Bridge.PairGenRules.Snd.of_eq
        #[none, none, none, none, none, none, some (mkApp (mkConst st.target.toRefEq) n), some core]
      return (← mkForallFVars #[n, σ, hσ] stmt, ← mkLambdaFVars #[n, σ, hσ] val)
  addGenThm soundCmd (q ++ `sndAt) sndTy sndVal
  let sndRules ← logS.get
  -- A7: the closed half, by the `let` rule, unless the closed route emitted one.
  let sndDerived := !(← getEnv).contains (q ++ `snd)
  let sndLine ← if !sndDerived then
      pure m!"{q ++ `snd}: present (closed route), kept; not derived"
    else
      let sndTy ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
        withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
          let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
          let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
          let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
            #[some nilCtx, some σ, some envNil, some st.src, some run]
          mkForallFVars #[n, σ, hσ] stmt
      let val ← mkAppM ``Cleap.Bridge.Graph.snd_of_openN
        #[mkConst (q ++ `opened), mkConst (q ++ `sndAt)]
      addGenThm soundCmd (q ++ `snd) sndTy val
      pure m!"{q ++ `snd}: derived from {q ++ `sndAt} by the `let` rule (snd_of_openN)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_sndAtN $(id `good) $(id `typed) $(id `sndAt)))
  if st.pubs.length == 1 then
    addGenClaim soundCmd (q ++ `soundAt)
      (← `(∀ (x : Nat) (σ : KicsLean.Valuation) (v : Cleap.Source.Val .nat),
        Cleap.Bridge.PVal.gval (σ (.prog $(id `pub))) = Cleap.Source.Val.ofNat x →
        Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView σ v →
        Cleap.Bridge.Graph.numGraph $(id `body) x v))
      (← `(fun x _ _ hx hr => Cleap.Bridge.Graph.soundAtN $(id `graphSound) (xs := (x, ()))
        ⟨hx, trivial⟩ hr))
  else
    let xs ← binderIdents q st.pubs
    let hs ← st.pubs.mapM fun _ => do pure (mkIdent (← mkFreshUserName `h))
    let mut prem : Term ← `(Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView σ v →
      Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $(← envTuple xs) v)
    for (pb, x) in (st.pubs.zip xs).reverse do
      prem ← `(Cleap.Bridge.PVal.gval (σ (.prog $(quote pb.root))) = Cleap.Source.Val.ofNat $x → $prem)
    let mut stmt : Term ← `(∀ (σ : KicsLean.Valuation) (v : Cleap.Source.Val .nat), $prem)
    for x in xs.reverse do
      stmt ← `(∀ ($x : Nat), $stmt)
    let mut conj : Term ← `(trivial)
    for h in hs.reverse do
      conj ← `(⟨$h, $conj⟩)
    let val ← `(fun $(xs.toArray)* σ v $(hs.toArray)* hr =>
      Cleap.Bridge.Graph.soundAtN $(id `graphSound) (xs := $(← natTuple xs)) $conj hr)
    addGenClaim soundCmd (q ++ `soundAt) stmt val
  return m!"#logic_graph_sound {q}: public roots {st.pubs.map (·.root)}\n\
    {q ++ `sndAt}: {sndRules.size} rule applications: {histogram sndRules}\n{sndLine}\n\
    added: {soundNames q ++ (if sndDerived then [q ++ `snd] else [])}"
where
  /-- `(Val.ofNat x, Val.ofNat y, ())`. -/
  envTuple (xs : List Ident) : TermElabM Term := do
    let mut t : Term ← `(())
    for x in xs.reverse do t ← `((Cleap.Source.Val.ofNat $x, $t))
    return t
  /-- `(x, y, ())`. -/
  natTuple (xs : List Ident) : TermElabM Term := do
    let mut t : Term ← `(())
    for x in xs.reverse do t ← `(($x, $t))
    return t

/-! ## The third request: coverage, at a schedule -/

/-- The names of the coverage claims at `sched` (B7.1's convention). -/
def coverNames (q sched stated : Name) : Name × Name :=
  if sched == stated then (q ++ `graphCovers, q ++ `coversAt)
  else ((q ++ `graphCovers_at) ++ sched, (q ++ `coversAt_at) ++ sched)

/-- `NatOnly q.ctx`: the query's generated `q.natOnly` when it exists, otherwise proved here by
unfolding the context's tables (as `#logic_derive_claims` proves it), without a declaration. -/
def natOnlyTerm (q : Name) : TermElabM Term := do
  if (← getEnv).contains (q ++ `natOnly) then return mkCIdent (q ++ `natOnly)
  let tables ← ctxTables (q ++ `ctxR) #[]
  let ids : Array Ident := (#[q ++ `ctx] ++ tables).map mkCIdent
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  `((show Cleap.Bridge.PairComplete.NatOnly $(mkCIdent (q ++ `ctx)) from by
      intro p s h
      simp only [$lemmas,*] at h
      repeat' (first | (cases h; done) | (cases h; rfl) | split at h)))

/-- S9: `q.noAtom` with the statement the coverage route takes, when it exists or can be proved
here (the reader classifies the program as binding); otherwise the reason it cannot. -/
def noAtomFor (q : Name) : TermElabM (Except MessageData (Bool × Name)) := do
  let n := q ++ `noAtom
  let want ← Term.elabType (← `(∀ n, KicsLean.BranchTerm.NoAtom
    ($(mkCIdent (q ++ `R)).run n KicsLean.Supply.root)))
  if (← getEnv).contains n then
    if ← isDefEq (← getConstInfo n).type want then return .ok (false, n)
    return .error m!"`{n}` exists with another statement"
  match Cleap.Meta.findIn Cleap.Meta.readingExt (← getEnv) q with
  | some .binding =>
    try
      emitNoAtom q
      Cleap.Meta.recordDeclOrigin n coversCmd
      return .ok (true, n)
    catch e => return .error m!"the reader classifies the program as binding, but the proof \
      `{n}` failed: {e.toMessageData}"
  | some (.joint via) =>
    return .error m!"the reader classifies the program as joint (`{via}` may post an atom)"
  | none => return .error m!"the program has no reading"

/-- **`#logic_graph_covers q [at sch]`.** -/
def runCovers (q : Name) (sched? : Option Name) : TermElabM MessageData := do
  let stated ← Cleap.Meta.statedSchedule q
  let sched := sched?.getD stated
  let (gcName, caName) := coverNames q sched stated
  for n in [gcName, caName] do
    if (← getEnv).contains n then
      refuseG coversCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let st ← setup coversCmd q
  let missing := ([`R, `good, `typed, `keyCons, `legal, `bbranching].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence"
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let some hR := res?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered resource growth \
        (`Cleap.Bridge.ResourceProgress`, `@[logic_schedule_fact]`): coverage is refused; the graph \
        and its soundness do not need it"
  -- S9: without the solver's progress, a program with no atom at any fuel needs none.
  let route ← match leaf? with
    | some hP => pure (Sum.inl hP)
    | none =>
      match ← noAtomFor q with
      | .ok (made, n) => pure (Sum.inr (made, n))
      | .error why =>
        refuseG coversCmd m!"the schedule `{sched}` has no registered progress of its solver along \
          a leaf (`@[logic_schedule_fact]`), and the program is not proved free of atoms: {why}. \
          Coverage is refused; the graph and its soundness do not need it"
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let ctxN ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate st.pubs.length natTy)
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let pathTy := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let S := mkConst (q ++ `ctx)
  let tnil ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.nil #[]
  -- The completeness half at the public environment, shared across schedules.
  let cmpAtNew := !(← getEnv).contains (q ++ `cmpAt)
  let cmpFNew := !(← getEnv).contains (q ++ `cmpF)
  let cmpLine ← if !cmpAtNew then
      unless Cleap.Meta.findIn Cleap.Meta.declOriginExt (← getEnv) (q ++ `cmpAt) == some coversCmd do
        refuseG coversCmd m!"`{q ++ `cmpAt}` exists and was not generated by this command"
      pure m!"{q ++ `cmpAt}: reused"
    else
      let logC : RuleLog ← IO.mkRef #[]
      let genC : Gen := { src := st.hoisted, roots := st.roots, log := logC }
      let R₁ ← mkListLit pathTy (st.pubs.map (toExpr ·.root))
      let mut τ₁ := tnil
      for t in st.holes.reverse do
        τ₁ ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some t, some τ₁]
      let core ← mkFreshExprMVar (some (← mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctxN, some S, some R₁, some τ₁, some st.body, some (mkConst st.target.T)]))
      emitCmpF genC st.bodyPath core.mvarId!
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
        let Rpub := mkApp (mkConst ``Cleap.Bridge.Graph.NumSel.roots) (mkConst (q ++ `pubs))
        let τpub ← mkAppOptM ``Cleap.Bridge.Graph.NumSel.holes
          #[some (mkConst (q ++ `pubs)), some nilCtx, some tnil]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctxN, some S, some Rpub, some τpub, some (mkConst (q ++ `body)),
            some (← mkLambdaFVars #[n] run)]
      let cmpVal ← mkAppOptM ``Cleap.Bridge.PairGenRules.CmpF.of_eq
        #[none, none, none, none, none, none, none, some (mkConst st.target.toRefEq), some core]
      addGenThm coversCmd (q ++ `cmpAt) cmpTy cmpVal
      let rs ← logC.get
      pure m!"{q ++ `cmpAt}: {rs.size} rule applications: {histogram rs}"
  -- A7: the closed half, by the `let` rule, unless the closed route emitted one.
  let cmpFLine ← if !cmpFNew then
      pure m!"{q ++ `cmpF}: present, kept; not derived"
    else
      let rnil := mkApp (mkConst ``List.nil [0]) pathTy
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Tests.N.L.toRef #[← runAt (q ++ `L) n]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some nilCtx, some S, some rnil, some tnil, some st.src, some (← mkLambdaFVars #[n] run)]
      let val ← mkAppM ``Cleap.Bridge.Graph.cmpF_of_openN
        #[mkConst (q ++ `opened), mkConst (q ++ `pubsNodup), mkConst (q ++ `pubsTyped),
          mkConst (q ++ `cmpAt)]
      addGenThm coversCmd (q ++ `cmpF) cmpTy val
      pure m!"{q ++ `cmpF}: derived from {q ++ `cmpAt} by the `let` rule (cmpF_of_openN; each \
        public value completed at its own root)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let hS ← natOnlyTerm q
  let (gcVal, routeLine) ← match route with
    | .inl hP => pure (← `(Cleap.Bridge.Graph.graphCovers_of_cmpAtN $(mkCIdent hR) $(mkCIdent hP)
        $(id `R) $(id `cmpAt) $hS $(id `pubsTyped) $(id `good) $(id `typed) $(id `keyCons)
        $(id `legal) $(id `bbranching)),
        m!"route: resource growth and the solver's progress along a leaf")
    | .inr (made, n) => pure (← `(Cleap.Bridge.Graph.graphCovers_of_cmpAtN_noAtom $(mkCIdent hR)
        $(id `R) $(mkCIdent n) $(id `cmpAt) $hS $(id `pubsTyped) $(id `good) $(id `typed)
        $(id `keyCons) $(id `legal) $(id `bbranching)),
        m!"route: resource growth alone; no solver premise, by {n} ({if made then "added" else "present"}: the program posts no atom at any fuel)")
  addGenClaim coversCmd gcName
    (← `(KicsLean.Graph.GraphCovers
      (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.ifaceN $(id `pubs))) $(id `graph)
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L) Cleap.Bridge.scalarView)))
    gcVal
  if st.pubs.length == 1 then
    addGenClaim coversCmd caName
      (← `(∀ (x : Nat) (v : Cleap.Source.Val .nat), Cleap.Bridge.Graph.numGraph $(id `body) x v →
        ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
          σ (.prog $(id `pub)) = Cleap.Tests.AtomSurface.gn x ∧
          Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L) Cleap.Bridge.scalarView σ v))
      (← `(fun x _ hg =>
        Exists.elim (Cleap.Bridge.Graph.coversAtN $hS $(id `pubsNodup) $(id `pubsTyped)
          $(mkCIdent gcName) (x, ()) hg)
          (fun σ h => ⟨σ, h.1, And.left h.2.1, h.2.2⟩)))
  else
    let xs ← binderIdents q st.pubs
    let mut concl : Term ← `(Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $(id `L)
      Cleap.Bridge.scalarView σ v)
    for (pb, x) in (st.pubs.zip xs).reverse do
      concl ← `(σ (.prog $(quote pb.root)) = Cleap.Tests.AtomSurface.gn $x ∧ $concl)
    let mut stmt : Term ← `(∀ (v : Cleap.Source.Val .nat),
      Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $(← runSound.envTuple xs) v →
      ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.ifaceN $(id `pubs)) σ ∧ $concl)
    for x in xs.reverse do
      stmt ← `(∀ ($x : Nat), $stmt)
    -- `⟨σ, hD, h₁, …, hL⟩` from `h.2.1 : RootsAre …`, by `And.left`/`And.right` (no pattern
    -- match: a match would emit an auxiliary declaration that no extension records).
    let mut parts : Array Term := #[]
    let mut acc : Term ← `(h.2.1)
    for _ in st.pubs do
      parts := parts.push (← `(And.left $acc))
      acc ← `(And.right $acc)
    let val ← `(fun $(xs.toArray)* _ hg =>
      Exists.elim (Cleap.Bridge.Graph.coversAtN $hS $(id `pubsNodup) $(id `pubsTyped)
        $(mkCIdent gcName) $(← runSound.natTuple xs) hg)
        (fun σ h => ⟨σ, h.1, $parts,*, h.2.2⟩))
    addGenClaim coversCmd caName stmt val
  let made := match route with | .inr (true, n) => [n] | _ => []
  return m!"#logic_graph_covers {q} at {sched}: public roots {st.pubs.map (·.root)}\n{routeLine}\n\
    {cmpLine}\n{cmpFLine}\n\
    added: {made ++ (if cmpAtNew then [q ++ `cmpAt] else []) ++ (if cmpFNew then [q ++ `cmpF] else []) ++
      [gcName, caName]}"

/-! ## G4: a public pair, read by the joint readers (G4.1, G4.2; Fable's ruling 1f)

A query `let p : N × N := free; c &> e` whose one binding is public and is the pair: the joint
route of `#logic_pair_source` (V11) reads it, and the graph requests build the same readers
(`Cleap.Meta.PairEnvEmit.jointPartsOf`) and instantiate the reader theorems of
`Cleap.Bridge.GraphPair`. Nothing about the query is proved by hand. -/

/-- The names of the first request for a public pair. -/
def pairGraphNames (q : Name) : List Name :=
  [`sel, `body, `opened, `pub, `env, `envReads, `graph, `pubTyped].map (q ++ ·)

/-- Elaborates a definition from syntax and adds it as a generated one. -/
def addGenDefT (cmd n : Name) (ty val : Term) : TermElabM Unit := do
  let t ← Term.withoutErrToSorry do
    let t ← Term.elabType ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Term.withoutErrToSorry do
    let v ← Term.elabTermEnsuringType val t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  addGenDef cmd n t v

/-- Is this query on the public-pair route (its first request emitted `q.env`)? -/
def isPairRoute (q : Name) : MetaM Bool := return (← getEnv).contains (q ++ `env)

/-- **`#logic_graph q public p`, for a public pair.** -/
def runGraphPair (q : Name) (x : Name) (j : Nat) (src : Expr) : TermElabM MessageData := do
  for n in pairGraphNames q do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
  unless jp.nb == 1 && j == 0 do
    refuseG graphCmd m!"a public pair is read only as the one shared binding of the query (step G4): \
      `{q}` has {jp.nb} shared binding(s)"
  let root ← allocRoot q j x
  unless root == jp.root do
    refuseG graphCmd m!"the joint route reads the pair at {jp.root}, but the lifted program allocated \
      `{x}` at {root}"
  let (c, args) ← viewTm src
  unless c == ``Cleap.Source.Tm.let_ do refuseG graphCmd m!"internal: no leading binder"
  let B := args[4]!
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let pairTy : Term ← `(Cleap.Source.Ty.pair Cleap.Source.Ty.nat Cleap.Source.Ty.nat)
  addGenDefT graphCmd (q ++ `sel) (← `(Cleap.Bridge.Graph.Sel)) (← `([⟨0, $pairTy⟩]))
  addGenDefT graphCmd (q ++ `body) (← `(Cleap.Source.Tm [$pairTy] $pairTy)) (← Lean.Elab.Term.exprToSyntax B)
  addGenClaim graphCmd (q ++ `opened)
    (← `(Cleap.Bridge.Graph.OpenAt $(id `sel) $(← Lean.Elab.Term.exprToSyntax src) $(id `body)))
    (← `(Cleap.Bridge.Graph.OpenAt.pub (Cleap.Bridge.Graph.OpenAt.done _)))
  addGenDef graphCmd (q ++ `pub) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (toExpr root)
  addGenDefT graphCmd (q ++ `env)
    (← `(Nat → KicsLean.Valuation → Cleap.Source.Env [$pairTy])) jp.env
  addGenClaim graphCmd (q ++ `envReads)
    (← `(Cleap.Bridge.Graph.EnvReads (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)))
    (← `(Cleap.Bridge.Graph.envReads_real $(jp.real) (by decide)))
  addGenDefT graphCmd (q ++ `graph) (← `(KicsLean.Graph.Query (Cleap.Source.Val $pairTy)))
    (← `(Cleap.Bridge.Graph.envQuery (Cleap.Bridge.Graph.iface $(id `pub)) $(id `env)
      $(id `envReads) $(id `body)))
  addGenClaim graphCmd (q ++ `pubTyped)
    (← `($(id `ctx) $(id `pub) = some (KicsLean.Site.data (.prod .nat .nat)))) (← `(by decide))
  return m!"#logic_graph {q}: 1 public binder, a pair (step G4; the joint route):\n  \
    {x}: leading unknown 0, root {root}, read by the pair hole (`Cleap.Bridge.Graph.pairAt`)\n\
    private leading unknowns: []\n\
    readers: the joint readers of `#logic_pair_source`, keyed by `{q ++ `guard_shape}`; the \
    environment reads only the public root (`{q ++ `envReads}`)\n\
    added: {pairGraphNames q}"

/-- The input of the user's statement: the pair `(k, j)`. -/
def pairInput : TermElabM Term :=
  `(Cleap.Source.Val.pair (Cleap.Source.Val.ofNat k) (Cleap.Source.Val.ofNat j))

/-- **`#logic_graph_sound q`, for a public pair.** -/
def runSoundPair (q : Name) : TermElabM MessageData := do
  let names := [`graphSound, `soundAt, `soundOfGraph].map (q ++ ·)
  for n in names do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do refuseG soundCmd m!"missing {missing}: the query's generated evidence"
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_readers $(id `envReads) $(id `good) $(id `typed)
      $(jp.hP) $(jp.sG) $(jp.sR)))
  let u ← pairInput
  addGenClaim soundCmd (q ++ `soundAt)
    (← `(∀ (k j : Nat) (σ : KicsLean.Valuation) v, Cleap.Bridge.Graph.pairAt σ $(id `pub) = $u →
      Cleap.Bridge.Graph.CandRep $(id `ctx) $(id `L) Cleap.Bridge.scalarView σ v →
      Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) ($u, ()) v))
    (← `(fun k j σ v h => Cleap.Bridge.Graph.soundAt_env $(id `envReads)
      (s := $(id `sel)) (dec := fun σ => (Cleap.Bridge.Graph.pairAt σ $(id `pub), ())) (fun _ => rfl) $(id `graphSound)
      _ σ v (congrArg (·, ()) h)))
  addGenClaim soundCmd (q ++ `soundOfGraph)
    (← `(Cleap.Bridge.SourceSound $(id `ctx) $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $(id `L)))
    (← `(Cleap.Bridge.Graph.sourceSound_of_graphSound_real $(jp.real) $(id `envReads) $(id `graphSound)))
  return m!"#logic_graph_sound {q}: a public pair at {jp.root}; one application of \
    `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers\n\
    {q ++ `soundOfGraph}: the closed source soundness, by hiding the input \
    (`sourceSound_of_graphSound_real`)\n\
    added: {names}"

/-- **`#logic_graph_covers q [at sch]`, for a public pair.** -/
def runCoversPair (q : Name) (sched? : Option Name) : TermElabM MessageData := do
  let stated ← Cleap.Meta.statedSchedule q
  let sched := sched?.getD stated
  let (gcName, caName) := coverNames q sched stated
  let cgName := if sched == stated then q ++ `coveredOfGraph else (q ++ `coveredOfGraph_at) ++ sched
  for n in [gcName, caName, cgName] do
    if (← getEnv).contains n then
      refuseG coversCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let missing := ([`R, `good, `typed, `keyCons, `legal, `bbranching].map (q ++ ·)).filter
    (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence"
  let (res?, leaf?) ← Cleap.Meta.scheduleFacts sched
  let some hR := res?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered resource growth \
        (`Cleap.Bridge.ResourceProgress`, `@[logic_schedule_fact]`): coverage is refused; the graph \
        and its soundness do not need it"
  let some hL := leaf?
    | refuseG coversCmd m!"the schedule `{sched}` has no registered progress of its solver along a \
        leaf (`@[logic_schedule_fact]`), and the program posts an atom: coverage is refused; the \
        graph and its soundness do not need it"
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let schS := mkCIdent sched
  addGenClaim coversCmd gcName
    (← `(KicsLean.Graph.GraphCovers
      (Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub))) $(id `graph)
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphCovers_of_readers $(id `envReads) $schS $(mkCIdent hR) $(mkCIdent hL)
      $(id `R) $(id `good) $(id `typed) $(id `keyCons) $(id `legal) $(id `bbranching)
      $(jp.hP)
      $(jp.sG) $(jp.sR) (Cleap.Bridge.PairEnvJoint.Keeps.of $(jp.cG) $(jp.cR))))
  let u ← pairInput
  addGenClaim coversCmd caName
    (← `(∀ (k j : Nat) v, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) ($u, ()) v →
      ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
        Cleap.Bridge.Graph.pairAt σ $(id `pub) = $u ∧
        Cleap.Bridge.Graph.LateRep $(id `ctx) $schS $(id `L) Cleap.Bridge.scalarView σ v))
    (← `(fun k j v hg => Exists.elim
      (Cleap.Bridge.Graph.coversAt_env $(id `envReads)
        (s := $(id `sel)) (dec := fun σ => (Cleap.Bridge.Graph.pairAt σ $(id `pub), ())) (fun _ => rfl)
        (Cleap.Bridge.Graph.dec_agree $(id `envReads) (fun σ => Cleap.Bridge.Graph.pairAt σ $(id `pub))
          (fun _ => rfl))
        $(mkCIdent gcName)
        (Cleap.Bridge.Graph.dom_of_total $(jp.real) (by decide) (by decide) _
          (fun σ => Cleap.Bridge.Graph.pairAt σ $(id `pub)) (fun _ => rfl)
          (Cleap.Source.Total.pair (Cleap.Source.Total.ofNat k) (Cleap.Source.Total.ofNat j)))
        v hg)
      (fun σ h => ⟨σ, h.1, congrArg Prod.fst h.2.1, h.2.2⟩)))
  addGenClaim coversCmd cgName
    (← `(Cleap.Bridge.Covered $(id `ctx) $schS $(← Lean.Elab.Term.exprToSyntax src) Cleap.Bridge.scalarView $(id `L)))
    (← `(Cleap.Bridge.Graph.covered_of_graphCovers_real $(jp.real) (by decide) (by decide)
      $(id `envReads) $(mkCIdent gcName)))
  return m!"#logic_graph_covers {q} at {sched}: a public pair at {jp.root}; one application of \
    `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation \
    (`Keeps`, M1), from the schedule facts `{hR}` and `{hL}`\n\
    {cgName}: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)\n\
    added: {[gcName, caName, cgName]}"

/-- Whether the `j`-th leading `let` of a source term binds a pair. -/
def leadingIsPair (src : Expr) (j : Nat) : MetaM Bool := do
  let mut e := src
  for _ in [0:j] do
    let (c, args) ← viewTm e
    unless c == ``Cleap.Source.Tm.let_ do return false
    e := args.back!
  let (c, args) ← viewTm e
  unless c == ``Cleap.Source.Tm.let_ do return false
  return (← whnf args[1]!).isAppOf ``Cleap.Source.Ty.pair

/-- `#logic_graph` dispatch: a single public pair goes the joint route (G4), the rest G3's. -/
def runGraphAny (q : Name) (xs : Array Name) : TermElabM MessageData := do
  let named ← publicPositions q xs
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  -- The type of each leading binder named public: a pair goes the joint route, alone (G4).
  let mut pairs : List Name := []
  for (x, j) in named do
    if ← leadingIsPair src j then pairs := pairs ++ [x]
  if let [(x, 0)] := named then
    if pairs == [x] then
      for n in pairGraphNames q do
        if (← getEnv).contains n then
          refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
      return ← runGraphPair q x 0 src
  unless pairs.isEmpty do
    refuseG graphCmd m!"the public binder(s) {pairs} have pair type: step G4 reads one public pair, \
      the query's first leading unknown and its only public binder (several named inputs with a pair \
      among them are G4.6, not done)"
  runGraph q xs

/-! ## The commands -/

/-- `#logic_graph q public x y …`: the graph of the query `q`, its public binders named (G2.2,
G3.1). -/
syntax (name := logicGraph) "#logic_graph " ident (" public " ident+)? : command
/-- `#logic_graph_sound q`: the graph's soundness (G2.3). -/
syntax (name := logicGraphSound) "#logic_graph_sound " ident : command
/-- `#logic_graph_covers q [at sch]`: the graph's coverage at a schedule (G2.3, G3.5). -/
syntax (name := logicGraphCovers) "#logic_graph_covers " ident (" at " ident)? : command

/-- Runs one request atomically: a refusal restores the environment and the messages. -/
def atomically (act : TermElabM MessageData) : Command.CommandElabM Unit := do
  let env₀ ← getEnv
  let msgs₀ := (← get).messages
  try
    let msg ← Command.liftTermElabM act
    logInfo msg
  catch e =>
    setEnv env₀
    modify fun st => { st with messages := msgs₀ }
    throw e

@[command_elab logicGraph] def elabLogicGraph : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  if stx[2].isNone then
    let names ← Command.liftTermElabM (leadingUnknowns q)
    throwError m!"{graphCmd}: name the public binders: `#logic_graph {q} public x …`, each one of \
      the leading unknowns {names.toList.map (·.eraseMacroScopes)} (position decides nothing)"
  let xs := stx[2][1].getArgs.map (·.getId)
  atomically (runGraphAny q xs)

@[command_elab logicGraphSound] def elabLogicGraphSound : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  atomically do
    if ← isPairRoute q then runSoundPair q else runSound q

@[command_elab logicGraphCovers] def elabLogicGraphCovers : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (queryOf stx[1])
  let sched? ← if stx[2].isNone then pure none
    else do
      let n ← Command.liftTermElabM
        (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1]))
      pure (some n)
  atomically do
    if ← isPairRoute q then runCoversPair q sched? else runCovers q sched?

end Cleap.Bridge.GraphGen
