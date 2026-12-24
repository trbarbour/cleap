import Cleap.Meta.PairGen
import Cleap.Bridge.Graph
import Cleap.Meta.Messages
import Cleap.Bridge.GraphRead
import Cleap.Bridge.G12Bind
import Cleap.Bridge.G12Reason
import Cleap.Bridge.Printer
import Cleap.Bridge.Binder
library_module bridge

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
open Cleap.Meta.Messages (Report)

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
def addGenDef (cmd n : Name) (ty val : Expr) (bundle : Bool := false) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then refuseG cmd m!"internal: `{n}` is not fully determined"
  Cleap.Meta.PairGen.checkNoOrphanMatcher n ty val
  addDecl (Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := ReducibilityHints.abbrev,
      safety := DefinitionSafety.safe })
  -- A bundle packs a proof (rule P): recorded with the theorems; anything else with the
  -- axiom-free definitions.
  if bundle then Cleap.Meta.recordGeneratedProofs #[n] else Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.recordDeclOrigin n cmd
  -- Test hooks (doc/TASK-E9.md W2): an injected failure after a declaration, after a bundle.
  Cleap.Meta.Atomic.checkpoint "decl"
  if bundle then Cleap.Meta.Atomic.checkpoint "bundle"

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

/-- Step G10.2: the names of all the leading bindings of `q`'s skeleton (`free` or not, e.g. a shared
choice), outermost first. Since step G15.1 a `match` on a pair counts as the binding that the source term
has for it (another name of the pair), and the names go on in its body, so that they stay in step with the
source term's bindings. -/
def leadingBinders (q : Name) : MetaM (Array Name) := do
  let some v := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | throwError "`{`LogicSkel ++ q}` has no value"
  let mut v := v
  let mut out := #[]
  repeat
    if let .letE n _ _ b _ := v then
      out := out.push n
      v := b
    else
      let some m ← matchMatcherApp? v | break
      let (some alt, 1, 1) := (m.alts[0]?, m.alts.size, m.discrs.size) | break
      let .lam _ _ (.lam _ _ b _) _ := alt | break
      out := out.push `p
      v := b
  return out

/-- The leading `let` bindings of the skeleton whose value is a binary choice `a <|> b` (step G10). -/
def leadingChoices (q : Name) : MetaM (Array Name) := do
  let some v := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | throwError "`{`LogicSkel ++ q}` has no value"
  let mut v := v
  let mut out := #[]
  repeat
    match v with
    | .letE n _ val b _ =>
      if val.getAppFn.isConstOf ``Logic.choice then out := out.push n
      v := b
    | _ => break
  return out

/-- **A leading binding of a query, described** (steps G11.5 and G12.3; Y5 of doc/TASK-G12.md): its
name in the source, its class with the tree of a choice and the roots reserved for it
(`Cleap.Bridge.Bindings.BindKind`), and the number of sites the lifter allocated in it. -/
structure LeadBinding where
  name : Name
  kind : Cleap.Bridge.Bindings.BindKind
  sites : Nat

/-- **The leading bindings of `q`, described from allocation data** (step G11.5, Y8; step G12.3, Y5): one
entry for each leading `let` of the lifted program `q.L`, read before the source term is reduced. A
choice's roots are the sites the lifter allocated for its binary decisions; a value that reads neither
the supply nor the level allocates nothing, so it is deterministic; a choice all of whose alternatives
fail is a binding that always fails. -/
def leadingClasses (q : Name) : MetaM (Array LeadBinding) := do
  let some v := Cleap.Meta.valueOrProof? (← getConstInfo (q ++ `L)) | throwError "`{q ++ `L}` has no value"
  -- `fun lvl s => …`; a program that allocates nothing takes the level alone.
  let (tl, ts, e) ← match v with
    | .lam _ tl (.lam _ ts e _) _ => pure (tl, ts, e)
    | .lam _ tl e _ => pure (tl, mkConst ``KicsLean.Supply, e.liftLooseBVars 0 1)
    | _ => return #[]
  withLocalDeclD `lvl tl fun lvl => withLocalDeclD `s (ts.instantiate1 lvl) fun s => do
    let mut e := e.instantiateRev #[lvl, s]
    let mut out := #[]
    repeat
      let some (n, val, b) := (match e with
        | .letE n _ val b _ => some (n, val, b)
        | _ => if e.isAppOfArity ``letFun 4 then
            match e.appArg! with
            | .lam n _ b _ => some (n, e.appFn!.appArg!, b)
            | _ => none
          else none) | break
      let kind : Cleap.Bridge.Bindings.BindKind ← if val.isAppOf ``KicsLean.NonDet.hole then
          match ← root? s val.appArg! with
          | some p => pure (.free p)
          | none => pure .other
        else match ← shape 1000 lvl s val with
          | .det => pure .det
          | .other => pure .other
          | t => pure (.ofShape t)
      out := out.push { name := n, kind, sites := sites s val }
      -- A later value may name this binding: only the supply and the level count as allocation.
      e := b.instantiate1 (mkConst ``Unit.unit)
    return out
where
  /-- The root `[k]` of the site `Supply.idAt k s`. -/
  root? (s id : Expr) : MetaM (Option (List Nat)) := do
    unless id.isAppOfArity ``Cleap.Supply.idAt 2 && id.appArg! == s do return none
    return (← evalNat id.appFn!.appArg!).map ([·])
  /-- The tree of a lifted value: a binary choice, a failure, a value that allocates nothing, or
  something else (also past the bound). -/
  shape : Nat → Expr → Expr → Expr → MetaM Cleap.Bridge.Bindings.Shape
    | 0, _, _, _ => return .other
    | k + 1, lvl, s, val => do
      if val.isAppOfArity ``Cleap.choice2 5 then
        let #[_, _, id, .lam _ _ a _, .lam _ _ b _] := val.getAppArgs | return .other
        let some p ← root? s id | return .other
        let u := mkConst ``Unit.unit
        return .node p (← shape k lvl s (a.instantiate1 u)) (← shape k lvl s (b.instantiate1 u))
      else if val.isAppOf ``KicsLean.NonDet.fail then return .failed
      else if !val.containsFVar lvl.fvarId! && !val.containsFVar s.fvarId! then return .det
      else return .other
  /-- The sites `Supply.idAt k s` allocated in a value, each counted once. -/
  sites (s val : Expr) : Nat := Id.run do
    let mut seen : Array Expr := #[]
    let mut todo : Array Expr := #[val]
    while h : todo.size > 0 do
      let e := todo[todo.size - 1]
      todo := todo.pop
      if e.isAppOfArity ``Cleap.Supply.idAt 2 && e.appArg! == s then
        unless seen.contains e do seen := seen.push e
      else
        match e with
        | .app f a => todo := (todo.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
        | .letE _ t v b _ => todo := ((todo.push t).push v).push b
        | .mdata _ b | .proj _ _ b => todo := todo.push b
        | _ => pure ()
    return seen.size

/-- **The private bindings in a report** (step G11.5, Y8; step G12.3): free, deterministic, choice and
always failing bindings apart, the choices with the number of decision roots. The free and the choice
bindings are the dimensions of search. `pubs` are the positions of the public binders. -/
def privateText (q : Name) (pubs : List Nat) : MetaM MessageData := do
  let priv := ((← leadingClasses q).toList.zipIdx.filter fun (_, j) => j ∉ pubs).map (·.1)
  let group (label many : String) (p : Cleap.Bridge.Bindings.BindKind → Bool) : List MessageData :=
    let xs := priv.filter (p ·.kind)
    let roots := xs.foldl (init := 0) fun r b => r + b.sites
    let tail := if xs.all (·.kind matches .choice _ | .undef _) && roots > 0 then
      s!" ({roots} root{if roots == 1 then "" else "s"})" else ""
    if xs.isEmpty then [] else [m!"{if xs.length == 1 then label else many} \
      {MessageData.joinSep (xs.map fun b => m!"{b.name.eraseMacroScopes}") ", "}{tail}"]
  let gs := group "free" "free" (· matches .free _)
    ++ group "deterministic" "deterministic" (· matches .det)
    ++ group "choice" "choices" (· matches .choice _)
    ++ group "always failing" "always failing" (· matches .undef _)
    ++ group "other" "other" (· matches .other)
  return if gs.isEmpty then m!"none" else MessageData.joinSep gs "; "

/-! ### The short report (step U1.3, V3 of doc/TASK-U1.md) -/

/-- The leading unknowns of `q`'s skeleton with their types, as the user declared them. -/
def leadingTyped (q : Name) : MetaM (Array (Name × Expr)) := do
  let some v := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | throwError "`{`LogicSkel ++ q}` has no value"
  let mut v := v
  let mut out := #[]
  repeat
    match v with
    | .letE n t val b _ =>
      if val.getAppFn.isConstOf ``Logic.free && !t.hasLooseBVars then
        out := out.push (n, t)
        v := b
      else break
    | _ => break
  return out

/-- `x : T`, the public binder at position `j` of `q` as the user declared it. -/
def binderText (q : Name) (x : Name) (j : Nat) : MetaM MessageData := do
  match (← leadingTyped q)[j]? with
  | some (_, t) => return m!"{x.eraseMacroScopes} : {toString (← ppExpr t)}"
  | none => return m!"{x.eraseMacroScopes}"

/-- The observation: the query's result, with its type as the user declared it. -/
def observationText (q : Name) : MetaM MessageData := do
  match (← getEnv).find? (`LogicSkel ++ q) with
  | some ci => return m!"the result, of type {toString (← ppExpr ci.type)}"
  | none => return m!"the result"

/-- A declaration, linked when it exists. -/
def declText (n : Name) : MetaM MessageData := do
  return if (← getEnv).contains n then .ofConstName n else m!"{n}"

/-- "at each public input, " in a report; nothing when there is no public binder (step G11.1, Y2). -/
def eachInput (closed : Bool) : String := if closed then "" else "at each public input, "

/-- "at the input x, " in a report; nothing when there is no public binder (step G11.1, Y2). -/
def atInput (input : String) : String :=
  if input.isEmpty then "" else s!"at the input {input}, "

/-- The short report of the first request: public binders in order, private bindings, the
observation and the graph. -/
def graphShort (q : Name) (pubs : List (Name × Nat)) : MetaM MessageData := do
  let mut bs : List MessageData := []
  for (x, j) in pubs do bs := bs ++ [← binderText q x j]
  let s := if pubs.length == 1 then "" else "s"
  let order := if pubs.length > 1 then " (in this order)" else ""
  let pubText := if pubs.isEmpty then m!"no public input" else
    m!"public input{s} {MessageData.joinSep bs ", "}{order}"
  let graphText := if pubs.isEmpty then "the graph, the results the query admits"
    else "the graph, relating each public input to the results it admits"
  return m!"#logic_graph {q}: {pubText}; private bindings: {← privateText q (pubs.map (·.2))}" ++
    m!"\nobservation: {← observationText q}" ++
    m!"\n{← declText (q ++ `graph)}: {graphText}"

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
  let mut out : Roots := { three := roots.three }
  for (k, v) in roots.toList do
    let k' := match (List.range (last + 1)).find? (fun j => k == unknownPath j) with
      | some j => unknownPath (hoistedPos pos j)
      | none => k
    out := out.insert k' v
  for (pb, i) in pubs.zipIdx do
    out := out.insert (unknownPath i) (toExpr pb.root)
  return out

/-! ## The record of the readable theorem (step E10.1, A1, A2 of doc/TASK-E10.md)

Which theorem the evidence requests read their claims through is decided by a **record**, written
by `#logic_graph` with the theorem it generated (or by the registration of a user's alternative,
`@[logic_graph_read q]` in `Cleap.Bridge.GraphGenPair`), never by the name `q.graph_iff` in the
environment: a declaration under that name with no record is ignored, and the base request
proceeds without a read claim (the mutant of REVIEW-R1-…-U1 §3, test T1 of `Cleap/Bridge/E10Tests.lean`).
The record is an environment extension entry, so a rolled-back request leaves none. -/

/-- **How the joint route extends the domain's witness to the private binders** (step G8.3,
H5, H6 of doc/TASK-G8.md), recorded with the route so that the readable theorem's record (E10)
carries the choice. The sequential extension (H6, a binding that reads an earlier private binder)
is chosen but refused by name, so it is never recorded: a refusal writes no record. -/
inductive PrivExt where
  /-- No private binder. -/
  | none
  /-- One private binder (step G5's `realises_priv`). -/
  | one
  /-- Two independently allocated private binders, one simultaneous extension (`realises_privs`). -/
  | simultaneous
  /-- Step G9 (D3, D6): the private bindings as one telescope (`Cleap.Bridge.Graph.Tele`,
  `realises_tele`): `free` entries on distinct roots and deterministic ones, `kinds` in binding order
  (`"free"`, `"det"`). Used when a binding is deterministic or there are three or more. -/
  | telescope (kinds : List String)
  deriving Inhabited, BEq, Repr

/-- **The route of a query's graph** (step G6.3), recorded by `#logic_graph` with its declarations
(so a rolled-back request leaves none), read by `#logic_graph_sound` and `#logic_graph_covers`. The
route is decided by the public binders' types, not by which declarations exist. (Declared here since
step E10.1, so that the readable theorem's record can carry it; the route's extension is in
`Cleap.Bridge.GraphGenPair`.) -/
inductive GraphRoute where
  /-- Named number inputs (`NumSel`, steps G2, G3). -/
  | numbers
  /-- One public pair (step G4). -/
  | pair
  /-- The joint route (step G7): `pubs` public binders of pair or number type, in source order,
  the private binders after them as `privs` records (step G8.3), a pair or number result. -/
  | joint (pubs : Nat) (privs : PrivExt)
  deriving Inhabited, BEq, Repr

/-- **The readable theorem of a query** (A1): its name, the route its statement is about, the
statement as recorded, whether the generator emitted it (`false`: a registered alternative, A2), and
the module that recorded it (step E11.4, to name both sides of an ambiguity). -/
structure ReadRecord where
  thm : Name
  route : GraphRoute
  stmt : Expr
  generated : Bool
  module : Name := .anonymous
  deriving Inhabited

/-- **The records of the readable theorems**, every one kept (step E11.4, doc/TASK-E11.md D6). Until step
E11 a later entry replaced an earlier one, so when two imported modules had each registered a different
theorem for one query, the import order chose silently. Now the entries of every module are kept, and
the reader (`readRecord?`) decides: one theorem, possibly recorded by several modules, is used once;
two different ones are refused, naming both. Within one module a second record for a query is refused
at registration. -/
initialize readRecordExt :
    SimplePersistentEnvExtension (Name × ReadRecord) (NameMap (Array ReadRecord)) ←
  registerSimplePersistentEnvExtension {
    name := `Cleap.Bridge.GraphGen.readRecordExt
    addEntryFn := fun m (k, v) => m.insert k ((m.find? k).getD #[] |>.push v)
    addImportedFn := fun arrs =>
      arrs.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k ((m.find? k).getD #[] |>.push v)) m)
        {} }

/-- Records the readable theorem of `q`, with this module. -/
def recordRead (q : Name) (r : ReadRecord) : CoreM Unit := do
  let m := (← getEnv).mainModule
  modifyEnv (readRecordExt.addEntry · (q, { r with module := m }))

/-- The distinct readable theorems recorded for `q` (by theorem name; the first record of each),
sorted by theorem name, so that nothing below depends on the import order. -/
def readRecords (q : Name) : CoreM (Array ReadRecord) := do
  let rs := ((readRecordExt.getState (← getEnv)).find? q).getD #[]
  let mut out : Array ReadRecord := #[]
  for r in rs do
    unless out.any (·.thm == r.thm) do out := out.push r
  return out.qsort (·.thm.lt ·.thm)

/-- **The readable theorem recorded for `q`**, if any (D6): one theorem, however many modules recorded
it; two or more different theorems are an ambiguity, refused, naming each with its module, in an order
that doesn't depend on the import order. -/
def readRecord? (q : Name) : CoreM (Option ReadRecord) := do
  let rs ← readRecords q
  if h : rs.size = 0 then return none
  else if rs.size == 1 then return some rs[0]
  else
    let names := ", ".intercalate <| rs.toList.map fun r =>
      s!"`{r.thm}` ({if r.generated then "generated" else "registered"} in `{r.module}`)"
    throwError m!"logic: `{q}` has {rs.size} different readable theorems, from modules imported together: {names}. A query's readable theorem is one theorem, never chosen by import order (D6 of doc/TASK-E11.md): import one of the registering modules only"

/-! ## U1.4: the readable graph, generated as an equivalence (V4, V5 of doc/TASK-U1.md)

For a body that is a list of guards over a result (`Cleap.Bridge.GraphRead.guards`), each guard an
atom whose operands are public inputs or fields of a public pair (the reader's `let_ (fst (var p))`
around the atom), and the result built from the public inputs by variables, pairs and projections,
`q.graph_iff` states the graph at a decoded input as a predicate in arithmetic, proved by one
application of `readGuards` and one of `atom_le_iff` / `atom_eq_iff` per guard. Anything else is not
in the fragment: no `q.graph_iff`, with the reason in the report, and the graph's claims stay over
the source term. A recogniser for one shape with a proof, not a simplifier (V5). -/

/-- A symbolic value of a public input: a number (a `Nat` term) or a pair of them. -/
inductive SVal where
  | num (t : Term)
  | pair (a b : SVal)
  /-- Step G9 (T2): the value of a binding that always fails, `⊥`. A result or an atom that reads it has
  no value (step G12.1); the readers of one chain of guards refuse it. -/
  | bot
  /-- Step G12.2: the successor of a value that is not a number (`succ ⊥`, `PD.suc`). -/
  | suc (a : SVal)

/-- The readable value of a symbolic one: `Val.ofNat n`, `Val.pair a b`. -/
def SVal.val : SVal → TermElabM Term
  | .num t => `(Cleap.Source.Val.ofNat $t)
  | .pair a b => do `(Cleap.Source.Val.pair $(← a.val) $(← b.val))
  | .bot => `(Cleap.Source.Val.bot)
  | .suc a => do `(Cleap.Source.Val.succ $(← a.val))

/-- The approximant of a symbolic value (the environment of `readGuards`). -/
def SVal.pd : SVal → TermElabM Term
  | .num t => `(Cleap.Bridge.GraphRead.PD.num $t)
  | .pair a b => do `(Cleap.Bridge.GraphRead.PD.pair $(← a.pd) $(← b.pd))
  | .bot => `(Cleap.Bridge.GraphRead.PD.bot)
  | .suc a => do `(Cleap.Bridge.GraphRead.PD.suc $(← a.pd))

/-- Whether every part of the value is a number (as `PD.full`): only such a value is a result. -/
def SVal.full : SVal → Bool
  | .num _ => true
  | .pair a b => a.full && b.full
  | .bot | .suc _ => false

/-- A field of a value; a field of the undefined value is undefined (`PD.fst`, `PD.snd`). -/
def SVal.field (first : Bool) : SVal → Option SVal
  | .pair x y => some (if first then x else y)
  | .bot => some .bot
  | _ => none

/-- `c · t`, written `t` when `c = 1` (as `GraphRead.term`). -/
def termT (c : Nat) (t : Term) : TermElabM Term :=
  if c == 1 then pure t else `($(Syntax.mkNumLit (toString c)) * $t)

/-- `Σ c · t + m`, as `GraphRead.sumN` writes it. -/
def sumNT : List (Nat × Term) → Nat → TermElabM Term
  | [], m => pure (Syntax.mkNumLit (toString m))
  | [(c, t)], 0 => termT c t
  | (c, t) :: ps, m => do `($(← termT c t) + $(← sumNT ps m))

/-- One atom read: its relation, its terms (coefficient as written, its value, the operand's number)
and its constant (as written, its value). -/
structure AtomRead where
  le : Bool
  ts : List (Expr × Int × Term)
  k : Expr
  kv : Int
  /-- An operand is the undefined value: the atom does not hold (step G12.1). -/
  undef : Bool := false

/-- The source term `e` as a constructor and its arguments, or `none`. -/
def viewTm? (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let e ← whnf e
  match e.getAppFn.constName? with
  | some c => return if c.getPrefix == ``Cleap.Source.Tm then some (c, e.getAppArgs) else none
  | none => return none

/-- A guard read as an atom over the inputs: the field `let`s the reader puts around an atom with
pair operands, then the atom; each operand a number of the environment `env` (innermost first). -/
def readAtomF : Nat → List SVal → Expr → MetaM (Except Refusal AtomRead)
  | 0, _, _ => return .error (.tooDeep "a guard")
  | n + 1, env, c => do
    let some (k, a) ← viewTm? c | return .error (.notSource "a guard")
    if k == ``Cleap.Source.Tm.let_ then
      let some (pk, pa) ← viewTm? a[3]! | return .error (.guardBinds false)
      unless pk == ``Cleap.Source.Tm.fst || pk == ``Cleap.Source.Tm.snd do
        return .error (.guardBinds true)
      let some (vk, va) ← viewTm? pa[3]! | return .error .fieldOfOther
      unless vk == ``Cleap.Source.Tm.var do return .error .fieldOfOther
      let i ← Cleap.Bridge.Printer.varIndex va[2]!
      let some x := (env[i]?).bind (·.field (pk == ``Cleap.Source.Tm.fst))
        | return .error .fieldOfNumber
      return ← readAtomF n (x :: env) a[4]!
    unless k == ``Cleap.Source.Tm.atom do
      return .error (.guardNotAtom k.getString!)
    let le := (← whnf a[1]!).isConstOf ``Cleap.Source.Rel.le
    let mut ts := []
    let mut undef := false
    for t in ← Cleap.Bridge.Printer.listElems a[2]! do
      let t ← whnf t
      unless t.isAppOfArity ``Prod.mk 4 do return .error .atomNotLiteral
      let c := t.getArg! 2
      let cv ← Cleap.Bridge.Printer.intOf c
      match env[← Cleap.Bridge.Printer.varIndex (t.getArg! 3)]? with
      | some (.num n) => ts := ts ++ [(c, cv, n)]
      | some .bot | some (.suc _) => undef := true
      | _ => return .error .atomNotNumber
    return .ok { le, ts, k := a[3]!, kv := ← Cleap.Bridge.Printer.intOf a[3]!, undef }

/-- `readAtomF` with enough fuel for any body the reader builds. An atom over the undefined value is
refused here: the reader of a body with branches (`readTreeF`) states it. -/
def readAtom (env : List SVal) (c : Expr) : MetaM (Except Refusal AtomRead) := do
  match ← readAtomF 100000 env c with
  | .ok a => return if a.undef then .error .atomNotNumber
      else .ok a
  | .error e => return .error e

/-- `t + 1`, folding a numeral (`2` ↦ `3`) and a trailing numeral (`x + 1` ↦ `x + 2`), so that the
statement reads as the user would write it (step U2.1, U2.2). -/
def succT (t : Term) : TermElabM Term := do
  if let some n := t.raw.isNatLit? then return Syntax.mkNumLit (toString (n + 1))
  match t with
  | `($a + $b) =>
    match b.raw.isNatLit? with
    | some n => `($a + $(Syntax.mkNumLit (toString (n + 1))))
    | none => `($t + 1)
  | _ => `($t + 1)

/-- The result read as a symbolic value of the inputs: variables, pairs, projections, numerals and
the successor (U2.1, U2.2; every operand a number of the environment, so the successor is of a total
number and `PD.succD` computes a number). -/
def readResultF : Nat → List SVal → Expr → TermElabM (Except Refusal SVal)
  | 0, _, _ => return .error (.tooDeep "a result")
  | n + 1, env, r => do
    let some (k, a) ← viewTm? r | return .error (.notSource "a result")
    match k with
    | ``Cleap.Source.Tm.var =>
      match env[← Cleap.Bridge.Printer.varIndex a[2]!]? with
      | some v => return .ok v
      | none => return .error .variableOutside
    | ``Cleap.Source.Tm.pair =>
      match ← readResultF n env a[3]!, ← readResultF n env a[4]! with
      | .ok x, .ok y => return .ok (.pair x y)
      | .error e, _ | _, .error e => return .error e
    | ``Cleap.Source.Tm.fst | ``Cleap.Source.Tm.snd =>
      match ← readResultF n env a[3]! with
      | .ok v => match v.field (k == ``Cleap.Source.Tm.fst) with
        | some x => return .ok x
        | none => return .error .projectionOfNumber
      | .error e => return .error e
    | ``Cleap.Source.Tm.nzero => return .ok (.num (Syntax.mkNumLit "0"))
    | ``Cleap.Source.Tm.succ =>
      match ← readResultF n env a[1]! with
      | .ok (.num t) => return .ok (.num (← succT t))
      | .ok .bot => return .ok (.suc .bot)
      | .ok (.suc x) => return .ok (.suc (.suc x))
      | .ok _ => return .error .successorOfPair
      | .error e => return .error e
    | ``Cleap.Source.Tm.let_ => return .error .lateBinding
    | ``Cleap.Source.Tm.recNat =>
      -- Step M4.3 (X7): addition `R + z`, the recursion `recNat R z (succ #0)` (`Tm.add`); any
      -- other step (the mutant `Tm.addM` among them) is not read.
      let isAdd ← match ← viewTm? a[4]! with
        | some (``Cleap.Source.Tm.succ, sa) =>
          match ← viewTm? sa[1]! with
          | some (``Cleap.Source.Tm.var, va) => pure ((← Cleap.Bridge.Printer.varIndex va[2]!) == 0)
          | _ => pure false
        | _ => pure false
      unless isAdd do
        return .error .otherRecursion
      match ← readResultF n env a[2]!, ← readResultF n env a[3]! with
      | .ok (.num tR), .ok (.num tZ) => return .ok (.num (← `($tR + $tZ)))
      | .ok .bot, .ok _ => return .ok .bot
      | .ok (.suc _), .ok _ | .ok (.num _), .ok (.suc _) | .ok (.num _), .ok .bot =>
        return .error .additionUndefined
      | .ok _, .ok _ => return .error .additionOfOther
      | .error e, _ | _, .error e => return .error e
    | _ => return .error (.resultNotBuilt k.getString!)

/-- `readResultF` with enough fuel for any body the reader builds. A value with an undefined part is
refused here: the reader of a body with branches (`readTreeF`) states it. -/
def readResult (env : List SVal) (r : Expr) : TermElabM (Except Refusal SVal) := do
  match ← readResultF 100000 env r with
  | .ok v => return if v.full then .ok v else .error .readsFailed
  | .error e => return .error e

/-- One item of a body, read (U2): a guard (its condition, the guarded term, the atom), or a local
binding of a value (the bound term, the body, the value). -/
inductive Item where
  | guard (c e : Expr) (a : AtomRead)
  | bind (e t : Expr) (sv : SVal)

/-- A body read item by item: at most one private number unknown first (`let y := free; t`, U2.3;
then `t` is the rest), the items, the result term and its value, and whether the result is the
private unknown itself (D6's shape). -/
structure BodyRead where
  priv : Bool
  /-- The private unknown is a pair of numbers (U3.3): two numbers in the statement. -/
  privPair : Bool
  rest : Expr
  items : List Item
  res : Expr
  resV : SVal
  resIsPriv : Bool

/-- The items of `e` under `env`: guards and bindings of values, then the result. `privIdx` is the
private unknown's index in the environment, if there is one. A walk that runs out of fuel refuses
(E10's rule: no fuel-bounded walk passes by exhaustion). -/
def readItemsF : Nat → List SVal → Option Nat → Expr →
    TermElabM (Except Refusal (List Item × Expr × SVal × Bool))
  | 0, _, _, _ => return .error (.tooDeep "a body")
  | n + 1, env, privIdx, e => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.guard, a) =>
      match ← readAtom env a[2]! with
      | .error err => return .error err
      | .ok at_ =>
        match ← readItemsF n env privIdx a[3]! with
        | .error err => return .error err
        | .ok (is, r, v, p) => return .ok (.guard a[2]! a[3]! at_ :: is, r, v, p)
    | some (``Cleap.Source.Tm.let_, a) =>
      if let some (``Cleap.Source.Tm.free, _) ← viewTm? a[3]! then
        return .error (if privIdx.isSome then .twoUnknowns
          else .unknownAfter)
      -- Step G9 (T2): `let z := failed` binds `⊥` (`dev failed δ = PD.bot`); a read of `z` refuses.
      let isFailed := (← viewTm? a[3]!).any (·.1 == ``Cleap.Source.Tm.failed)
      match ← (if isFailed then pure (.ok .bot) else readResult env a[3]!) with
      | .error err => return .error (.bindingNotValue err)
      | .ok sv =>
        match ← readItemsF n (sv :: env) (privIdx.map (· + 1)) a[4]! with
        | .error err => return .error err
        | .ok (is, r, v, p) => return .ok (.bind a[3]! a[4]! sv :: is, r, v, p)
    | _ =>
      match ← readResult env e with
      | .error err => return .error err
      | .ok v =>
        let isPriv ← match privIdx, ← viewTm? e with
          | some i, some (``Cleap.Source.Tm.var, a) =>
            pure ((← Cleap.Bridge.Printer.varIndex a[2]!) == i)
          | _, _ => pure false
        return .ok ([], e, v, isPriv)

/-- Whether a source type is `Ty.nat`. -/
def isNatTy (t : Expr) : MetaM Bool := return (← whnf t).isConstOf ``Cleap.Source.Ty.nat

/-- **A reader of a pair type** (step G10.4, Y7): `Ty.pair a b` gives `some (a, b)`; anything else
`none`. A `(← …)` inside `c && (← …)` is lifted out of the `&&` and runs even when `c` is false, so a
shape is read by a reader that returns its components, never by extraction beside a guard (G9
regression, PR 273: `appFn!` on `Ty.nat` panicked). -/
def pairTyOf? (ty : Expr) : Option (Expr × Expr) :=
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``Cleap.Source.Ty.pair, #[a, b] => some (a, b)
  | _, _ => none

/-- Whether a source type (in weak head normal form) is a pair of numbers. -/
def isPairNatTy (ty : Expr) : MetaM Bool := do
  let some (a, b) := pairTyOf? ty | return false
  return (← isNatTy a) && (← isNatTy b)

/-- **Read a body** (U2, U3.3): an optional private unknown, then items. A number unknown stands for
the term `y` in the statement; a pair of numbers for the pair of terms `yPair` (U3.3: one symbolic
pair, so every projection of it reads the same two terms). -/
def readBody (env : List SVal) (y : Term) (body : Expr) (yPair : Term × Term := (y, y)) :
    TermElabM (Except Refusal BodyRead) := do
  let (priv, privPair, rest, env, privIdx) ← match ← viewTm? body with
    | some (``Cleap.Source.Tm.let_, a) =>
      match ← viewTm? a[3]! with
      | some (``Cleap.Source.Tm.free, _) =>
        let ty ← whnf a[1]!
        if ← isNatTy ty then pure (true, false, a[4]!, SVal.num y :: env, some 0)
        else if ← isPairNatTy ty then
          pure (true, true, a[4]!, SVal.pair (.num yPair.1) (.num yPair.2) :: env, some 0)
        else return .error .unknownType
      | _ => pure (false, false, body, env, none)
    | _ => pure (false, false, body, env, none)
  match ← readItemsF 100000 env privIdx rest with
  | .error err => return .error err
  | .ok (items, res, resV, resIsPriv) =>
    return .ok { priv, privPair, rest, items, res, resV, resIsPriv }

/-- Whether the term `t` mentions the identifier `y` (the statement's name of the private unknown,
fresh against every other binder). -/
def mentions (t : Term) (y : Name) : Bool :=
  (t.raw.find? fun s => s.isIdent && s.getId == y).isSome

/-- **L2's shape** (U3.2): the index of the term `y` in an equation atom where `y` occurs once, with
coefficient `1` or `-1`, and no other operand mentions it; `none` otherwise. -/
def solvableAt (y : Name) (a : AtomRead) : Option Nat := Id.run do
  if a.le then return none
  let some i := a.ts.findIdx? (fun (_, _, t) => mentions t y) | return none
  let some (_, cv, t) := a.ts[i]? | return none
  unless cv == 1 || cv == -1 do return none
  unless t.raw.isIdent && t.raw.getId == y do return none
  unless (a.ts.eraseIdx i).all (fun (_, _, t) => !mentions t y) do return none
  return some i

/-- L3's case (U3.2): an equation atom that mentions `y` and is not in L2's shape (a coefficient
other than one, `y` on both sides, or `y` under a successor). -/
def unsolvedEq (y : Name) (a : AtomRead) : Bool :=
  !a.le && a.ts.any (fun (_, _, t) => mentions t y) && (solvableAt y a).isNone

/-- **L1's shape** (U3.1): the result is `y + k` for a literal `k ≥ 1` (as `succT` writes the
`k`-fold successor of `y`). -/
def shiftOf (y : Name) : SVal → Option Nat
  | .num t => match t with
    | `($a + $b) =>
      if a.raw.isIdent && a.raw.getId == y then
        match b.raw.isNatLit? with
        | some k => if k ≥ 1 then some k else none
        | none => none
      else none
    | _ => none
  | .pair _ _ | .bot | .suc _ => none

/-- **X7's shape** (step M4.3): the result is `y + x` for a term `x` of the public inputs that is
not a literal (a literal is L1's shift) and does not mention `y`: the offset law with a public `k`.
Its applicability is this syntactic check; at a decoded input it is `shift_elim` at `k := x`. -/
def offsetOf (y : Name) : SVal → Option Term
  | .num t => match t with
    | `($a + $b) =>
      if a.raw.isIdent && a.raw.getId == y && b.raw.isNatLit?.isNone && !mentions b y then some b
      else none
    | _ => none
  | .pair _ _ | .bot | .suc _ => none

/-- The readable form `L ≤ R` / `L = R` of an atom, and its proof term from `atom_le_iff` /
`atom_eq_iff` at the condition `c` and the environment `δ`. -/
def atomProp (c : Expr) (δ : Term) (a : AtomRead) : TermElabM (Term × Term) := do
  let pos := a.ts.filterMap fun (_, cv, t) => if cv > 0 then some (cv.toNat, t) else none
  let neg := a.ts.filterMap fun (_, cv, t) => if cv < 0 then some ((-cv).toNat, t) else none
  let L ← sumNT pos (if a.kv > 0 then a.kv.toNat else 0)
  let R ← sumNT neg (if a.kv < 0 then (-a.kv).toNat else 0)
  let mut psElems : Array Term := #[]
  for (c, _, t) in a.ts do
    psElems := psElems.push (← `(($(← Lean.Elab.Term.exprToSyntax c), $t)))
  let ps ← `([$psElems,*])
  let kS ← Lean.Elab.Term.exprToSyntax a.k
  let cS ← Lean.Elab.Term.exprToSyntax c
  let prop ← if a.le then `(($L : Nat) ≤ $R) else `(($L : Nat) = $R)
  let pf ← if a.le then
      `(Cleap.Bridge.GraphRead.atom_le_iff $cS $δ $ps $kS $L $R rfl rfl rfl)
    else `(Cleap.Bridge.GraphRead.atom_eq_iff $cS $δ $ps $kS $L $R rfl rfl rfl)
  return (prop, pf)

/-- An equation atom in L2's solved form (U3.2): the conjunct `y + X = Z` (`y = Z` when `X` is
`0`), its proof from `atom_eq_solve` / `atom_eq_solve_neg`, and `X`, `Z`, free of `y`. -/
structure AtomSolved where
  prop : Term
  pf : Term
  X : Term
  Z : Term
  /-- `X` is `0`: substitution needs no definedness premise. -/
  xZero : Bool

/-- The atom `a` at the condition `c` solved for its operand at index `i` (`solvableAt`). -/
def atomSolve (c : Expr) (δ : Term) (a : AtomRead) (i : Nat) : TermElabM AtomSolved := do
  let some (_, cvy, ty) := a.ts[i]? | throwError "internal: no operand {i} to solve for"
  let others := a.ts.eraseIdx i
  let pos := others.filterMap fun (_, cv, t) => if cv > 0 then some (cv.toNat, t) else none
  let neg := others.filterMap fun (_, cv, t) => if cv < 0 then some ((-cv).toNat, t) else none
  let kpos := if a.kv > 0 then a.kv.toNat else 0
  let kneg := if a.kv < 0 then (-a.kv).toNat else 0
  let A ← sumNT pos kpos
  let B ← sumNT neg kneg
  let lit (l : List (Expr × Int × Term)) : TermElabM Term := do
    let mut es : Array Term := #[]
    for (c, _, t) in l do es := es.push (← `(($(← Lean.Elab.Term.exprToSyntax c), $t)))
    `([$es,*])
  let preS ← lit (a.ts.take i)
  let postS ← lit (a.ts.drop (i + 1))
  let kS ← Lean.Elab.Term.exprToSyntax a.k
  let cS ← Lean.Elab.Term.exprToSyntax c
  let (X, Z, xZero, pf) ← if cvy == 1 then
      pure (A, B, pos.isEmpty && kpos == 0,
        ← `(Cleap.Bridge.GraphRead.atom_eq_solve $cS $δ $preS $postS $ty $kS $A $B rfl rfl rfl))
    else
      pure (B, A, neg.isEmpty && kneg == 0,
        ← `(Cleap.Bridge.GraphRead.atom_eq_solve_neg $cS $δ $preS $postS $ty $kS $A $B rfl rfl rfl))
  if xZero then
    let pf0 ← `(($pf).trans (iff_of_eq (congrArg (· = $Z) (Nat.add_zero $ty))))
    return { prop := ← `($ty = $Z), pf := pf0, X := X, Z := Z, xZero := xZero }
  return { prop := ← `($ty + $X = $Z), pf := pf, X := X, Z := Z, xZero := xZero }

/-- The readable conjuncts of the items and the proof that `TRead t δ v` (`t` the term the items
start at) is their conjunction with `leaf`, where `leafPf δ' r` proves the result's reading. -/
def chainOf (v : Term) (δ : Term) (items : List Item) (res : Expr)
    (leafPf : Term → Term → TermElabM Term) (solve? : Option (Nat × Nat) := none) (j : Nat := 0) :
    TermElabM (List Term × Term) := do
  match items with
  | [] => return ([], ← leafPf δ (← Lean.Elab.Term.exprToSyntax res))
  | .guard c e a :: is =>
    let (prop, apf) ← match solve? with
      | some (j', i) =>
        if j == j' then (fun sv => (sv.prop, sv.pf)) <$> atomSolve c δ a i
        else atomProp c δ a
      | none => atomProp c δ a
    let (props, rest) ← chainOf v δ is res leafPf solve? (j + 1)
    let cS ← Lean.Elab.Term.exprToSyntax c
    let eS ← Lean.Elab.Term.exprToSyntax e
    return (prop :: props,
      ← `((Cleap.Bridge.GraphRead.read_guard $cS $eS $δ $v).trans (and_congr $apf $rest)))
  | .bind e t' _ :: is =>
    let eS ← Lean.Elab.Term.exprToSyntax e
    let tS ← Lean.Elab.Term.exprToSyntax t'
    let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.dev $eS $δ) $δ)
    let (props, rest) ← chainOf v δ' is res leafPf solve? (j + 1)
    return (props, ← `((Cleap.Bridge.GraphRead.read_let $eS $tS $δ $v).trans $rest))

/-- `p₁ ∧ (p₂ ∧ (… ∧ E))`. -/
def conjT (ps : List Term) (E : Term) : TermElabM Term :=
  ps.foldrM (fun p acc => `($p ∧ $acc)) E

/-- `p₁ ∧ (p₂ ∧ … pₙ)`, `True` for none (as `GraphRead.ConjE`). -/
def conjET : List Term → TermElabM Term
  | [] => `(True)
  | [p] => pure p
  | p :: ps => do `($p ∧ $(← conjET ps))

/-- A name for a statement binder that none of `used` is. -/
def freshName (used : List Name) (pref : List Name) : Name := Id.run do
  for n in pref do
    if !used.contains n then return n
  let mut k := 1
  while used.contains (pref.headD `v |>.appendIndexAfter k) do k := k + 1
  return (pref.headD `v).appendIndexAfter k

/-- The readable form `q.graph_iff` took (U2, U3), for the report's label. -/
inductive IffForm where
  /-- No private unknown (U1). -/
  | plain
  /-- A private number unknown kept existential (U2.3); `l3` when an equation in it is L3's case. -/
  | exist (l3 : Bool)
  /-- The private unknown is the result, removed by the one-point rule (U2, D6). -/
  | point
  /-- The result is the private unknown plus `k`, removed by the shift law (U3.1, L1). -/
  | shift (k : Nat)
  /-- The result is the private unknown plus a public term `k`, removed by the offset law (step M4.3,
  X7: the shift law at a public `k`); the lower bound `k ≤ v` is kept (X8). -/
  | offset (k : String)
  /-- The private unknown is fixed by an equation and substituted (U3.2, L2); `premise` is the
  definedness premise, if one was kept. -/
  | subst (eqn : String) (premise : Option String)
  /-- A private pair of numbers, two existential numbers (U3.3, L5). -/
  | pairExist (y₁ y₂ : String)
  /-- Two or more private binders, nested existentials in binding order (step G9.1, D1): for each
  binder, its user's name and its numbers' binders (one for a number, two for a pair). -/
  | nested (privs : List (String × List String))
  /-- Two or more private binders on the number route (step M5.1, X5): the nested form on numbers,
  `∃ a, ∃ b, P ∧ v = r`. -/
  | nestedNat (privs : List (String × List String))
  /-- Private unknowns that nothing reads leave the statement (step A8, H1); the form of the rest. -/
  | unread (ys : List String) (form : IffForm)
  /-- No result at any input (step G12.1): every result demands a binding that always fails. A claim
  (`… ↔ False`), not a refusal (Y4). -/
  | empty

/-- Whether the form's statement is about a number `v`, `selGraph … (Val.ofNat v)`. -/
def IffForm.onNat : IffForm → Bool
  | .point | .shift _ | .offset _ | .nestedNat _ => true
  | .unread _ f => f.onNat
  | _ => false

/-- The guards' conjuncts of a body read (the items' atoms, in order), skipping item `skip`. -/
def guardProps (δ : Term) (items : List Item) (skip : Option Nat := none) :
    TermElabM (List Term) := do
  let mut out : List Term := []
  for (it, j) in items.zipIdx do
    if let .guard c _ a := it then
      if skip != some j then out := out ++ [(← atomProp c δ a).1]
  return out

/-- **A term recognised as always failing** (step G12.1, Y2), by syntax: `failed`, a variable that is
bound to such a term (`isBot`, by index: step G13.3, T6), or a choice of two recognised terms. The proof
that it derives only the undefined value (`Undef`), or `none`. The proof for a variable holds in the
environment in which the binding was read as the undefined value, and only there. -/
def undefProofF (isBot : Nat → Bool) : Nat → Expr → TermElabM (Option Term)
  | 0, _ => return none
  | n + 1, e => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.var, a) =>
      if isBot (← Cleap.Bridge.Printer.varIndex a[2]!) then
        return some (← `(Cleap.Bridge.GraphRead.undef_var rfl))
      return none
    | some (``Cleap.Source.Tm.failed, _) => return some (← `(Cleap.Bridge.GraphRead.undef_failed))
    | some (``Cleap.Source.Tm.choice, #[_, _, ea, eb]) =>
      let some hA := ← undefProofF isBot n ea | return none
      let some hB := ← undefProofF isBot n eb | return none
      return some (← `(Cleap.Bridge.GraphRead.undef_choice $hA $hB))
    | _ => return none

/-- **What a leading private binder is** (steps G9.1, G10.2, G12.1, G12.5; Y7: the shape read as data,
with its components): a private number, a private pair of numbers, a shared choice of numbers with its
term, a binding that always fails with the proof that it does, another binding (a value of the earlier
ones, checked when it is read), or something out of scope. -/
inductive PrivKind where
  | freeNat
  | freePair
  | choiceNat (e : Expr)
  | undef (h : Term)
  | det
  | other

/-- Whether a binder kind is a shared choice. -/
def PrivKind.isChoice : PrivKind → Bool
  | .choiceNat .. => true
  | _ => false

/-- Whether a binder kind is a private unknown. -/
def PrivKind.isFree : PrivKind → Bool
  | .freeNat | .freePair => true
  | _ => false

/-- Whether a binder kind is a binding that always fails. -/
def PrivKind.isUndef : PrivKind → Bool
  | .undef _ => true
  | _ => false

/-- Whether a binder is a dimension of search: it gets a quantifier, or a refusal. -/
def PrivKind.searched : PrivKind → Bool
  | .undef _ | .det => false
  | _ => true

/-- The leading private binders of a body (steps G9.1, G10.2, G12.5): every `let` before the first guard
or the result, by kind, and the term under them. A deterministic binding is passed, not a stop (Y7): a
binder after it is still a leading one. `bots` says which of the bindings passed, innermost first, always
fail (step G13.3). A walk that runs out of fuel refuses (E10's rule). -/
def leadingPrivsF (bots : List Bool) : Nat → Expr → TermElabM (Except Refusal (List PrivKind × Expr))
  | 0, _ => return .error (.tooDeep "a body")
  | n + 1, e => do
    let some (``Cleap.Source.Tm.let_, #[_, a, _, bnd, rest]) ← viewTm? e | return .ok ([], e)
    let ty ← whnf a
    let k : PrivKind ← match ← undefProofF (fun i => bots[i]?.getD false) 100000 bnd with
      | some h => pure (.undef h)
      | none => match ← viewTm? bnd with
        | some (``Cleap.Source.Tm.free, _) =>
          if ← isNatTy ty then pure .freeNat
          else if ← isPairNatTy ty then pure .freePair
          else pure .other
        | some (``Cleap.Source.Tm.choice, _) =>
          if ← isNatTy ty then pure (.choiceNat bnd) else pure .other
        | _ => pure .det
    match ← leadingPrivsF (k.isUndef :: bots) n rest with
    | .ok (ks, r) => return .ok (k :: ks, r)
    | .error err => return .error err

/-- **Whether a body chooses** (step G13.3): a choice or a case on a number under its bindings and
guards, so that its results are read by branches (`readTreeF`) and not as one chain of guards. -/
def branchesF : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | n + 1, e => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.let_, #[_, _, _, _, t]) => branchesF n t
    | some (``Cleap.Source.Tm.guard, #[_, _, _, t]) => branchesF n t
    | some (``Cleap.Source.Tm.choice, _) | some (``Cleap.Source.Tm.caseNat, _) => return true
    | _ => return false

/-- Step G10.2: the `DetT` proof of an alternative `succ^k 0` or `succ^k y` (syntax), or `none`. -/
def altDetProofF : Nat → Expr → TermElabM (Option Term)
  | 0, _ => return none
  | n + 1, e => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.nzero, _) => return some (← `(Cleap.Bridge.DetBind.DetT.nzero))
    | some (``Cleap.Source.Tm.var, _) => return some (← `(Cleap.Bridge.DetBind.DetT.var _))
    | some (``Cleap.Source.Tm.succ, #[_, a]) =>
      match ← altDetProofF n a with
      | some pf => return some (← `(Cleap.Bridge.DetBind.DetT.succ $pf))
      | none => return none
    | _ => return none

/-- **A choice's alternatives, read** (step G11.4, Y6): the numbers they are, as a proposition on `z`
in the shape of the choice's tree (`none` when every alternative fails, which contributes no
disjunct), a number among them, and the `AltsRead` proof. -/
def readAltsF : Nat → List SVal → Expr → Term → Term →
    TermElabM (Except Refusal (Option (Term × Term) × Term))
  | 0, _, _, _, _ => return .error (.tooDeep "a choice")
  | n + 1, env, e, δ, z => do
    match ← viewTm? e with
    | some (``Cleap.Source.Tm.choice, #[_, _, ea, eb]) =>
      match ← readAltsF n env ea δ z, ← readAltsF n env eb δ z with
      | .ok (some (pA, wA), hA), .ok (some (pB, _), hB) =>
        return .ok (some (← `($pA ∨ $pB), ← `(Exists.imp (fun _ h => Or.inl h) $wA)),
          ← `(Cleap.Bridge.GraphRead.AltsRead.choice $hA $hB))
      | .ok (some r, hA), .ok (none, hB) =>
        return .ok (some r, ← `(Cleap.Bridge.GraphRead.AltsRead.choiceFailR $hA $hB))
      | .ok (none, hA), .ok (r, hB) =>
        return .ok (r, ← `(Cleap.Bridge.GraphRead.AltsRead.choiceFailL $hA $hB))
      | .error err, _ | _, .error err => return .error err
    | some (``Cleap.Source.Tm.failed, _) =>
      return .ok (none, ← `(Cleap.Bridge.GraphRead.AltsRead.failed))
    | _ =>
      let .ok (.num tA) := ← readResult env e
        | return .error .alternativeNotNumber
      let some h := ← altDetProofF n e
        | return .error .alternativeShape
      return .ok (some (← `($z = $tA), ← `(⟨$tA, rfl⟩)),
        ← `(Cleap.Bridge.GraphRead.AltsRead.num $h (A := $tA) rfl))

/-- `n - 1` for the readable statement, computed on a literal and on `t + k`. -/
def predT (t : Term) : TermElabM Term := do
  if let some n := t.raw.isNatLit? then return Syntax.mkNumLit (toString (n - 1))
  match t with
  | `($a + $b) =>
    match b.raw.isNatLit? with
    | some 1 => return a
    | some (n + 2) => `($a + $(Syntax.mkNumLit (toString (n + 1))))
    | _ => `($t - 1)
  | _ => `($t - 1)

/-- **A part of a body, read** (step G12.2): the proposition its results satisfy, `none` when it has
none (it demands a binding that always fails), and the proof that the part's graph is it (`… ↔ False`
for `none`). -/
structure PartRead where
  prop : Option Term
  pf : Term

/-- `p ∧ part`: a condition and the part it guards; `p = none` for a condition that never holds. -/
def PartRead.under (p : Option Term) (hp : Term) (r : PartRead) : TermElabM PartRead := do
  match p, r.prop with
  | none, _ => return { prop := none, pf := ← `(Cleap.Bridge.GraphRead.and_none_left $hp) }
  | _, none => return { prop := none, pf := ← `(Cleap.Bridge.GraphRead.and_none_right $(r.pf)) }
  | some p, some e => return { prop := some (← `($p ∧ $e)), pf := ← `(and_congr $hp $(r.pf)) }

/-- Two branches: the results of either; a branch without results leaves the statement. -/
def PartRead.or (a b : PartRead) : TermElabM PartRead := do
  match a.prop, b.prop with
  | some p, some q => return { prop := some (← `($p ∨ $q)), pf := ← `(or_congr $(a.pf) $(b.pf)) }
  | some p, none =>
    return { prop := some p, pf := ← `(Cleap.Bridge.GraphRead.or_none_right $(a.pf) $(b.pf)) }
  | none, q => return { prop := q, pf := ← `(Cleap.Bridge.GraphRead.or_none_left $(a.pf) $(b.pf)) }

/-- The part after a step of the reader: `h : SRead t δ v ↔ SRead t' δ' v` before the part's proof. -/
def PartRead.after (h : Term) (r : PartRead) : TermElabM PartRead :=
  return { r with pf := ← `(($h).trans $(r.pf)) }

/-- Test-only: how the reader treats a binding that always fails, for the two mutants of doc/TASK-G12.md
T2. `drop` removes it (a read of it gives a default value), `quantify` quantifies over its numbers; the
generated proof is then refused. -/
register_option logic.graph.mutantUndefined : String := {
  defValue := ""
  descr := "test-only (doc/TASK-G12.md T2): the readable graph's reader drops a binding that always \
    fails (`drop`), or quantifies over its numbers (`quantify`)" }

/-- Test-only: the mutant of doc/TASK-G13.md T5, which gives each guard its own copy of a private number. -/
register_option logic.graph.mutantSplitRead : Bool := {
  defValue := false
  descr := "test-only (doc/TASK-G13.md T5): the readable graph quantifies a guard's read of a private \
    number apart from the reads of the rest of its alternative" }

/-- The mutant's statement: in every conjunction whose left side mentions `y`, that side has its own `y`. -/
def splitReads (y : Ident) : Nat → Term → TermElabM Term
  | 0, _ => throwError "internal: a statement too deep for the mutant"
  | n + 1, p => do
    let s ← p.raw.replaceM fun s => do
      match s with
      | `($a ∧ $b) =>
        if mentions a y.getId then
          return some (← `((∃ $y:ident : Nat, $a) ∧ $(← splitReads y n b))).raw
        return none
      | _ => return none
    return ⟨s⟩

/-- **The reader of a body with private binders** (steps G9.1, G10.2, G12.1, G12.2, G12.5): the leading
binders `privs` with their statement binders, then guards, deterministic bindings, cases on a number,
choices and the result. At every step one rule of `Cleap.Bridge.GraphRead` on `SRead t δ wv`. A private
number contributes `∃ y`, a private pair `∃ y₁ y₂`, a shared choice `∃ z, (z is an alternative) ∧ …`;
a deterministic binding and one that always fails contribute no quantifier. `onNat` states the result
as a number. A case or a choice in the body is a disjunction **inside** the quantifiers of the binders
before it (steps G12.2, G13.3), so within an alternative a guard and the result read one number. -/
def readTreeF : Nat → List (PrivKind × List Ident) → List SVal → Term → Term → Ident → (onNat : Bool) → Expr →
    TermElabM (Except Refusal PartRead)
  | 0, _, _, _, _, _, _, _ => return .error (.tooDeep "a body")
  | n + 1, privs, env, δ, wv, v, onNat, e => do
    let syn (e : Expr) : TermElabM Term := Lean.Elab.Term.exprToSyntax e
    let some (k, a) ← viewTm? e | return .error (.notSource "a result")
    match k with
    | ``Cleap.Source.Tm.let_ =>
      let bnd := a[3]!
      let t := a[4]!
      let tS ← syn t
      -- The rule for a binding that always fails, and for a deterministic one.
      let undef (h : Term) : TermElabM (Except Refusal PartRead) := do
        match logic.graph.mutantUndefined.get (← getOptions) with
        | "drop" =>
          -- The binding is removed, and a read of it is a read of a default value.
          readTreeF n (privs.drop 1) (.num (Syntax.mkNumLit "0") :: env)
            (← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num 0) $δ)) wv v onNat t
        | "quantify" =>
          let z := mkIdent `z
          match ← readTreeF n (privs.drop 1) (.num ⟨z.raw⟩ :: env)
            (← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num $z) $δ)) wv v onNat t with
          | .ok { prop := some p, pf } => return .ok {
              prop := some (← `(∃ $z:ident : Nat, False ∧ $p))
              pf := ← `((Cleap.Bridge.GraphRead.sread_free_nat $tS $δ $wv).trans
                (exists_congr fun $z => $pf)) }
          | r => return r
        | _ =>
          let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons Cleap.Bridge.GraphRead.PD.bot $δ)
          match ← readTreeF n (privs.drop 1) (.bot :: env) δ' wv v onNat t with
          | .error err => return .error err
          | .ok r => return .ok (← r.after
              (← `(Cleap.Bridge.GraphRead.sread_undef $δ $h $tS $wv)))
      let det : TermElabM (Except Refusal PartRead) := do
        match ← readResultF 100000 env bnd with
        | .error err => return .error (.bindingNotValue err)
        | .ok sv =>
          let bS ← syn bnd
          let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.dev $bS $δ) $δ)
          match ← readTreeF n (privs.drop 1) (sv :: env) δ' wv v onNat t with
          | .error err => return .error err
          | .ok r => return .ok (← r.after
              (← `(Cleap.Bridge.GraphRead.sread_let_det $bS $tS rfl $δ $wv)))
      match privs with
      | [] =>
        if let some (``Cleap.Source.Tm.free, fa) ← viewTm? bnd then
          -- Step G17.2: an unknown bound here is quantified here, behind the guards in front of it. Its number is
          -- named afresh: every name in scope occurs in the environment or in the result's name.
          let some ty := fa.back? | return .error (.internal "an unknown without a type")
          let ty ← whnf ty
          let used (y : Name) : Bool := mentions δ y || mentions wv y || v.getId == y
          let taken := [`x, `y, `z, `u, `w].filter used
          if ty.isConstOf ``Cleap.Source.Ty.nat then
            let y := freshName taken [`x, `y, `z, `u, `w]
            if used y then return .error (.tooDeep "the names of the unknowns")
            return ← readTreeF n [(.freeNat, [mkIdent y])] env δ wv v onNat e
          if ← isDefEq ty (mkApp2 (mkConst ``Cleap.Source.Ty.pair) (mkConst ``Cleap.Source.Ty.nat)
              (mkConst ``Cleap.Source.Ty.nat)) then
            let some (y₁, y₂) := [(`x₁, `x₂), (`y₁, `y₂), (`z₁, `z₂), (`u₁, `u₂)].find? fun (y₁, y₂) =>
              !used y₁ && !used y₂ | return .error (.tooDeep "the names of the unknowns")
            return ← readTreeF n [(.freePair, [mkIdent y₁, mkIdent y₂])] env δ wv v onNat e
          return .error .unknownType
        match ← undefProofF (fun i => env[i]? matches some .bot) 100000 bnd with
        | some h => undef h
        | none => det
      | (.undef h, _) :: _ => undef h
      | (.det, _) :: _ => det
      | (.freeNat, [y]) :: rest =>
        let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num $y) $δ)
        let r ← match ← readTreeF n rest (.num ⟨y.raw⟩ :: env) δ' wv v onNat t with
          | .error err => return .error err
          | .ok r => pure r
        let peel ← `(Cleap.Bridge.GraphRead.sread_free_nat $tS $δ $wv)
        match r.prop with
        | some p =>
          let pf ← `(($peel).trans (exists_congr fun $y => $(r.pf)))
          -- Step A8 (H1): nothing reads the unknown, and a number exists.
          unless mentions p y.getId do
            return .ok { prop := some p,
                         pf := ← `(($pf).trans (Cleap.Bridge.A8Unused.exists_unused (P := $p) (0 : Nat))) }
          let p ← if logic.graph.mutantSplitRead.get (← getOptions) then splitReads y 1000 p else pure p
          return .ok { prop := some (← `(∃ $y:ident : Nat, $p)), pf }
        | none => return .ok { prop := none, pf := ← `(($peel).trans
            (Cleap.Bridge.GraphRead.exists_none fun $y => $(r.pf))) }
      | (.freePair, [y₁, y₂]) :: rest =>
        let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.pair
          (Cleap.Bridge.GraphRead.PD.num $y₁) (Cleap.Bridge.GraphRead.PD.num $y₂)) $δ)
        let r ← match ← readTreeF n rest (.pair (.num ⟨y₁.raw⟩) (.num ⟨y₂.raw⟩) :: env) δ' wv v onNat t with
          | .error err => return .error err
          | .ok r => pure r
        let peel ← `(Cleap.Bridge.GraphRead.sread_free_pair $tS $δ $wv)
        match r.prop with
        | some p =>
          let pf ← `(($peel).trans (exists_congr fun $y₁ => exists_congr fun $y₂ => $(r.pf)))
          if mentions p y₁.getId || mentions p y₂.getId then
            return .ok { prop := some (← `(∃ $y₁:ident $y₂:ident : Nat, $p)), pf }
          return .ok { prop := some p, pf := ← `(($pf).trans
            (Cleap.Bridge.A8Unused.exists_unused_pair (P := $p) (0 : Nat) (0 : Nat))) }
        | none => return .ok { prop := none, pf := ← `(($peel).trans
            (Cleap.Bridge.GraphRead.exists_none fun $y₁ =>
              Cleap.Bridge.GraphRead.exists_none fun $y₂ => $(r.pf))) }
      | (.choiceNat ce, [z]) :: rest =>
        let (p, w, h) ← match ← readAltsF 100000 env ce δ z with
          | .error err => return .error err
          | .ok (none, _) => return .error (.internal "a choice that always fails read as numbers")
          | .ok (some (p, w), h) => pure (p, w, h)
        let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num $z) $δ)
        let r ← match ← readTreeF n rest (.num ⟨z.raw⟩ :: env) δ' wv v onNat t with
          | .error err => return .error err
          | .ok r => pure r
        let peel ← `(Cleap.Bridge.GraphRead.sread_choice_alts (P := fun $z => $p) $δ $h $w $tS $wv)
        match r.prop with
        | some e => return .ok { prop := some (← `(∃ $z:ident : Nat, ($p) ∧ $e)),
                                 pf := ← `(($peel).trans
                                   (exists_congr fun $z => and_congr_right fun _ => $(r.pf))) }
        | none => return .ok { prop := none, pf := ← `(($peel).trans
            (Cleap.Bridge.GraphRead.exists_none fun $z =>
              Cleap.Bridge.GraphRead.and_none_right $(r.pf))) }
      | (.other, _) :: _ => return .error .unknownType
      | _ => return .error (.internal "a private binder's names")
    | ``Cleap.Source.Tm.guard =>
      let c := a[2]!
      let at_ ← match ← readAtomF 100000 env c with
        | .error err => return .error err
        | .ok at_ => pure at_
      let r ← match ← readTreeF n [] env δ wv v onNat a[3]! with
        | .error err => return .error err
        | .ok r => pure r
      let cS ← syn c
      let peel ← `(Cleap.Bridge.GraphRead.sread_guard $cS $(← syn a[3]!) rfl $δ $wv)
      let (p, hp) ← if at_.undef then
          pure (none, ← `(Cleap.Bridge.GraphRead.atom_undef $cS $δ rfl))
        else do
          let (p, hp) ← atomProp c δ at_
          pure (some p, hp)
      return .ok (← (← PartRead.under p hp r).after peel)
    | ``Cleap.Source.Tm.choice =>
      let l ← match ← readTreeF n [] env δ wv v onNat a[2]! with
        | .error err => return .error err
        | .ok r => pure r
      let r ← match ← readTreeF n [] env δ wv v onNat a[3]! with
        | .error err => return .error err
        | .ok r => pure r
      return .ok (← (← l.or r).after
        (← `(Cleap.Bridge.GraphRead.sread_choice $(← syn a[2]!) $(← syn a[3]!) $δ $wv)))
    | ``Cleap.Source.Tm.caseNat =>
      let sv ← match ← readResultF 100000 env a[2]! with
        | .error err => return .error (.caseNotValue err)
        | .ok sv => pure sv
      let (sS, zS, fS) := (← syn a[2]!, ← syn a[3]!, ← syn a[4]!)
      match sv with
      | .num t =>
        let m ← predT t
        let l ← match ← readTreeF n [] env δ wv v onNat a[3]! with
          | .error err => return .error err
          | .ok r => pure r
        let δ' ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num $m) $δ)
        let r ← match ← readTreeF n [] (.num m :: env) δ' wv v onNat a[4]! with
          | .error err => return .error err
          | .ok r => pure r
        let l ← PartRead.under (some (← `(($t : Nat) = 0))) (← `(Iff.rfl)) l
        let r ← PartRead.under (some (← `((1 : Nat) ≤ $t))) (← `(Iff.rfl)) r
        return .ok (← (← l.or r).after
          (← `(Cleap.Bridge.GraphRead.sread_case $sS $zS $fS rfl $δ $wv $t $m rfl rfl)))
      | .bot => return .ok { prop := none, pf :=
          ← `(Cleap.Bridge.GraphRead.sread_case_undef $sS $zS $fS rfl $δ $wv rfl) }
      | .suc x =>
        let xS ← x.pd
        let r ← match ← readTreeF n [] (x :: env)
            (← `(Cleap.Bridge.GraphRead.PEnv.cons $xS $δ)) wv v onNat a[4]! with
          | .error err => return .error err
          | .ok r => pure r
        return .ok (← r.after
          (← `(Cleap.Bridge.GraphRead.sread_case_suc $sS $zS $fS rfl $δ $wv $xS rfl)))
      | .pair .. => return .error .caseOnPair
    | _ =>
      let sv ← match ← readResultF 100000 env e with
        | .error err => return .error err
        | .ok sv => pure sv
      let rS ← syn e
      unless sv.full do
        return .ok { prop := none,
                     pf := ← `(Cleap.Bridge.GraphRead.sread_undef_leaf $rS rfl $δ rfl $wv) }
      let leaf ← `((Cleap.Bridge.GraphRead.sread_det $rS rfl $δ $wv).trans
        (Cleap.Bridge.GraphRead.read_leaf $rS $δ rfl $wv))
      match onNat, sv with
      | true, .num t => return .ok { prop := some (← `(($v : Nat) = $t)), pf :=
          ← `(($leaf).trans (Cleap.Bridge.GraphRead.ofNat_eq_iff $v $t)) }
      | true, _ => return .error (.internal "a number result that is not a number")
      | false, _ => return .ok { prop := some (← `($v = $(← sv.val))), pf := leaf }

/-- The number of the unknowns that a source term binds, wherever they stand. -/
def freeCount : Expr → Nat
  | .app f a => freeCount f + freeCount a
  | .lam _ _ b _ | .mdata _ b => freeCount b
  | .const c _ => if c == ``Cleap.Source.Tm.free then 1 else 0
  | _ => 0

/-- **`q.graph_iff` with several leading private binders** (step G9.1, D1, C1): the nested existential in
binding order, `∃ y₁ …, ∃ y₂ …, P ∧ v = r`, a private number contributing one number binder and a
private pair two, shared by every projection of it; the body read by `readTreeF`. U3's elimination laws
are for one private unknown and are not applied here (D1: the nested form is the readable theorem).
`none` when the body has neither two private binders to quantify nor a shared choice; with
`single := some y`, `none` when it has neither a binding that always fails (step G12.1) nor a choice or a
case under its bindings (step G13.3), and `y` names a private unknown. On the number route (step M5.1, X5) the statement is on numbers:
`selGraph … (Val.ofNat v) ↔ ∃ a, ∃ b, P ∧ v = r`. A body without results is stated `… ↔ False`. -/
def emitGraphIffNested (cmd q : Name) (route : GraphRoute) (binders : Array Ident) (input : Term)
    (env : List SVal) (resTy : Expr) (privNames : List Name) (body : Expr)
    (single : Option Name := none) : TermElabM (Option (Except Refusal IffForm)) := do
  let kinds ← match ← leadingPrivsF [] 100000 body with
    | .ok (ks, _) => pure ks
    | .error err => return some (.error err)
  let searched := kinds.filter (·.searched)
  -- Step G17.2: an unknown bound behind a guard, besides the leading ones.
  let inner := freeCount body > (kinds.filter (·.isFree)).length
  -- Step G10.2: a shared choice takes the nested form even when it is the only private binder.
  match single with
  -- Step G15.2: and so does one unknown after a deterministic binding (`let c := 2; let x := free; …`).
  | none =>
    let detFirst := match kinds with
      | .det :: ks => ks.any (·.searched)
      | _ => false
    unless searched.length ≥ 2 || detFirst || kinds.any (·.isChoice) || inner do return none
  | some _ => unless kinds.any (·.isUndef) || inner || (← branchesF 100000 body) do return none
  let privNames := match single with
    | some y => if privNames.isEmpty then List.replicate kinds.length y else privNames
    | none => privNames
  if kinds.length > privNames.length then
    -- The number route passes the names of the leading `free` bindings only (step M5.1).
    if route == .numbers then
      return some (.error .choiceNames)
    return some (.error (.internal s!"{kinds.length} private binders, {privNames.length} names"))
  let privNames := privNames.take kinds.length
  let mut used := binders.toList.map (·.getId)
  -- The statement binders of each private binder, fresh against the inputs and each other.
  let mut privBs : List (Name × PrivKind × List Ident) := []
  for (k, n) in kinds.zip privNames do
    let n := n.eraseMacroScopes
    match k with
    | .other => return some (.error .unknownType)
    | .undef _ | .det => privBs := privBs ++ [(n, k, [])]
    | .freeNat | .choiceNat .. =>
      let y := freshName used [n]
      used := y :: used
      privBs := privBs ++ [(n, k, [mkIdent y])]
    | .freePair =>
      let y₁ := freshName used [n.appendAfter "₁"]
      let y₂ := freshName (y₁ :: used) [n.appendAfter "₂"]
      used := y₂ :: y₁ :: used
      privBs := privBs ++ [(n, k, [mkIdent y₁, mkIdent y₂])]
  let v : Ident := mkIdent (freshName used [`v, `w, `val, `out])
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let mut δ : Term ← `(Cleap.Bridge.GraphRead.PEnv.nil)
  for sv in env.reverse do
    δ ← `(Cleap.Bridge.GraphRead.PEnv.cons $(← sv.pd) $δ)
  -- Step M5.1 (X5): on the number route the result is a number, and the statement is about one. A
  -- shared choice (step G10.2) and a closed request (step G11.1) keep the form on values, which
  -- `#logic_graph_decide` reads, and so does a body with nothing to quantify.
  let onNumbers := route == .numbers && !binders.isEmpty && !kinds.any (·.isChoice) &&
    !searched.isEmpty
  let wv : Term ← if onNumbers then `(Cleap.Source.Val.ofNat $v) else `($v)
  let r ← match ← readTreeF 100000 (privBs.map (·.2)) env δ wv v onNumbers body with
    | .error err => return some (.error err)
    | .ok r => pure r
  let ex ← match r.prop with
    | some p => pure p
    | none => `(False)
  let resTyS ← Lean.Elab.Term.exprToSyntax resTy
  let selV ← `(Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input $wv)
  let mut stmt : Term ← (if onNumbers then `(∀ ($v : Nat), $selV ↔ $ex)
    else `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ $ex))
  for b in binders.reverse do
    stmt ← `(∀ ($b : Nat), $stmt)
  let val ← `(fun $binders* $v => $(r.pf))
  let opts ← getOptions
  let mutant := if logic.graph.mutantSplitRead.get opts then "split" else logic.graph.mutantUndefined.get opts
  match mutant with
  | "" => addGenClaim cmd (q ++ `graph_iff) stmt val
  | m =>
    try addGenClaim cmd (q ++ `graph_iff) stmt val
    catch _ => refuseG cmd m!"the reader's mutant `{m}` states{indentD stmt}\nand its proof is refused"
  let gi := q ++ `graph_iff
  let giTy ← (·.type) <$> getConstInfo gi
  recordRead q { thm := gi, route := route, stmt := giTy, generated := true }
  Cleap.Meta.Atomic.checkpoint "readRecord"
  if r.prop.isNone then return some (.ok .empty)
  -- Step A8: an unknown nothing reads has no quantifier, and the report names it.
  let unread := privBs.filterMap fun (n, k, ys) =>
    if k.isFree && !ys.any (mentions ex ·.getId) then some n else none
  let privs := privBs.filterMap fun (n, _, ys) =>
    if ys.isEmpty || unread.contains n then none else some (toString n, ys.map (toString ·.getId))
  let form : IffForm := if onNumbers then .nestedNat privs else if privs.isEmpty then .plain else .nested privs
  return some (.ok (if unread.isEmpty then form else .unread (unread.map toString) form))

/-- What a guard says of the private unknown `y`, for the selection law (steps M4.2, M5.5). -/
inductive GuardSide where
  /-- `L ≤ y`. -/
  | lower (l : Term)
  /-- `y ≤ U`. -/
  | upper
  /-- It does not mention `y`. -/
  | other

/-- **The guards by side** (step M4.2, X5): `none` where one mentions `y` in another way than a lower
bound `L ≤ y` (`y` alone on the right) or an upper bound `y ≤ U` (`y` alone on the left). -/
def guardSides (y : Name) (items : List Item) : TermElabM (Option (List GuardSide)) := do
  let mut out : List GuardSide := []
  for it in items do
    let .guard _ _ a := it | continue
    let ys := a.ts.filter fun (_, _, t) => mentions t y
    if ys.isEmpty then
      out := out ++ [.other]
      continue
    unless a.le do return none
    let [(_, cv, t)] := ys | return none
    unless t.raw.isIdent && t.raw.getId == y do return none
    let others := a.ts.filter fun (_, _, t) => !mentions t y
    if cv == -1 && others.all (fun (_, c, _) => c > 0) && a.kv ≥ 0 then
      let pos := others.map fun (_, c, t) => (c.toNat, t)
      out := out ++ [.lower (← sumNT pos a.kv.toNat)]
    else if cv == 1 && others.all (fun (_, c, _) => c < 0) && a.kv ≤ 0 then
      out := out ++ [.upper]
    else return none
  return some out

/-- The lower bounds among the sides, in order. -/
def lowerBounds (sides : List GuardSide) : List Term :=
  sides.filterMap fun | .lower l => some l | _ => none

/-- **The selection law's lower endpoint, symbolically** (step M4.2, X5): the largest lower bound, `0`
without one. -/
def lowerEndOf : List Term → TermElabM Term
  | [] => return Syntax.mkNumLit "0"
  | l :: ls => ls.foldlM (fun acc l' => `(max $acc $l')) l

/-- **`q.graph_iff`** (U1.4, U2, U3): emitted when the body is in the fragment, with the form it took;
otherwise the reason. `binders` are the statement's binders over `Nat` (source order), `input` the
decoded input of `selGraph`, `env` the inputs as symbolic values (innermost first), `resTy` the
result's source type, `route` the route recorded with the theorem (E10.1), `privName` the user's
name of a private unknown, if the query has one.

The forms. Without a private unknown: `selGraph … v ↔ P ∧ v = r` (U1). With one number unknown `y`:
* the result is `y` (D6): on numbers, `selGraph … (Val.ofNat v) ↔ P[v/y]` (`point_elim`);
* the result is `y + k` (U3.1, L1): on numbers, `… ↔ k ≤ v ∧ P[v - k/y]` (`shift_elim`);
* a guard `y + A = B` (U3.2, L2): `… ↔ A ≤ B ∧ P[B - A/y] ∧ v = r[B - A/y]` (`subst_elim`; no premise
  for `y = B`, `subst_elim0`), the equation itself dropped;
* otherwise the existential form `… ↔ ∃ y : Nat, P ∧ v = r` (D4, D5), labelled; an equation in `y`
  outside L2's shape is L3's case and labelled so.
With a private pair of numbers `p` (U3.3, L5): `… ↔ ∃ p₁ p₂ : Nat, P ∧ v = r`, every projection of
`p` reading the same two numbers (`read_free_pair`). -/
def emitGraphIff (cmd q : Name) (route : GraphRoute) (binders : Array Ident) (input : Term)
    (env : List SVal) (resTy : Expr) (privName : Name := `y) (privNames : List Name := [])
    : TermElabM (Except Refusal IffForm) := do
  let some body := (← getConstInfo (q ++ `body)).value? | return .error (.internal "no body")
  let body ← withTransparency .all <| reduce body
  let used := binders.toList.map (·.getId)
  -- Step G9.1 (D1): two or more leading private binders, on the routes that pass their names.
  -- Step G10.2: one name is enough when the binder is a shared choice (the nested form decides).
  let nested (single : Option Name) :=
    emitGraphIffNested cmd q route binders input env resTy privNames body single
  if privNames.length ≥ 1 then
    if let some r ← nested none then return r
  let y : Ident := mkIdent (if used.contains privName then freshName used [privName] else privName)
  let y₁ : Ident := mkIdent (freshName (y.getId :: used) [privName.appendAfter "₁"])
  let y₂ : Ident := mkIdent (freshName (y₁.getId :: y.getId :: used) [privName.appendAfter "₂"])
  let v : Ident := mkIdent (freshName (y₂.getId :: y₁.getId :: y.getId :: used)
    [`v, `w, `val, `out])
  let br ← match ← readBody env ⟨y.raw⟩ body (⟨y₁.raw⟩, ⟨y₂.raw⟩) with
    | .error e =>
      -- Steps G12.1, G13.3: a body that demands a binding that always fails, or that chooses, has a
      -- reading by branches.
      if let some r ← nested (some privName) then return r
      return .error e
    | .ok br => pure br
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let mut δ : Term ← `(Cleap.Bridge.GraphRead.PEnv.nil)
  for sv in env.reverse do
    δ ← `(Cleap.Bridge.GraphRead.PEnv.cons $(← sv.pd) $δ)
  let bodyS ← Lean.Elab.Term.exprToSyntax body
  let restS ← Lean.Elab.Term.exprToSyntax br.rest
  let resTyS ← Lean.Elab.Term.exprToSyntax resTy
  let leafVal (w : Term) : Term → Term → TermElabM Term := fun δ' r =>
    `(Cleap.Bridge.GraphRead.read_leaf $r $δ' rfl $w)
  let selV ← `(Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input $v)
  let δy ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.num $y) $δ)
  -- The atoms with `y` replaced by the term `e`: the reader run again at `e`.
  let propsAt (e : Term) (skip : Option Nat := none) : TermElabM (Except Refusal (List Term × SVal)) := do
    match ← readBody env e body with
    | .error err => return .error (.internal s!"{err}")
    | .ok b => return .ok (← guardProps δ b.items skip, b.resV)
  -- U3.2: the first guard in L2's shape, as (item index, operand index).
  let solve? : Option (Nat × Nat) := br.items.zipIdx.findSome? fun (it, j) =>
    match it with
    | .guard _ _ a => (solvableAt y.getId a).map (j, ·)
    | .bind .. => none
  let l3 := br.items.any fun
    | .guard _ _ a => unsolvedEq y.getId a
    | .bind .. => false
  let (stmt, val, form) ← if !br.priv then do
      let (props, chain) ← chainOf v δ br.items br.res (leafVal v)
      let rhs ← conjT props (← `($v = $(← br.resV.val)))
      pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ $rhs),
        ← `(fun $binders* $v => (Cleap.Bridge.GraphRead.read_det $bodyS rfl $δ $v).trans $chain),
        IffForm.plain)
    else if br.privPair then do
      -- U3.3: two numbers, one pair in the environment.
      let δp ← `(Cleap.Bridge.GraphRead.PEnv.cons (Cleap.Bridge.GraphRead.PD.pair
        (Cleap.Bridge.GraphRead.PD.num $y₁) (Cleap.Bridge.GraphRead.PD.num $y₂)) $δ)
      let (props, chain) ← chainOf v δp br.items br.res (leafVal v)
      let rhs ← conjT props (← `($v = $(← br.resV.val)))
      let pf ← `((Cleap.Bridge.GraphRead.read_free_pair $restS rfl $δ $v).trans
          (exists_congr fun $y₁ => exists_congr fun $y₂ => $chain))
      if mentions rhs y₁.getId || mentions rhs y₂.getId then
        pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ ∃ $y₁:ident $y₂:ident : Nat, $rhs),
          ← `(fun $binders* $v => $pf),
          IffForm.pairExist (toString y₁.getId) (toString y₂.getId))
      else
        pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ $rhs),
          ← `(fun $binders* $v => ($pf).trans
            (Cleap.Bridge.A8Unused.exists_unused_pair (P := $rhs) (0 : Nat) (0 : Nat))),
          IffForm.unread [toString privName] .plain)
    else if br.resIsPriv then do
      -- D6: the result is the private unknown; the statement on numbers, `y` removed.
      let wv ← `(Cleap.Source.Val.ofNat $v)
      let leaf : Term → Term → TermElabM Term := fun δ' r =>
        `((Cleap.Bridge.GraphRead.read_leaf $r $δ' rfl $wv).trans
          (Cleap.Bridge.GraphRead.ofNat_eq_iff $v $y))
      let (propsY, chain) ← chainOf wv δy br.items br.res leaf
      let propsV ← match ← propsAt ⟨v.raw⟩ with
        | .error e => return .error e
        | .ok (ps, _) => pure ps
      pure (← `(∀ ($v : Nat),
          Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input (Cleap.Source.Val.ofNat $v) ↔
            $(← conjET propsV)),
        ← `(fun $binders* $v =>
          ((Cleap.Bridge.GraphRead.read_free $restS rfl $δ $wv).trans
            (exists_congr fun $y => $chain)).trans
          (Cleap.Bridge.GraphRead.point_elim (fun $y => [$(propsY.toArray),*]) $v)),
        IffForm.point)
    else if let some k := shiftOf y.getId br.resV then do
      -- U3.1, L1: the result is `y + k`; on numbers, with the lower bound `k ≤ v`.
      let kS : Term := Syntax.mkNumLit (toString k)
      let wv ← `(Cleap.Source.Val.ofNat $v)
      let resT ← match br.resV with
        | .num t => pure t
        | .pair .. | .bot | .suc _ => return .error (.internal "a shifted pair")
      let leaf : Term → Term → TermElabM Term := fun δ' r =>
        `((Cleap.Bridge.GraphRead.read_leaf $r $δ' rfl $wv).trans
          (Cleap.Bridge.GraphRead.ofNat_eq_iff $v $resT))
      let (propsY, chain) ← chainOf wv δy br.items br.res leaf
      let propsV ← match ← propsAt (← `($v - $kS)) with
        | .error e => return .error e
        | .ok (ps, _) => pure ps
      pure (← `(∀ ($v : Nat),
          Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input (Cleap.Source.Val.ofNat $v) ↔
            $(← conjET ((← `(($kS : Nat) ≤ $v)) :: propsV))),
        ← `(fun $binders* $v =>
          ((Cleap.Bridge.GraphRead.read_free $restS rfl $δ $wv).trans
            (exists_congr fun $y => $chain)).trans
          (Cleap.Bridge.GraphRead.shift_elim (fun $y => [$(propsY.toArray),*]) $kS $v)),
        IffForm.shift k)
    else if let some kT := offsetOf y.getId br.resV then do
      -- Step M4.3, X7: the result is `y + k` for a public term `k`; on numbers, with `k ≤ v` (X8).
      let wv ← `(Cleap.Source.Val.ofNat $v)
      let resT ← match br.resV with
        | .num t => pure t
        | .pair .. | .bot | .suc _ => return .error (.internal "an offset pair")
      let leaf : Term → Term → TermElabM Term := fun δ' r =>
        `((Cleap.Bridge.GraphRead.read_leaf $r $δ' rfl $wv).trans
          (Cleap.Bridge.GraphRead.ofNat_eq_iff $v $resT))
      let (propsY, chain) ← chainOf wv δy br.items br.res leaf
      let propsV ← match ← propsAt (← `($v - $kT)) with
        | .error e => return .error e
        | .ok (ps, _) => pure ps
      let kTxt := toString (← PrettyPrinter.ppTerm kT)
      pure (← `(∀ ($v : Nat),
          Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input (Cleap.Source.Val.ofNat $v) ↔
            $(← conjET ((← `(($kT : Nat) ≤ $v)) :: propsV))),
        ← `(fun $binders* $v =>
          ((Cleap.Bridge.GraphRead.read_free $restS rfl $δ $wv).trans
            (exists_congr fun $y => $chain)).trans
          (Cleap.Bridge.GraphRead.shift_elim (fun $y => [$(propsY.toArray),*]) $kT $v)),
        IffForm.offset kTxt)
    else if let some (j, i) := solve? then do
      -- U3.2, L2: the guard `y + X = Z` at item `j`; `y := Z - X` (or `Z`), premise `X ≤ Z` kept.
      let (propsY, chain) ← chainOf v δy br.items br.res (leafVal v) (solve? := some (j, i))
      let some (.guard c _ a) := br.items[j]? | return .error (.internal "no guard to solve")
      let sv ← atomSolve c δy a i
      let gi := (br.items.take j).countP fun | .guard .. => true | .bind .. => false
      let pre := propsY.take gi
      let post := propsY.drop (gi + 1)
      let e ← if sv.xZero then pure sv.Z else `($(sv.Z) - $(sv.X))
      let (propsE, resE) ← match ← propsAt e (some j) with
        | .error err => return .error err
        | .ok r => pure r
      let rhsE ← conjT propsE (← `($v = $(← resE.val)))
      let premise ← `(($(sv.X) : Nat) ≤ $(sv.Z))
      let rhs ← if sv.xZero then pure rhsE else `($premise ∧ $rhsE)
      let R ← conjT post (← `($v = $(← br.resV.val)))
      let law ← if sv.xZero then
          `(Cleap.Bridge.GraphRead.subst_elim0 (fun $y => [$(pre.toArray),*]) (fun $y => $R) $(sv.Z))
        else
          `(Cleap.Bridge.GraphRead.subst_elim (fun $y => [$(pre.toArray),*]) (fun $y => $R)
            $(sv.X) $(sv.Z))
      let pp (t : Term) : TermElabM String := do
        return toString (← PrettyPrinter.ppTerm t)
      let eqnTxt ← pp sv.prop
      let premTxt ← if sv.xZero then pure none
        else pure (some s!"{← pp sv.X} ≤ {← pp sv.Z}")
      pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ $rhs),
        ← `(fun $binders* $v =>
          ((Cleap.Bridge.GraphRead.read_free $restS rfl $δ $v).trans
            (exists_congr fun $y => $chain)).trans $law),
        IffForm.subst eqnTxt premTxt)
    else do
      let (props, chain) ← chainOf v δy br.items br.res (leafVal v)
      let rhs ← conjT props (← `($v = $(← br.resV.val)))
      let pf ← `((Cleap.Bridge.GraphRead.read_free $restS rfl $δ $v).trans
          (exists_congr fun $y => $chain))
      if mentions rhs y.getId then
        pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ ∃ $y:ident : Nat, $rhs),
          ← `(fun $binders* $v => $pf), IffForm.exist l3)
      else
        -- Step A8 (H1): nothing reads the unknown, and a number exists.
        pure (← `(∀ ($v : Cleap.Source.Val $resTyS), $selV ↔ $rhs),
          ← `(fun $binders* $v => ($pf).trans (Cleap.Bridge.A8Unused.exists_unused (P := $rhs) (0 : Nat))),
          IffForm.unread [toString y.getId] .plain)
  let mut stmt := stmt
  for b in binders.reverse do
    stmt ← `(∀ ($b : Nat), $stmt)
  addGenClaim cmd (q ++ `graph_iff) stmt val
  -- E10.1 (A1): the record the evidence requests read; a test hook injects a failure after it (T3).
  let gi := q ++ `graph_iff
  let giTy ← (·.type) <$> getConstInfo gi
  recordRead q { thm := gi, route := route, stmt := giTy, generated := true }
  Cleap.Meta.Atomic.checkpoint "readRecord"
  -- Step M4.2 (X5): readable existence on numbers, from the selection law's lower endpoint and
  -- `q.graph_iff`: a result exists exactly when the guards hold at the endpoint, and the result at the
  -- endpoint is one. The arithmetic between the two readable predicates is decided by `omega`
  -- (Classical-free: hypotheses and atomic goals only).
  let onNat := form.onNat
  if onNat && binders.size > 0 then
    if let some sides ← guardSides y.getId br.items then
      let lows := lowerBounds sides
      let lo ← lowerEndOf lows
      if let .ok (psE, .num wT) ← propsAt lo then
        -- Step M5.5 (X9): the guards at the endpoint, without the conjuncts that follow from its
        -- being the largest lower bound: a lower bound says nothing there, and `max k l ≤ U` is
        -- `k ≤ U ∧ l ≤ U`; without a lower bound the endpoint is `0`, below every `U`.
        let mut atLow : List (List Term) := []
        for l in lows do
          if let .ok (ps, _) ← propsAt l then atLow := atLow ++ [ps]
        let mut ps : List Term := []
        for (sd, j) in sides.zipIdx do
          match sd with
          | .lower _ => pure ()
          | .upper => ps := ps ++ atLow.filterMap (·[j]?)
          | .other => ps := ps ++ (psE[j]?).toList
        let giI := mkCIdent gi
        let rhs ← conjET ps
        let mut stE ← `((∃ $v:ident : Nat, Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input
            (Cleap.Source.Val.ofNat $v)) ↔ $rhs)
        for b in binders.reverse do
          stE ← `(∀ ($b : Nat), $stE)
        -- `omega` on atoms and conjunctions only (`and_intros` first): on an `↔` or a conjunction
        -- goal its proof uses `Classical.choice`, which the axiom policy refuses.
        let valE ← `(fun $binders* => Iff.intro
          (fun hex => Exists.elim hex fun $v h => by
            have hh := ($giI $binders* $v).mp h
            and_intros <;> first | trivial | omega)
          (fun h => Exists.intro $wT (($giI $binders* $wT).mpr
            (by and_intros <;> first | trivial | omega))))
        let mut stW ← `($rhs → Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) $input
            (Cleap.Source.Val.ofNat $wT))
        for b in binders.reverse do
          stW ← `(∀ ($b : Nat), $stW)
        let valW ← `(fun $binders* h => ($giI $binders* $wT).mpr
          (by and_intros <;> first | trivial | omega))
        -- Where `omega` does not decide the step (outside the law's shape), nothing is emitted and
        -- the report has no line for it.
        try
          addGenClaim cmd (q ++ `exists_iff) stE valE
          addGenClaim cmd (q ++ `endpoint_mem) stW valW
        catch _ => pure ()
  return .ok form

/-- **A claim rewritten through `q.graph_iff`** (U1.4, G2): `src`'s statement with its graph
(`selGraph …`, or `numGraph …`, as conclusion or as the hypothesis that holds it) replaced by the
readable predicate, proved by `src` and the equivalence. Returns whether it was emitted. -/
def emitRead (cmd gi src tgt : Name) : TermElabM Unit := do
  let sTy ← inferType (mkConst src)
  let (ty, val) ← forallTelescope sTy fun ys concl => do
    -- The conclusion is the graph (soundness): `.mp`.
    let (ms, _, gBody) ← forallMetaTelescope (← inferType (mkConst gi))
    let some (lhs, rhs) := gBody.iff? | throwError "internal: `{gi}` is not an equivalence"
    if ← isDefEq lhs concl then
      let rhs ← instantiateMVars rhs
      let ms ← ms.mapM instantiateMVars
      let pf := mkApp3 (mkConst ``Iff.mp) (← instantiateMVars lhs) rhs (mkAppN (mkConst gi) ms)
      return (← mkForallFVars ys rhs, ← mkLambdaFVars ys (mkApp pf (mkAppN (mkConst src) ys)))
    -- The last hypothesis is the graph (coverage): `.mpr`.
    let some h := ys.back? | throwError "internal: `{src}` has no hypothesis"
    let (ms, _, gBody) ← forallMetaTelescope (← inferType (mkConst gi))
    let some (lhs, rhs) := gBody.iff? | throwError "internal: `{gi}` is not an equivalence"
    unless ← isDefEq lhs (← inferType h) do
      throwError "internal: `{src}` neither concludes nor assumes the graph of `{gi}`"
    let rhs ← instantiateMVars rhs
    let ms ← ms.mapM instantiateMVars
    let lhs ← instantiateMVars lhs
    let ys' := ys.pop
    withLocalDeclD `h rhs fun h' => do
      let pf := mkApp4 (mkConst ``Iff.mpr) lhs rhs (mkAppN (mkConst gi) ms) h'
      let val := mkApp (mkAppN (mkConst src) ys') pf
      return (← mkForallFVars (ys'.push h') concl, ← mkLambdaFVars (ys'.push h') val)
  addGenThm cmd tgt ty val

/-- Whether the readable theorem `gi` is stated on numbers (D6: its value binder is a `Nat`). -/
def graphOnNat (gi : Name) : MetaM Bool := do
  forallTelescope (← inferType (mkConst gi)) fun ys _ => do
    match ys.back? with
    | some y => return (← inferType y).isConstOf ``Nat
    | none => return false

/-- **A claim read through a `q.graph_iff` stated on numbers** (U2, D7). Soundness (the graph
`G w` is the conclusion): the conclusion becomes `∃ n, w = Val.ofNat n ∧ R n`, by `read_sound_nat`
(the graph admits only total values, so `w` is a numeral). Coverage (the graph is the last
hypothesis, of the value bound just before it): the value becomes `Val.ofNat n` for a number `n`,
and the hypothesis `R n`, by the equivalence's `.mpr`. -/
def emitReadNat (cmd gi src tgt : Name) : TermElabM Unit := do
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let sTy ← inferType (mkConst src)
  -- `R` and the equivalence at the inputs fixed by unifying the graph's instance with `g n`.
  let instAt (g : Expr) (n : Expr) : MetaM (Expr × Expr) := do
    let (ms, _, gBody) ← forallMetaTelescope (← inferType (mkConst gi))
    let some (lhs, _) := gBody.iff? | throwError "internal: `{gi}` is not an equivalence"
    unless ← isDefEq ms.back! n do throwError "internal: `{gi}`'s value binder"
    unless ← isDefEq lhs g do
      throwError "internal: `{src}`'s graph is not an instance of `{gi}`"
    let ms ← ms.mapM instantiateMVars
    let gBody ← instantiateMVars gBody
    return (gBody, mkAppN (mkConst gi) ms)
  let (ty, val) ← forallTelescope sTy fun ys concl => do
    let some w := (concl.getAppArgs.back?) | throwError "internal: `{src}`'s conclusion"
    if concl.getAppFn.constName? == some ``Cleap.Bridge.Graph.numGraph ||
        concl.getAppFn.constName? == some ``Cleap.Bridge.Graph.selGraph then
      -- Soundness.
      let G ← mkLambdaFVars #[w] concl
      let (R, hg) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let (gBody, pf) ← instAt (G.beta #[mkApp (mkConst ``Cleap.Source.Val.ofNat) n]) n
        let some (_, rhs) := gBody.iff? | throwError "internal"
        return (← mkLambdaFVars #[n] rhs, ← mkLambdaFVars #[n] pf)
      let hT ← withLocalDeclD `w (mkApp (mkConst ``Cleap.Source.Val) natTy) fun w' => do
        withLocalDeclD `h (G.beta #[w']) fun h => do
          let hTy ← whnf (← inferType h)
          unless hTy.isAppOfArity ``And 2 do throwError "internal: `{src}`'s graph is not `Total ∧ …`"
          mkLambdaFVars #[w', h] (mkApp3 (mkConst ``And.left) hTy.appFn!.appArg! hTy.appArg! h)
      let newConcl ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        mkLambdaFVars #[n] (← mkAppM ``And
          #[← mkEq w (mkApp (mkConst ``Cleap.Source.Val.ofNat) n), R.beta #[n]])
      let ex ← mkAppM ``Exists #[newConcl]
      let pf := mkAppN (mkConst ``Cleap.Bridge.GraphRead.read_sound_nat) #[G, R, hT, hg, w,
        mkAppN (mkConst src) ys]
      return (← mkForallFVars ys ex, ← mkLambdaFVars ys pf)
    -- Coverage: `… (w : Val .nat), G w → C`.
    unless ys.size ≥ 2 do throwError "internal: `{src}` has no graph hypothesis"
    let h := ys.back!
    let w := ys[ys.size - 2]!
    let pre := ys.extract 0 (ys.size - 2)
    withLocalDeclD (← w.fvarId!.getUserName) (mkConst ``Nat) fun n => do
      let wn := mkApp (mkConst ``Cleap.Source.Val.ofNat) n
      let num := (← inferType h).replaceFVar w wn
      let (gBody, pf) ← instAt num n
      let some (_, rhs) := gBody.iff? | throwError "internal"
      withLocalDeclD `h rhs fun h' => do
        let hg := mkApp4 (mkConst ``Iff.mpr) num rhs pf h'
        let val := mkApp (mkApp (mkAppN (mkConst src) pre) wn) hg
        let concl' := concl.replaceFVar w wn
        return (← mkForallFVars (pre ++ #[n, h']) concl', ← mkLambdaFVars (pre ++ #[n, h']) val)
  addGenThm cmd tgt ty val

/-- The name of `src` read through `q.graph_iff`: `q.soundAt` ↦ `q.soundAtRead`,
`q.coversAt_at.S` ↦ `q.coversAtRead_at.S`. -/
def readName (q src : Name) : Name :=
  if src == q ++ `soundAt then q ++ `soundAtRead
  else if src == q ++ `coversAt then q ++ `coversAtRead
  else match src.replacePrefix (q ++ `coversAt_at) (q ++ `coversAtRead_at) with
    | n => n

/-- When a readable theorem is **recorded** for `q` (A1: the generated `q.graph_iff`, or a registered
alternative), emits `src` read through it (`readName q src`) and returns the line of the short
report; otherwise nothing. A declaration named `q.graph_iff` without a record is not consulted. The
record's route must be the request's (`route`): one `#logic_graph` writes both. -/
def emitReadIf (cmd q : Name) (route : GraphRoute) (src : Name) (what : String) :
    TermElabM (Option (Name × MessageData)) := do
  let some r ← readRecord? q | return none
  -- Invariants of the record (assertions: a failure is the generator's bug, not the user's).
  unless r.route == route do
    refuseG cmd m!"internal: the readable theorem `{r.thm}` of `{q}` is recorded for the route \
      {repr r.route}, the request is on {repr route}"
  let some ci := (← getEnv).find? r.thm
    | refuseG cmd m!"internal: the recorded readable theorem `{r.thm}` of `{q}` is not in the environment"
  unless ci.type == r.stmt do
    refuseG cmd m!"internal: the readable theorem `{r.thm}` of `{q}` no longer has its recorded statement"
  let tgt := readName q src
  if (← getEnv).contains tgt then
    refuseG cmd m!"`{tgt}` already exists; the generator does not overwrite or reuse it"
  if ← graphOnNat r.thm then emitReadNat cmd r.thm src tgt else emitRead cmd r.thm src tgt
  return some (tgt, m!"\n  {MessageData.ofConstName tgt}: {what}, read through \
    {MessageData.ofConstName r.thm}")

/-- The result type `a` of the open term `q.body : Tm Γ a`. -/
def bodyResTy (q : Name) : MetaM Expr := do
  let ty ← whnf (← inferType (mkConst (q ++ `body)))
  return ty.appArg!

/-- The report's line on `q.graph_iff`: the readable predicate, labelled with its form, or why
there is none. -/
def graphIffLine (q : Name) (input : String) (r : Except Refusal IffForm) : MetaM MessageData := do
  match r with
  | .error why => return m!"{MessageData.ofConstName (q ++ `graph_iff)}: not generated: the body is not a guard of atoms over \
      the public input with a result built from it ({why}); the claims stay over the source term"
  | .ok form =>
    let ty ← inferType (mkConst (q ++ `graph_iff))
    forallTelescope ty fun ys body => do
      let v ← match ys.back? with
        | some y => pure (toString (← y.fvarId!.getUserName))
        | none => pure "v"
      let rhs := match body.iff? with | some (_, r) => r | none => body
      let txt := toString (← withOptions (fun o => o.setBool `pp.fieldNotation false) (ppExpr rhs))
      -- U2, U3: the form, labelled.
      let rec noteOf (form : IffForm) : String := match form with
        | .plain => ""
        | .unread ys f =>
          let names := ", ".intercalate (ys.map (s!"`{·}`"))
          let what := if ys.length == 1 then "is never used: its type has a value, so it leaves"
            else "are never used: their types have values, so they leave"
          s!"{noteOf f} ({names} {what} the statement)"
        | .exist false => " (the existential form: the private unknown is not the result, so it \
            stays quantified)"
        | .exist true => " (the existential form: an equation in the private unknown with a \
            coefficient other than one, or with the unknown on both sides, is not solved, since \
            that needs divisibility and sign reasoning; the unknown stays quantified)"
        | .point => " (on numbers: the private unknown is the result, removed by the one-point rule)"
        | .shift k => s!" (on numbers: the result is the private unknown plus {k}, removed by the \
            shift law; the lower bound {k} ≤ {v} is part of the graph)"
        | .offset k => s!" (on numbers: the result is the private unknown plus the public {k}, \
            removed by the offset law, the shift law at a public {k}; the lower bound {k} ≤ {v} is \
            part of the graph)"
        | .subst eqn none => s!" (the private unknown is fixed by a guard, solved as {eqn}, and \
            substituted)"
        | .subst eqn (some prem) => s!" (the private unknown is fixed by a guard, solved as {eqn}, \
            and substituted; the premise {prem} says that the substituted term is a number)"
        | .pairExist y₁ y₂ => s!" (the existential form: the private pair contributes two numbers, \
            {y₁} and {y₂}, shared by every projection of it)"
        | .empty | .nestedNat [] => ""
        | .nested ps | .nestedNat ps =>
          let each := ps.map fun (n, ys) => match ys with
            | [y] => if y == n then y else s!"{n} as {y}"
            | ys => s!"the pair {n} as {", ".intercalate ys}, shared by its projections"
          s!" ({if form.onNat then "on numbers: " else ""}nested existentials in binding order, one per \
            private binder: {", ".intercalate each}; step G9.1)"
      let note := noteOf form
      let onNat := form.onNat
      let what := if onNat then "the number" else "the result"
      let line := if form matches .empty then
          m!"{MessageData.ofConstName (q ++ `graph_iff)}: {atInput input}no result is in the graph: \
            every one would need the value of a binding that always fails"
        else m!"{MessageData.ofConstName (q ++ `graph_iff)}: {atInput input}{what} {v} \
        is in the graph exactly when {txt.replace "Cleap.Source." ""}{note}"
      -- Step M4.2 (X5): readable existence, when it was generated.
      let ex := q ++ `exists_iff
      unless (← getEnv).contains ex do return line
      let exTy ← inferType (mkConst ex)
      forallTelescope exTy fun _ b => do
        let cond := match b.iff? with | some (_, r) => r | none => b
        let ctxt := toString (← withOptions (fun o => o.setBool `pp.fieldNotation false) (ppExpr cond))
        let em := q ++ `endpoint_mem
        let wtxt ← if (← getEnv).contains em then
            forallTelescope (← inferType (mkConst em)) fun _ b => do
              let w := b.appArg!
              let w := if w.isAppOfArity ``Cleap.Source.Val.ofNat 1 then w.appArg! else w
              pure (toString (← ppExpr w))
          else pure "?"
        let when := if ctxt == "True" then "at every input (the guards hold at the lower endpoint of the \
            private unknown's interval whatever the input)" else s!"exactly when {ctxt.replace "Cleap.Source." ""} (the selection law: the \
            guards at the lower endpoint of the private unknown's interval)"
        return m!"{line}\n{MessageData.ofConstName ex}: {atInput input}a result exists {when}; \
          {MessageData.ofConstName em}: there the result {wtxt} is one"

/-- The statement binders of the public inputs: the source's names of the leading unknowns. -/
def inputIdents (q : Name) (pos : List Nat) : MetaM (List Ident) := do
  let names ← leadingUnknowns q
  return pos.map fun j => mkIdent ((names[j]?.getD `x).eraseMacroScopes)

/-- `(Val.ofNat x, Val.ofNat y, ())`: the decoded public input of a number query. -/
def numInput (xs : List Ident) : TermElabM Term := do
  let mut t : Term ← `(())
  for x in xs.reverse do t ← `((Cleap.Source.Val.ofNat $x, $t))
  return t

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
def runGraph (q : Name) (xs : Array Name) : TermElabM Report := do
  for n in graphNames q xs.size do
    if (← getEnv).contains n then
      refuseG graphCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let named ← publicPositions q xs
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let target ← prepare q src
  let gen : Gen := { pred := target.pred, roots := target.roots, log := ← IO.mkRef #[] }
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
        -- Step G10.4 (Y7): the unifier runs only on a value without metavariables (inside
        -- `!v.hasMVar && (← …)` it would run first, and could assign them).
        unless v.hasMVar do
          if ← withAtLeastTransparency .default <| isDefEq v (toExpr root) then
            refuseG graphCmd m!"the root {root} of `{x}` is also the root of the allocation at \
              {toString k}"
    pubs := pubs ++ [{ name := x, pos := j, root }]
  let pos := pubs.map (·.pos)
  -- Step G11.1 (Y2): with no public binder nothing is opened.
  let (Q, pf) ← openSel ((pos.getLast?.map (· + 1)).getD 0) src pos 0
  -- The open term, in constructor form (the renamings of the private binders evaluated), a
  -- recursion that steps by two folded back (step A8).
  let Qv ← foldRecTwo (← withTransparency .all <| reduce Q)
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
  -- U1.4: the readable graph, when the body is in the fragment.
  let xs ← inputIdents q pos
  let input ← numInput xs
  let env := (xs.map fun (x : Ident) => SVal.num ⟨x.raw⟩).reverse
  let privName := ((← leadingUnknowns q).toList.zipIdx.find? fun (_, j) => j ∉ pos).map
    (·.1.eraseMacroScopes) |>.getD `y
  -- Every private binding's name, in binding order, for the nested form: two or more private unknowns
  -- (step M5.1), a shared choice among the leading bindings (step G11.2 over G10.2), or a closed
  -- request. With one private unknown the number route's forms are unchanged.
  let privs := (← leadingBinders q).toList.zipIdx.filterMap fun (n, j) => if j ∈ pos then none else some n
  -- Every private unknown counts, also one after a deterministic binding (step G12.5).
  let onePriv := ((← leadingClasses q).toList.zipIdx.filter fun (b, j) =>
    b.kind matches .free _ && j ∉ pos).length < 2
  let privNames ← if (← leadingChoices q).isEmpty && !pos.isEmpty && onePriv then pure [] else pure privs
  let iffR ← emitGraphIff graphCmd q .numbers xs.toArray input env (← bodyResTy q) privName privNames
  let iffLine ← graphIffLine q (", ".intercalate (xs.map (toString ·.getId))) iffR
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
  return {
    short := (← graphShort q (pubs.map fun pb => (pb.name, pb.pos))) ++ m!"\n" ++ iffLine,
    long := m!"#logic_graph {q}: {pubs.length} public binder(s), in source order (the order of the \
    public environment):{MessageData.joinSep lines ""}\n\
    private leading unknowns: {privs}\n\
    names: read off the binders of `{`LogicSkel ++ q}`, as the elaborator recorded them; positions \
    and roots are checked by the kernel (`{q ++ `opened}`, `{q ++ `pubsTyped}`){hygLine}\n\
    {iffLine}\n\
    added: {graphNames q pubs.length ++ (if iffR matches .ok _ then [q ++ `graph_iff] else []) ++
      (if (← getEnv).contains (q ++ `exists_iff) then [q ++ `exists_iff, q ++ `endpoint_mem] else [])}" }

/-! ## The shared set-up of the second and third requests -/

/-- What the evidence requests share: the source, the shared target, the public binders (read off
the data `q.pubs`, S2), the hoisted term and its roots. -/
structure Setup where
  src : Expr
  target : Target
  pubs : List PubBinder
  /-- The open term, and the term its proofs are built about (step A6, Z1). -/
  body : Predicted
  /-- `body` under its public unknowns, for positions and messages. -/
  hoisted : Predicted
  roots : Roots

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
  let body ← predictedOf body
  let mut hoisted := body
  for i in (List.range pubs.length).reverse do
    let ctxI ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate i natTy)
    let free ← mkAppOptM ``Cleap.Source.Tm.free #[some ctxI, some natTy]
    hoisted := { hoisted with
      orig := ← mkAppM ``Cleap.Source.Tm.let_ #[free, hoisted.orig]
      term := ← mkAppM ``Cleap.Source.Tm.let_ #[free, hoisted.term] }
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
def runSound (q : Name) : TermElabM Report := do
  for n in soundNames q do
    if (← getEnv).contains n then
      refuseG soundCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let st ← setup soundCmd q
  let missing := ([`good, `typed].map (q ++ ·)).filter (!(← getEnv).contains ·)
  unless missing.isEmpty do
    refuseG soundCmd m!"missing {missing}: the query's generated goodness and typing{← ownerHint q}"
  let logS : RuleLog ← IO.mkRef #[]
  let gen : Gen := { pred := st.hoisted, roots := st.roots, log := logS }
  let natTy := mkConst ``Cleap.Source.Ty.nat
  let nilCtx := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Source.Ty)
  let ctxN ← mkListLit (mkConst ``Cleap.Source.Ty) (List.replicate st.pubs.length natTy)
  let (sndTy, sndVal) ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ => do
    withLocalDeclD `hσ (← mkAppM ``KicsLean.Coherent #[σ]) fun hσ => do
      let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
      let mut envE ← mkAppOptM ``Cleap.Source.Env.nil #[]
      for t in st.holes.reverse do
        envE ← mkAppOptM ``Cleap.Source.Env.cons
          #[none, some natTy, some (mkApp2 (mkConst ``Cleap.Bridge.PVal.pval) σ t), some envE]
      let goalTy ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctxN, some σ, some envE, some st.body.term, some (mkApp (mkConst st.target.T) n)]
      let core ← mkFreshExprMVar (some goalTy)
      emitSnd gen hσ st.bodyPath st.holes n core.mvarId!
      let envPub ← mkAppM ``Cleap.Bridge.PairComplete.envOf
        #[σ, ← mkAppOptM ``Cleap.Bridge.Graph.NumSel.holes
          #[some (mkConst (q ++ `pubs)), some nilCtx, some (mkConst ``Cleap.Bridge.PairComplete.TEnv.nil)]]
      let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
        #[some ctxN, some σ, some envPub, some (mkConst (q ++ `body)), some run]
      let val ← mkAppOptM ``Cleap.Bridge.PairGenRules.Snd.of_eq
        #[none, none, none, none, none, none, some (mkApp (mkConst st.target.toRefEq) n),
          some (← st.body.carrySnd core)]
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
          let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
          let envNil ← mkAppOptM ``Cleap.Source.Env.nil #[]
          let stmt ← mkAppOptM ``Cleap.Bridge.PairSound.Snd
            #[some nilCtx, some σ, some envNil, some st.src, some run]
          mkForallFVars #[n, σ, hσ] stmt
      let val ← mkAppM ``Cleap.Bridge.Graph.snd_of_openN
        #[mkConst (q ++ `opened), mkConst (q ++ `sndAt)]
      addGenThm soundCmd (q ++ `snd) sndTy val
      pure m!"{q ++ `snd}: derived from {q ++ `sndAt} by the `let` rule (snd_of_openN)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  -- Step G14.2 (Y4): the program, also for a query without a supply.
  let P ← claimProgram q
  addGenClaim soundCmd (q ++ `graphSound)
    (← `(KicsLean.Graph.GraphSound $(id `graph)
      (Cleap.Bridge.Graph.CandRep $(id `ctx) $P Cleap.Bridge.scalarView)))
    (← `(Cleap.Bridge.Graph.graphSound_of_sndAtN $(id `good) $(id `typed) $(id `sndAt)))
  if st.pubs.length == 1 then
    addGenClaim soundCmd (q ++ `soundAt)
      (← `(∀ (x : Nat) (σ : KicsLean.Valuation) (v : Cleap.Source.Val .nat),
        Cleap.Bridge.PVal.gval (σ (.prog $(id `pub))) = Cleap.Source.Val.ofNat x →
        Cleap.Bridge.Graph.CandRep $(id `ctx) $P Cleap.Bridge.scalarView σ v →
        Cleap.Bridge.Graph.numGraph $(id `body) x v))
      (← `(fun x _ _ hx hr => Cleap.Bridge.Graph.soundAtN $(id `graphSound) (xs := (x, ()))
        ⟨hx, trivial⟩ hr))
  else
    let xs ← binderIdents q st.pubs
    let hs ← st.pubs.mapM fun _ => do pure (mkIdent (← mkFreshUserName `h))
    let mut prem : Term ← `(Cleap.Bridge.Graph.CandRep $(id `ctx) $P Cleap.Bridge.scalarView σ v →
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
  let read? ← emitReadIf soundCmd q .numbers (q ++ `soundAt) "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  return {
    short := m!"#logic_graph_sound {q}:\n  {← declText (q ++ `soundAt)}: {eachInput st.pubs.isEmpty}\
      every result the search represents is in the graph; it holds at every schedule" ++ readLine,
    long := m!"#logic_graph_sound {q}: public roots {st.pubs.map (·.root)}\n\
    {q ++ `sndAt}: {sndRules.size} rule applications: {histogram sndRules}\n{sndLine}\n\
    added: {soundNames q ++ (if sndDerived then [q ++ `snd] else []) ++ (read?.map (·.1)).toList}" }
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
def runCovers (q : Name) (sched? : Option Name) : TermElabM Report := do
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
    refuseG coversCmd m!"missing {missing}: the query's generated discovery evidence{← ownerHint q}"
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
      let genC : Gen := { pred := st.hoisted, roots := st.roots, log := logC }
      let R₁ ← mkListLit pathTy (st.pubs.map (toExpr ·.root))
      let mut τ₁ := tnil
      for t in st.holes.reverse do
        τ₁ ← mkAppOptM ``Cleap.Bridge.PairComplete.TEnv.cons #[none, some t, some τ₁]
      let core ← mkFreshExprMVar (some (← mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctxN, some S, some R₁, some τ₁, some st.body.term, some (mkConst st.target.T)]))
      emitCmpF genC st.bodyPath core.mvarId!
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
        let Rpub := mkApp (mkConst ``Cleap.Bridge.Graph.NumSel.roots) (mkConst (q ++ `pubs))
        let τpub ← mkAppOptM ``Cleap.Bridge.Graph.NumSel.holes
          #[some (mkConst (q ++ `pubs)), some nilCtx, some tnil]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some ctxN, some S, some Rpub, some τpub, some (mkConst (q ++ `body)),
            some (← mkLambdaFVars #[n] run)]
      let cmpVal ← mkAppOptM ``Cleap.Bridge.PairGenRules.CmpF.of_eq
        #[none, none, none, none, none, none, none, some (mkConst st.target.toRefEq),
          some (← st.body.carryCmpF core)]
      addGenThm coversCmd (q ++ `cmpAt) cmpTy cmpVal
      let rs ← logC.get
      pure m!"{q ++ `cmpAt}: {rs.size} rule applications: {histogram rs}"
  -- A7: the closed half, by the `let` rule, unless the closed route emitted one.
  let cmpFLine ← if !cmpFNew then
      pure m!"{q ++ `cmpF}: present, kept; not derived"
    else
      let rnil := mkApp (mkConst ``List.nil [0]) pathTy
      let cmpTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
        let run ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt (q ++ `L) n]
        mkAppOptM ``Cleap.Bridge.PairCompleteF.CmpF
          #[some nilCtx, some S, some rnil, some tnil, some st.src, some (← mkLambdaFVars #[n] run)]
      let val ← mkAppM ``Cleap.Bridge.Graph.cmpF_of_openN
        #[mkConst (q ++ `opened), mkConst (q ++ `pubsNodup), mkConst (q ++ `pubsTyped),
          mkConst (q ++ `cmpAt)]
      addGenThm coversCmd (q ++ `cmpF) cmpTy val
      pure m!"{q ++ `cmpF}: derived from {q ++ `cmpAt} by the `let` rule (cmpF_of_openN; each \
        public value completed at its own root)"
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  -- Step G14.2 (Y4): the program, also for a query without a supply.
  let P ← claimProgram q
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
      (Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $P Cleap.Bridge.scalarView)))
    gcVal
  if st.pubs.length == 1 then
    addGenClaim coversCmd caName
      (← `(∀ (x : Nat) (v : Cleap.Source.Val .nat), Cleap.Bridge.Graph.numGraph $(id `body) x v →
        ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.iface $(id `pub)) σ ∧
          σ (.prog $(id `pub)) = KicsLean.num x ∧
          Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $P Cleap.Bridge.scalarView σ v))
      (← `(fun x _ hg =>
        Exists.elim (Cleap.Bridge.Graph.coversAtN $(id `pubsNodup) $(id `pubsTyped)
          $(mkCIdent gcName) (x, ()) hg)
          (fun σ h => ⟨σ, h.1, And.left h.2.1, h.2.2⟩)))
  else if st.pubs.isEmpty then
    -- Step G11.2 (Y2): with no public binder the claim is the graph's own.
    addGenClaim coversCmd caName
      (← `(∀ (v : Cleap.Source.Val .nat), Cleap.Bridge.Graph.selGraph $(id `sel) $(id `body) () v →
        ∃ σ, Cleap.Bridge.Graph.Dom $(id `ctx) (Cleap.Bridge.Graph.ifaceN $(id `pubs)) σ ∧
          Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $P Cleap.Bridge.scalarView σ v))
      (← `(fun _ hg => Exists.elim (Cleap.Bridge.Graph.coversAtN $(id `pubsNodup) $(id `pubsTyped)
        $(mkCIdent gcName) () hg) (fun σ h => ⟨σ, h.1, h.2.2⟩)))
  else
    let xs ← binderIdents q st.pubs
    let mut concl : Term ← `(Cleap.Bridge.Graph.LateRep $(id `ctx) $(mkCIdent sched) $P
      Cleap.Bridge.scalarView σ v)
    for (pb, x) in (st.pubs.zip xs).reverse do
      concl ← `(σ (.prog $(quote pb.root)) = KicsLean.num $x ∧ $concl)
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
      Exists.elim (Cleap.Bridge.Graph.coversAtN $(id `pubsNodup) $(id `pubsTyped)
        $(mkCIdent gcName) $(← runSound.natTuple xs) hg)
        (fun σ h => ⟨σ, h.1, $parts,*, h.2.2⟩))
    addGenClaim coversCmd caName stmt val
  let read? ← emitReadIf coversCmd q .numbers caName "the same"
  let readLine := match read? with | some (_, l) => l | none => m!""
  let made := match route with | .inr (true, n) => [n] | _ => []
  let assumes := match route with
    | .inl _ => "the schedule's resource growth and its solver's progress along a leaf"
    | .inr _ => "the schedule's resource growth (the program posts no atom)"
  return {
    short := m!"#logic_graph_covers {q} at `{sched}`:\n  {← declText caName}: {eachInput st.pubs.isEmpty}\
      every result in the graph is represented, assuming {assumes}" ++ readLine,
    long := m!"#logic_graph_covers {q} at {sched}: public roots {st.pubs.map (·.root)}\n{routeLine}\n\
    {cmpLine}\n{cmpFLine}\n\
    added: {made ++ (if cmpAtNew then [q ++ `cmpAt] else []) ++ (if cmpFNew then [q ++ `cmpF] else []) ++
      [gcName, caName] ++ (read?.map (·.1)).toList}" }

/-- Elaborates a definition from syntax and adds it as a generated one (a bundle when it packs a
proof). -/
def addGenDefT (cmd n : Name) (ty val : Term) (bundle : Bool := false) : TermElabM Unit := do
  let t ← Term.withoutErrToSorry do
    let t ← Term.elabType ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let v ← Term.withoutErrToSorry do
    let v ← Term.elabTermEnsuringType val t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  addGenDef cmd n t v bundle

/-! ## The commands -/

/-- `#logic_graph q public x y …`: the graph of the query `q`, its public binders named (G2.2,
G3.1). -/
syntax (name := logicGraph) "#logic_graph " ident (" public " ident+)? : command
/-- `#logic_graph_sound q`: the graph's soundness (G2.3). -/
syntax (name := logicGraphSound) "#logic_graph_sound " ident : command
/-- `#logic_graph_covers q [at sch]`: the graph's coverage at a schedule (G2.3, G3.5). -/
syntax (name := logicGraphCovers) "#logic_graph_covers " ident (" at " ident)? : command

/-- Runs one request atomically: a refusal restores the environment and the messages. `pre` runs first,
in the same request (step G14.2: the evidence of a query without a supply). -/
def atomically (act : TermElabM Report) (pre : Command.CommandElabM Unit := pure ()) :
    Command.CommandElabM Unit :=
  -- The shared wrapper (doc/TASK-E8.md H1).
  Cleap.Meta.Atomic.atomically do
    pre
    let r ← Command.liftTermElabM act
    -- U1.3: the short report unless `cleap.messages.long` is set.
    logInfo (if ← Cleap.Meta.Messages.long then r.long else r.short)

-- The commands' elaborators are in `Cleap/Bridge/GraphGenPair.lean` since step G6.3: one per command,
-- dispatching on the public binders' types (`#logic_graph`) and on the route it recorded (the other
-- two). This module holds the number route (`runGraph`, `runSound`, `runCovers`).

end Cleap.Bridge.GraphGen
