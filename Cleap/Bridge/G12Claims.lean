import Cleap.Bridge.G12Bindings
import Cleap.Bridge.GraphDecide
library_module bridge

/-!
# Cleap.Bridge.G12Claims: which kind of query gets which claims (step G12.4)

Metaprogram module. doc/TASK-G12.md Y6. `#logic_claims_table` runs the generators on **one
representative of each kind of query** and prints what they generated. A kind is:

* the input: none (a closed query), or a public one;
* the result: a number, or a pair;
* the private bindings: none, free, deterministic, a shared choice, or always failing;
* a guard, or none.

The kind of a representative is **read off the query** (`kindOf`), never stated beside it, and the
command refuses a list in which a kind is missing or appears twice. So the table is what the generators
do now, and its checked-in copy (the expected message of `Cleap/Bridge/G12Table.lean`) can't be out of
date without a failing build. The columns:

* **pairing**: the closed query's pairing with its source term: both halves for a number (`q.cmpF`,
  `q.snd`), the source theorem for a pair (`q.source` or `q.sourceA`);
* **graph**: the readable graph (`q.graph_iff`); the graph itself, over the source term, exists wherever
  `#logic_graph` succeeds;
* **claims**: the assembled claim `q.correct` (`#logic_derive_claims`);
* **point**: one result decided (`#logic_graph_decide`).

Each representative is run in a state that is then restored: the command declares nothing.
-/

namespace Cleap.Bridge.ClaimsTable

open Lean Meta Elab Command
open Cleap.Bridge.GraphGen
open Cleap.Bridge.Bindings (BindKind)

/-- The command's name in messages. -/
def tableCmd : Name := .mkSimple "#logic_claims_table"

/-- The private bindings of a kind of query. -/
inductive Class where
  | none | free | det | choice | undef
  deriving DecidableEq, Repr

/-- **A kind of query** (Y6). -/
structure Kind where
  isPublic : Bool
  pairs : Bool
  cls : Class
  guarded : Bool
  deriving DecidableEq, Repr

/-- Every kind, in the table's order. A closed query without a binding can have a guard: an atom over no
variable, such as `Logic.atom .le (.nil (Int.negSucc 0))`. -/
def allKinds : List Kind :=
  [false, true].flatMap fun p => [false, true].flatMap fun r =>
    [Class.none, .free, .det, .choice, .undef].flatMap fun c => [false, true].map fun g =>
      ⟨p, r, c, g⟩

def Class.text : Class → String
  | .none => "none"
  | .free => "free"
  | .det => "deterministic"
  | .choice => "choice"
  | .undef => "always failing"

def Kind.cells (k : Kind) : List String :=
  [if k.isPublic then "public" else "closed", if k.pairs then "pair" else "number", k.cls.text,
    if k.guarded then "guard" else "no guard"]

def Kind.text (k : Kind) : String := ", ".intercalate k.cells

/-- One representative: the query, its public binders, and the point decided: the input's numbers and the
result. -/
structure Rep where
  q : Name
  pubs : Array Name
  ins : Array Term
  v : Term

/-- **The kind of a query, read off it**: its type, its leading bindings as `leadingClasses` describes
them, and its source term. -/
def kindOf (r : Rep) : TermElabM Kind := do
  let some ci := (← getEnv).find? (`LogicSkel ++ r.q) | refuseG tableCmd m!"`{r.q}` has no skeleton"
  let pairs := ci.type.isAppOf ``Prod
  let named ← publicPositions r.q r.pubs
  let pos := named.map (·.2)
  let ks := ((← leadingClasses r.q).toList.zipIdx.filter fun (_, j) => j ∉ pos).map (·.1.kind)
  let cs : List Class ← ks.mapM fun
    | .free _ => pure .free
    | .det => pure .det
    | .choice _ => pure .choice
    | .undef _ => pure .undef
    | .other => refuseG tableCmd m!"`{r.q}` has a private binding of no class"
  let cls ← match cs with
    | [] => pure Class.none
    | c :: rest =>
      unless rest.all (· == c) do refuseG tableCmd m!"`{r.q}` has private bindings of two classes"
      pure c
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith r.q
  let src ← withTransparency .all <| reduce src
  let guarded := (src.find? (·.isConstOf ``Cleap.Source.Tm.guard)).isSome
  return { isPublic := !r.pubs.isEmpty, pairs, cls, guarded }

/-- The first line of a message, and the lines of a claims report that say what is missing. -/
def reasonOf (msgs : List Message) (missing : Bool) : IO String := do
  let mut out : List String := []
  for m in msgs do
    let ls := (← m.data.toString).splitOn "\n"
    if missing then out := out ++ (ls.filter fun l => (l.splitOn ": missing").length > 1).map (·.trimAscii.copy)
    else if m.severity matches .error then out := out ++ (ls.take 1).map cut
  return "; ".intercalate out
where
  /-- A first line that goes on is marked so. -/
  cut (l : String) : String :=
    let l := l.trimAscii.copy
    if l.endsWith ":" || l.endsWith "," then (l.dropEnd 1).copy ++ " …" else l

/-- Runs one command and returns its messages, with a thrown error as one; the state stays changed. -/
def runQuiet (stx : Syntax) : CommandElabM (List Message) := do
  let before := (← get).messages
  modify ({ · with messages := {} })
  withRef stx do
    try elabCommand stx
    catch
      | ex@(.error ..) => logException ex
      | ex => modify ({ · with messages := before }); throw ex
  let msgs := (← get).messages.toList
  modify ({ · with messages := before })
  return msgs

/-- A reason without the command's name, the route's name for its readers, and the representative's name,
so that one reason has one note. -/
def plain (q : Name) (e : String) : String := Id.run do
  let mut e := e.replace s!"`{q}`" "the query"
  for p in ["#logic_pairing: ", "#logic_pair_source: ", "#logic_graph: ", "#logic_graph_decide: ",
      "the pair's joint readers (as for `#logic_pair_source`) refuse: "] do
    if e.startsWith p then e := (e.drop p.length).toString
  return e

/-- What the table reads as "generated", under the query's name. -/
def outputs : List Name := [`cmpF, `source, `sourceA, `graph_iff, `correct, `claimsTablePoint]

/-- What the generators did for one representative: for each column, that it was generated, or the
reason. -/
def runRep (r : Rep) (k : Kind) : CommandElabM (List (Except String Unit)) := do
  let q : Ident := mkIdent (rootNamespace ++ r.q)
  let xs : Array Ident := r.pubs.map mkIdent
  let has (n : Name) : CommandElabM Bool := return (← getEnv).contains (r.q ++ n)
  let saved ← get
  try
    let mPair ← runQuiet (← if k.pairs then `(#logic_pair_source $q) else `(#logic_pairing $q))
    let pairing : Except String Unit ← if (← has `cmpF) || (← has `source) || (← has `sourceA) then pure (.ok ()) else .error <$> reasonOf mPair false
    let mGraph ← runQuiet (← if xs.isEmpty then `(#logic_graph $q) else `(#logic_graph $q public $xs*))
    let graph : Except String Unit ← if ← has `graph_iff then pure (.ok ()) else do
      let e ← reasonOf mGraph false
      let e ← if e.isEmpty then do
          let ls := (← mGraph.mapM (·.data.toString)).flatMap (·.splitOn "\n")
          pure ("; ".intercalate (ls.filter fun l =>
            (l.splitOn "not generated").length > 1 || (l.splitOn "no arithmetic").length > 1))
        else pure e
      pure (.error e)
    let mS ← runQuiet (← `(#logic_graph_sound $q))
    let mC ← runQuiet (← `(#logic_graph_covers $q))
    let mD ← runQuiet (← `(#logic_derive_claims $q))
    let claims : Except String Unit ← if ← has `correct then pure (.ok ()) else do
      let e ← reasonOf mD true
      if e.isEmpty then .error <$> reasonOf (mS ++ mC ++ mD) false else pure (.error e)
    let mP ← runQuiet (← `(#logic_graph_decide $q [$(r.ins),*] $(r.v) as $(mkIdent `claimsTablePoint)))
    let point : Except String Unit ← if ← has `claimsTablePoint then pure (.ok ()) else
      if graph matches .error _ then pure (.error "no readable graph") else .error <$> reasonOf mP false
    let cells : List (Except String Unit) := [pairing, graph, claims, point]
    return cells.map (·.mapError (plain r.q))
  finally set { saved with messages := (← get).messages }

/-- One representative: `q public x … at [n₁, …] v`. -/
syntax claimsRep := ident (" public " ident+)? " at " "[" term,* "] " term:max

/-- `#logic_claims_table q₁ …; …`: which kind of query gets which claims, for every kind.
`#logic_claims_table (part) q₁ …; …` prints the rows of the given representatives alone and says that
the table is a part. -/
syntax (name := logicClaimsTable) "#logic_claims_table " ("(" &"part" ") ")?
  sepBy1(claimsRep, "; ") : command

/-- The work of the command. -/
def runTable (stx : Syntax) : CommandElabM Unit := do
  let mut rows : List (Kind × Rep) := []
  let part := !stx[1].isNone
  for s in stx[2].getSepArgs do
    let q ← liftTermElabM (Cleap.Meta.PairGen.queryOf s[0])
    let pubs := if s[1].isNone then #[] else s[1][1].getArgs.map (·.getId)
    let r : Rep := { q, pubs, ins := s[4].getSepArgs.map (⟨·⟩), v := ⟨s[6]⟩ }
    -- A theorem from before would be read as generated here, for another input or result.
    let env ← getEnv
    if let some n := outputs.find? fun n => env.contains (q ++ n) then
      throwErrorAt s m!"{tableCmd}: `{q ++ n}` exists already: the table runs the generators itself, on a \
        representative without generated theorems"
    let k ← liftTermElabM (kindOf r)
    if let some (_, r') := rows.find? (·.1 == k) then
      throwErrorAt s m!"{tableCmd}: `{r.q}` and `{r'.q}` are both of the kind ({k.text})"
    rows := rows ++ [(k, r)]
  let missing := allKinds.filter fun k => !rows.any (·.1 == k)
  unless part || missing.isEmpty do
    throwError m!"{tableCmd}: no representative of {missing.length} kind(s): \
      {MessageData.joinSep (missing.map fun k => m!"({k.text})") ", "}"
  let mut out := "| input | result | private bindings | guard | pairing | graph | claims | point |\n\
    |---|---|---|---|---|---|---|---|"
  let mut notes : List String := []
  for k in allKinds do
    -- Only a part of the table has kinds without a row (`missing`).
    let some (_, r) := rows.find? (·.1 == k) | continue
    let mut cells := k.cells
    for c in ← runRep r k do
      match c with
      | .ok _ => cells := cells ++ ["yes"]
      | .error why =>
        let i ← match notes.idxOf? why with
          | some i => pure i
          | none => do
            notes := notes ++ [why]
            pure (notes.length - 1)
        cells := cells ++ [s!"no ({i + 1})"]
    out := out ++ "\n| " ++ " | ".intercalate cells ++ " |"
  for (n, i) in notes.zipIdx do out := out ++ s!"\n({i + 1}) {n}"
  if part then
    out := out ++ s!"\na part of the table: {rows.length} of {allKinds.length} kinds"
  logInfo out

@[command_elab logicClaimsTable]
def elabLogicClaimsTable : CommandElab := fun stx => Cleap.Meta.Atomic.atomically (runTable stx)

end Cleap.Bridge.ClaimsTable
