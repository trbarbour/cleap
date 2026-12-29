import Cleap.Bridge.M178Ways
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M178Find: `#m178_find`, any result of a query with choices (step M178, an experiment)

doc/TASK-LEAN-AFTER-1314.md M178; doc/reports/REPORT-M178.md. For an answer `ans` of `q.replyAny …`, where each alternative of `q` is a query that step M163 reads:

* **Each alternative has a search of its own**, with the limits of `#logic_neg_find` and an equal part of its heartbeats. So no alternative can take the time of another.
* The first alternative with a result is the reply, and the kernel checks it on the whole query (`M178Ways.shows`). An alternative before it that had no answer doesn't matter then.
* **"No result" is said only with evidence against every alternative**, which the kernel checks at once (`M178Ways.excludes`).
* Otherwise nothing is said of the query. The message has what became of each alternative: one without a result is checked by itself (`M178Ways.lacks`), and for one that is open the limits that stopped its
  search are named, as in step M144. Then the query's table is asked.

**No public command reads this module.** `#logic_neg_find` asks the table for such a query.
-/

namespace Cleap.Bridge.M178Find

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.NegFind (Target Known Why read? confirms?)
open Cleap.Bridge.M144Stops (First Stage Watch within over look)
open Cleap.Bridge.M178Ways (ways count)

/-! ## The request -/

/-- The unknowns and rows of each alternative, or `none` for one that step M163 doesn't read. -/
def rows {Γ : Ctx} {a : Ty} (ns : Nums Γ) (e : Tm Γ a) : List (Option (Nat × List Con)) := (ways e).map (M163Any.anyRows ns)

/-- The result of alternative `i` at the private numbers, the outermost first. -/
def numberOf {Γ : Ctx} {a : Ty} (us : List Nat) (i : Nat) (ns : Nums Γ) (e : Tm Γ a) : Option Nat := (ways e)[i]?.bind fun b => M163Any.numberOf us ns b

/-- More alternatives than this aren't written out. The table is asked for such a query. -/
def maxWays : Nat := 8

/-- **The unknowns that each alternative binds**, outermost first, in the order of `ways`, from the definition as it is written. -/
partial def unknowns : Expr → List (List Name)
  | .mdata _ e => unknowns e
  | .letE x _ val body _ =>
    if val.getAppFn.isConstOf ``Logic.free then (unknowns body).map (x.eraseMacroScopes :: ·)
    else if val.getAppFn.isConstOf ``Logic.choice then (unknowns val).flatMap fun xs => (unknowns body).map (xs ++ ·)
    else unknowns body
  | e => match e.getAppFn.constName?, e.getAppArgs with
    | some ``Logic.ensure, args => (args.back?.map unknowns).getD [[]]
    | some ``Logic.choice, args => match args.back?, args[args.size - 2]? with
      | some (.lam _ _ r _), some l => unknowns l ++ unknowns r
      | _, _ => [[]]
    | _, _ => [[]]

/-- The names of the private unknowns of each alternative, innermost first. As in step M163, they are numbered where the definition doesn't have as many as the rows. -/
def names (sizes : List Nat) (args : Array Expr) : MetaM (List (List String)) := do
  let numbered := sizes.map fun n => NegFind.privateNames n []
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let found := (unknowns body).map fun xs => ((NegFind.apart xs).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x).reverse
    if found.map List.length = sizes then return found
  return numbered

/-- One alternative. -/
structure Way where
  names : List String
  rows : List Con

/-! ## The reply -/

/-- **What became of an alternative.** -/
inductive Part where
  /-- It has no result, by `D`. -/
  | no (w : Way) (D : Derivation)
  /-- Nothing is known. -/
  | open (why : First)

inductive Reply where
  /-- Alternative `i` of `k`, both counted from 1 in the message. -/
  | yes (i k : Nat) (names : List String) (us : List Nat) (r : Nat)
  | no (parts : List (Way × Derivation))
  /-- **Nothing is known of the query.** -/
  | open (parts : List Part)
  /-- The query wasn't searched. -/
  | outside (why : First)

def Reply.known : Reply → Bool
  | .yes .. | .no _ => true
  | .open _ | .outside _ => false

def label (i k : Nat) : String := s!"alternative {i + 1} of {k}"

def Part.text (i k : Nat) : Part → String
  | .no w D => s!"{label i k} has no result, since these can't hold together (checked by the kernel):\n{NegFind.conflictText w.names w.rows none D}"
  | .open f => s!"{label i k} is open, since {f.text}"

def Reply.text : Reply → String
  | .yes i k names us r => if k = 1 then NegFind.yesText names us r
    else s!"has a result: {r}, by {label i k}{NegTable.unknownsText names.reverse us}\n{NegFind.checkedText}"
  | .no [(w, D)] => NegFind.noText w.names w.rows none D
  | .no ps => s!"no result at this input, since no alternative has one:\n{"\n".intercalate (ps.zipIdx.map fun ((w, D), i) =>
      s!"{label i ps.length}, since these can't hold together:\n{NegFind.conflictText w.names w.rows none D}")}\n{NegFind.checkedText}"
  | .open ps => s!"undecided by the fast search:\n{"\n".intercalate (ps.zipIdx.map fun (p, i) => p.text i ps.length)}"
  | .outside f => s!"not searched, since {f.text}"

/-! ## What the kernel is asked -/

def prove (k : Known) (thm : Name) (test statement : Expr) : MetaM Claim := do
  let yes := mkConst ``true
  return { statement, proof := ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }

def Way.unknowns (w : Way) : Nat := w.names.length

def claimYes (t : Target) (k : Known) (i : Nat) (us : List Nat) (r : Nat) : MetaM Claim := do
  let args := #[mkRawNatLit i, toExpr us, mkRawNatLit r]
  prove k ``M178Ways.shows_sound (← mkAppM ``M178Ways.shows (#[k.nums, t.body] ++ args)) (← mkAppM ``M178Ways.Shown (#[t.input, t.body] ++ args))

def claimPart (t : Target) (k : Known) (i : Nat) (w : Way) (D : Derivation) : MetaM Claim := do
  let args := #[mkRawNatLit i, mkRawNatLit w.unknowns, toExpr w.rows]
  prove k ``M178Ways.lacks_sound (← mkAppM ``M178Ways.lacks (#[k.nums, t.body] ++ args.push (toExpr D))) (← mkAppM ``M178Ways.Without (#[t.input, t.body] ++ args))

def claimNo (t : Target) (k : Known) (ps : List (Way × Derivation)) : MetaM Claim := do
  let parts := toExpr (ps.map fun (w, _) => (w.unknowns, w.rows))
  prove k ``M178Ways.excludes_sound (← mkAppM ``M178Ways.excludes #[k.nums, ← mkAppM ``ways #[t.body], parts, toExpr (ps.map (·.2))]) (← mkAppM ``M178Ways.Excluded #[t.input, t.body, parts])

/-! ## The search -/

/-- `x` with one part in `k` of the heartbeats that the context allows, counted from now. -/
def withPart {α : Type} (k : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (c.maxHeartbeats / k) }) x

/-- What the search of one alternative found, before the kernel's check of a contradiction. -/
inductive Tried where
  | yes (us : List Nat) (r : Nat)
  | part (p : Part)

/-- **The request**: the alternatives, or why they aren't searched. -/
def request (a : Asked) : MetaM (Except Why (Target × Known × List Way)) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option NegFind.Outside) (← mkAppM ``NegFind.outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  -- A plain query is one alternative. Any other reason but the query's form is a reason here too.
  if a.isValue then return .error (.outside .value)
  match w with
  | none | some .form => pure ()
  | some w => return .error (.outside w)
  let some n ← read? Nat (← mkAppM ``count #[t.body]) | return .error (.unread "query")
  if n > maxWays then return .error (.outside .form)
  let some rs ← read? (List (Option (Nat × List Con))) (← mkAppM ``rows #[k.nums, t.body]) | return .error (.unread "guards")
  let some rs := rs.mapM id | return .error (.outside .form)
  let names ← names (rs.map (·.1)) a.type.getAppArgs
  return .ok (t, k, names.zipWith (fun xs (_, gs) => ⟨xs, gs⟩) rs)

/-- One alternative, by itself. -/
def one (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (i : Nat) (w : Way) : ExceptT First MetaM Tried := do
  let ((found, barriers), spent) ← within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.unknowns w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
  | .no D => return .part (.no w D)
  | .yes y =>
    let us := y.reverse
    let some (some r) ← check do
        watch .check
        read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, mkRawNatLit i, k.nums, t.body])
      | throwThe First ⟨.unread "result", .check, []⟩
    if let some w ← check do confirms? (← claimYes t k i us r) then throwThe First ⟨w, .check, []⟩
    return .yes us r

/-- **The alternatives in their order**, up to the first one with a result. -/
def search (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (ws : List Way) : MetaM Reply := do
  let mut parts : Array Part := #[]
  for (w, i) in ws.zipIdx do
    match ← withPart ws.length (one watch t k lim i w).run with
    | .ok (.yes us r) => return .yes i ws.length w.names us r
    | .ok (.part p) => parts := parts.push p
    | .error f => parts := parts.push (.open f)
  -- Contradictions are checked together if there is one for each alternative, and one by one otherwise.
  let nos := parts.toList.filterMap fun p => match p with | .no w D => some (w, D) | .open _ => none
  let checked (c : MetaM Claim) : MetaM (Option First) := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok none => return none
    | .ok (some w) => return some ⟨w, .check, []⟩
    | .error f => return some f
  if nos.length = ws.length then
    match ← checked (claimNo t k nos) with
    | none => return .no nos
    | some f => return .outside f
  return .open (← parts.toList.zipIdx.mapM fun (p, i) => do
    let .no w D := p | return p
    return (← checked (claimPart t k i w D)).elim p .open)

/-- **The fast way**, with one part in `part` of the heartbeats, as in `#logic_neg_find`. -/
def fast (a : Asked) (lim : M92Joint.Limits := NegFind.commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := NegFind.withShare part do
  match ← (within (ε := First) (fun r => return ⟨.spent r, .request, []⟩) do watch .request; request a).run with
  | .ok (.ok (t, k, ws)) => search watch t k lim ws
  | .ok (.error w) => return .outside ⟨w, .request, []⟩
  | .error f => return .outside f

/-! ## The command -/

/-- The first alternative that is open, as the reason for asking the table. -/
def Reply.first? : Reply → Option First
  | .open ps => ps.findSome? fun p => match p with | .open f => some f | .no .. => none
  | .outside f => some f
  | _ => none

def findCmd : Name := .mkSimple "#m178_find"

/-- `#m178_find e`: whether a query with choices between sums has a result. Experimental (step M178). -/
syntax (name := m178Find) "#m178_find " term : command

@[command_elab m178Find] def elabM178Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[1]⟩ findCmd
      let r ← fast a
      match r.first? with
      | none => logInfo r.text
      | some f => do
        if let .open _ := r then logInfo r.text
        (← M144Stops.after (fun _ => pure ()) a (.error f)).say findCmd

end Cleap.Bridge.M178Find
