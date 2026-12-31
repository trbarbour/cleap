import Cleap.Bridge.NegFind
import Cleap.Bridge.M202Front

/-!
# Cleap.Bridge.M202Find: a query whose names have unknowns of their own (step M202, an experiment)

doc/TASK-LEAN-AFTER-1508.md M202; doc/reports/REPORT-M202.md. `#m202_find` is `#logic_neg_find` with one difference, and no other command uses it. Where the command doesn't read a query, or one of its alternatives, this one reads
**the same query with the unknowns, guards and choices of its names in front** (`M202Front.front`), by the same readers and with the same search and limits.

* **What the kernel checks is about the query as it was written**: the command's statement about the moved query, and that both have the same total results at the request's input (`M202Front.Same`).
* **Where the moved query isn't read either**, the reply is the command's.
* An unknown that belongs to a name is shown with its own spelling. The second `z` is `z#2`, in the order of the text.
-/

namespace Cleap.Bridge.M202Find

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind (Target Known Why Direct Reply Problem Meaning Task read? confirms? withShare commandLimits)
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.M178Find (Way Question)
open Cleap.Bridge.M194Stops (look)

/-! ## The names -/

/-- The private unknowns of each alternative, outermost first, also those in the value of a name. As `M178Find.unknowns`, which looks into a value only if it is a choice. -/
def unknowns : Expr → List (List Name)
  | .mdata _ e => unknowns e
  | .letE x _ val body _ =>
    if val.getAppFn.isConstOf ``Logic.free then (unknowns body).map (x.eraseMacroScopes :: ·)
    else (unknowns val).flatMap fun xs => (unknowns body).map (xs ++ ·)
  | .app (.app f l) (.lam _ _ r _) => if f.getAppFn.isConstOf ``Logic.choice then unknowns l ++ unknowns r else [[]]
  | .app f e => if f.getAppFn.isConstOf ``Logic.ensure then unknowns e else [[]]
  | _ => [[]]

/-- **The names of the private unknowns of each alternative**, innermost first, where `sizes` says how many the rows have. If all the names of an alternative are needed, it has all of `unknowns`; if none is that has an unknown of its own,
it has those of `M178Find.unknowns`. Otherwise its unknowns are numbered, so no name is given to the wrong one. -/
def names (sizes : List (Option Nat)) (args : Array Expr) : MetaM (List (List String)) := do
  let numbered := sizes.map fun n => NegFind.privateNames (n.getD 0) []
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let spelled (all : List (List Name)) := all.map fun xs => ((NegFind.apart xs).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x).reverse
    let pick (named : List (List String)) (otherwise : List (List String)) :=
      if named.length = sizes.length then (named.zip (sizes.zip otherwise)).map fun (xs, n, ys) => if n = some xs.length then xs else ys else otherwise
    return pick (spelled (unknowns body)) (pick (spelled (M178Find.unknowns body)) numbered)
  return numbered

/-! ## The request -/

/-- `c`, said of the query with its names' unknowns in front, **and that this query has the results of `t`'s**. -/
def back (t : Target) (c : Claim) : MetaM Claim := do
  let same ← mkAppM ``M202Front.same_front #[← mkAppM ``NegTable.Inp.env #[t.input], t.body]
  return { statement := mkAnd c.statement (← inferType same), proof := ← mkAppM ``And.intro #[c.proof, same] }

/-- What is asked of the alternatives, each claim with `back`. -/
def question (t t' : Target) (k : Known) (m : Option Nat) : Question MetaM :=
  let q := m.elim (M178Find.anyResult t' k) (M179Find.oneValue t' k)
  { q with
    claimYes := fun i us r => do back t (← q.claimYes i us r)
    claimPart := fun i l => do back t (← q.claimPart i l)
    claimNo := fun ls => do back t (← q.claimNo ls) }

/-- One search, or one for each alternative with what is asked of them. `μ` is always `MetaM`, as in `Question`. -/
inductive Job (μ : Type → Type) where
  | plain (p : Problem) (claim : Direct → μ Claim)
  | choice (q : Question μ) (ways : List (Option Way))

/-- **The moved query, read by the command's readers.** For a request that passed the command's own test of the inputs. -/
def moved (a : Asked) : MetaM (Except Why (Job MetaM)) := do
  let t ← Target.of a
  let k ← t.known
  -- The number of alternatives is the same after the move (`M202Front.count_front`), and it is known before.
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[t.body]) | return .error (.unread "query")
  if n > M178Find.maxWays then return .error (.many n)
  let t' := { t with body := ← mkAppM ``M202Front.front #[t.body] }
  if n = 1 then
    let (rows, claim) ← if a.isValue then pure (← mkAppM ``M170Value.valueRows #[k.nums, t'.body, k.value], M170Value.claim)
      else pure (← mkAppM ``M163Any.anyRows #[k.nums, t'.body], M163Any.claim)
    let some rows ← read? (Option (Nat × List Con)) rows | return .error (.unread "guards")
    let some (n, gs) := rows | return .error (.outside .form)
    let xs := (← names [some n] a.type.getAppArgs).headD []
    return .ok (.plain ⟨k, t'.body, ``M163Any.numberOf, xs, gs⟩ fun d => do back t (← claim t' k d))
  let (m, ws) ← if a.isValue then
      match ← M179Find.alternatives k t'.body a.type.getAppArgs with
      | .ok (m, ws) => pure (some m, ws)
      | .error w => return .error w
    else match ← M178Find.alternatives k t'.body a.type.getAppArgs with
      | .ok ws => pure (none, ws)
      | .error w => return .error w
  let xs ← names (ws.map (·.map (·.names.length))) a.type.getAppArgs
  return .ok (.choice (question t t' k m) (ws.zipWith (fun w xs => w.map ({ · with names := xs })) xs))

/-- **`NegFind.problem`, and the moved query where that leaves something unread.** If the move doesn't help, everything is as it was. -/
def problem (a : Asked) : MetaM (Except Why (Job MetaM)) := do
  let was ← NegFind.problem a
  let (kept, unread) : Except Why (Job MetaM) × Nat := match was with
    | .ok (.plain p claim) => (.ok (.plain p claim), 0)
    | .ok (.choice t k m ws) => (.ok (.choice (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) ws), ws.countP Option.isNone)
    | .error w => (.error w, if w == .outside .form then 1 else 0)
  if unread = 0 then return kept
  match was, ← moved a with
  | .error _, .ok j => return .ok j
  | .ok _, .ok (.choice q ws) => return if ws.countP Option.isNone < unread then .ok (.choice q ws) else kept
  | _, _ => return kept

/-! ## The command -/

/-- `NegFind.answer`, with this `problem`. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) : ExceptT First MetaM α := throwThe First ⟨w, s, []⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice q ws) => return .choice (← M178Find.search watch q lim ws)
    | .error w => ended .request w
  let (found, spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .error s => ended .search (.searches s)
    | .ok (.no D) =>
      check (watch .check)
      let some m ← check (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .ok (.yes y) =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do confirms? (← claim found) with
  | none => return .direct found
  | some w => ended .check w

/-- `NegFind.respond`, with this `answer`. -/
def respond (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer watch a lim).run)

/-- `#m202_find e`: `#logic_neg_find e`, which also searches a query whose names have unknowns, guards or choices of their own. Experimental (step M202). It has no `(changing := x)`. -/
syntax (name := m202Find) "#m202_find " term : command

@[command_elab m202Find] def elabM202Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← respond (← NegShow.ask ⟨stx[1]⟩ NegFind.findCmd)).say NegFind.findCmd

end Cleap.Bridge.M202Find
