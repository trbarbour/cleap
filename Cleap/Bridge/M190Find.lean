import Cleap.Bridge.NegFind
import Cleap.Bridge.M190Ways

/-!
# Cleap.Bridge.M190Find: a query with choices where an alternative isn't read (step M190, an experiment)

doc/TASK-LEAN-AFTER-1440.md M190; doc/reports/REPORT-M190.md. `#m190_find` is `#logic_neg_find` with one difference, and no other command uses it. Where the command doesn't search a query with choices because one of its alternatives
isn't read, such as one with a `match`, this one **searches the others**:

* **The first alternative that has what is asked for is the reply**, with its place among all alternatives. The kernel checks it on the query as it was written, by the statement that the command has for every such reply
  (`M190Ways.into`: the other alternatives don't matter).
* **Nothing else is a reply.** Where no searched alternative has it, the table is asked, as before, since no evidence can exclude an alternative without rows (`M190Ways.unread_any`, `unread_value`). The message then says what is
  known of each alternative.
* Where no alternative is read, or there are more than eight, nothing is searched, as before.

The limits, the search and the time that alternatives share are the command's. Alternatives that aren't read take no part of the time.
-/

namespace Cleap.Bridge.M190Find

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind (Target Known Why Choice Lacking read? confirms? alternativeText withShare commandLimits)
open Cleap.Bridge.M144Stops (Watch First Stage within after)
open Cleap.Bridge.M178Find (Way Question)

/-! ## The request -/

/-- `M178Find.names`, where an alternative that isn't read has no number of unknowns to compare. -/
def names (sizes : List (Option Nat)) (args : Array Expr) : MetaM (List (List String)) := do
  let numbered := sizes.map fun n => NegFind.privateNames (n.getD 0) []
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let found := (M178Find.unknowns body).map fun xs => ((NegFind.apart xs).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x).reverse
    if found.length = sizes.length && (found.zip sizes).all fun (xs, n) => n.all (· = xs.length) then return found
  return numbered

/-- **What is asked, and the alternatives in their order**, `none` for one that isn't read. Or why none is searched. -/
def request (a : Asked) : MetaM (Except Why (Question MetaM × List (Option Way))) := do
  let t ← Target.of a
  let k ← t.known
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[t.body]) | return .error (.unread "query")
  if n ≤ 1 then return .error (.outside .form)
  if n > M178Find.maxWays then return .error (.many n)
  let (asked, rows) ← if a.isValue then do
      let some (some m) ← read? (Option Nat) k.value | return .error (.unread "requested value")
      pure (M179Find.oneValue t k m, ← mkAppM ``M179Find.rows #[k.nums, t.body, k.value])
    else pure (M178Find.anyResult t k, ← mkAppM ``M178Find.rows #[k.nums, t.body])
  let some rs ← read? (List (Option (Nat × List Con))) rows | return .error (.unread "guards")
  if rs.all Option.isNone then return .error (.outside .form)
  return .ok (asked, (← names (rs.map (·.map (·.1))) a.type.getAppArgs).zipWith (fun xs r => r.map fun (_, gs) => ⟨xs, gs⟩) rs)

/-! ## The search -/

/-- **What became of an alternative that hasn't shown what is asked for.** -/
inductive Part where
  | searched (p : M178Find.Part)
  | unread

def Part.text {μ : Type → Type} (q : Question μ) (i k : Nat) : Part → String
  | .searched p => p.text q i k
  | .unread => s!"{alternativeText i k} is open, since it isn't a plain list of guards with a sum as its result"

/-- `M178Find.search` over the alternatives that are read. **It ends with a result or without a reply.** -/
def search (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List (Option Way)) : ExceptT First MetaM Choice := do
  let all := (ws.filterMap id).length
  let mut parts : List Part := []
  let mut before := 0
  for (w, i) in ws.zipIdx do
    let some w := w
      | parts := parts ++ [.unread]
        continue
    let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := M178Find.withPart M186Policy.remaining all before (M178Find.one watch q lim i w).run
    before := before + 1
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
    | .ok (.inl l) => parts := parts ++ [.searched (.no l)]
    | .error f => parts := parts ++ [.searched (.open f)]
  let checked (i : Nat) (l : Lacking) : MetaM M178Find.Part := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← q.claimPart i l)).run with
    | .ok none => return .no l
    | .ok (some w) => return .open ⟨w, .check, []⟩
    | .error f => return .open f
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .searched (.no l) := p | return p.text q i ws.length
    return (← checked i l).text q i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

/-! ## The command -/

/-- **`NegFind.answer`, and the alternatives that are read where it reads the query as no list of guards.** -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Reply := do
  match ← (liftM (NegFind.answer watch a lim).run : ExceptT First MetaM _) with
  | .ok r => return r
  | .error f =>
    unless f.why == .outside .form do throwThe First f
    match ← within (fun r => return ⟨.spent r, .request, []⟩) (request a) with
    | .error w => throwThe First ⟨w, .request, []⟩
    | .ok (asked, ws) => return .choice (← search watch asked lim ws)

/-- `NegFind.respond`, with this `answer`. -/
def respond (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer watch a lim).run)

/-- `#m190_find e`: `#logic_neg_find e`, which also searches a query with choices where an alternative isn't read. Experimental (step M190). It has no `(changing := x)`. -/
syntax (name := m190Find) "#m190_find " term : command

@[command_elab m190Find] def elabM190Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← respond (← NegShow.ask ⟨stx[1]⟩ NegFind.findCmd)).say NegFind.findCmd

end Cleap.Bridge.M190Find
