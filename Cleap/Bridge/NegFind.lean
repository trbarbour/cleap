import Cleap.Bridge.M144Stops
import Cleap.Bridge.M170Value
import Cleap.Bridge.M194Stops
import Cleap.Bridge.M179Find
import Cleap.Bridge.M198Seek
import Cleap.Bridge.M191Explain

/-!
# Cleap.Bridge.NegFind: `#logic_neg_find`, the fast way to ask whether a query has a result (step LU4)

doc/trace/LU4.md, doc/trace/M226A.md, doc/trace/M143A.md, doc/trace/M163A.md, doc/trace/M170A.md, doc/trace/M171A.md, doc/trace/M178A.md, doc/trace/M179A.md, doc/trace/M180A.md, doc/trace/M182A.md, doc/trace/M186A.md, doc/trace/M188A.md, doc/trace/M189A.md, doc/trace/M190A.md, doc/trace/M193A.md, doc/trace/M194A.md, doc/trace/M197A.md, doc/trace/M198A.md, doc/trace/M199A.md, doc/trace/M202A.md, doc/trace/M211A.md, doc/trace/M220A.md; doc/reports/REPORT-M143A.md, doc/reports/REPORT-M163A.md, doc/reports/REPORT-M170A.md, doc/reports/REPORT-M171A.md, doc/reports/REPORT-M178A.md, doc/reports/REPORT-M179A.md, doc/reports/REPORT-M180A.md, doc/reports/REPORT-M182A.md, doc/reports/REPORT-M186A.md, doc/reports/REPORT-M188A.md, doc/reports/REPORT-M189A.md, doc/reports/REPORT-M190A.md, doc/reports/REPORT-M193A.md, doc/reports/REPORT-M194A.md, doc/reports/REPORT-M197A.md, doc/reports/REPORT-M198A.md, doc/reports/REPORT-M199A.md, doc/reports/REPORT-M202A.md, doc/reports/REPORT-M211A.md. For an answer `ans` of a generated table (`q.reply …` or `q.replyAny …`):

```
#logic_neg_find ans
```

It says that the query has a result, with the private numbers, or that it has none, with the guards that can't hold together. **It asks about the query, and its table isn't
used.** So it can answer where the table, as `#logic_neg_show` displays it, has no rule that applies.

* **The request** is read in rows (`problem`). A query may give names to sums, also between its guards, and use them again, for any result (step M163) and for a requested value (step M170). So a number that
  the command displays can be asked back.
* **The search** is an untrusted program with limits of its own (`commandLimits`). It gets each guard divided by the common divisor of its coefficients (step M174). If it stops because a division wasn't tried, a small second search gets the guards as they are written
  (step M182). An answer of the first one is never lost (`M182Retry.look_keeps`). Where neither has one, the message names the limits that each reached (step M194A). **Lean's kernel checks what the message says**, on the query's own term and input.
* **A query with a choice between sums** is read as its alternatives, and each has a search of its own (step M178A). One with a result is enough, and "no result" needs evidence against each. What a search finds is still checked if the search used up its time (step M197A), with up to twice an equal part of the time (step M220A). One value is asked for in the same way (step M179A). Where an
  alternative isn't read, such as one with a recursion, the others are searched all the same, and only a result can come of it (step M190A).
* **A name may have unknowns, guards and choices of its own**, as in `let y := (let z := free; z ≤ 7 &> z); y + y` (step M202A). If the query, or an alternative that is needed, isn't read as it was written, then the same query is read with each alternative written out and these in front of it (`M211Each.each`, step M211A). So a name may be used after a choice. This is a
  second attempt: where the first reading gives an answer, it isn't made. The kernel checks the reply on the query as it was written.
* **A query may match on numbers**, also behind a name and inside a sum (step M226A). Where the readings before leave something unread, each alternative is written out with a case for 0 and one for a successor (`M226Number.split`), up to eight in all. That is taken if more of them are read. The reply says which case each alternative is,
  and the kernel is told beside it that the cases have the query's results (`M226Cases.same_cases`, and `same_changed` for a changed input). A new unknown for a predecessor has a number for its name.
* **How one input has to change** is added where the user names it (step M167A), and only there. A query may give names to sums for this too (step M171), and have choices: then the nearest number over all alternatives is said, and which one has it (step M180A). In a request for one value, that value is kept, and the nearest number that has it as a result is said (step M188A). Each question of this search is asked as for the plain reply: guards divided by their common divisors (step M199A), and perhaps a small second search (step M189A). **Where the nearest number isn't settled**, the line names the numbers that are still open, how far they were asked, and what stopped both searches (step M198A). Names with unknowns of their own are read for this too, and where the table answered instead, a number that is enough is still said (step M211A):

```
#logic_neg_find (changing := budget) ans
```

* **Otherwise the table is asked**, as `#logic_neg_show` does, and the message begins with the reason. If the table stops at one of Lean's limits, the message has both reasons (step M144).

The fast way has a quarter of Lean's heartbeat limit, and the search has limits of its own. So what they can cost is bounded, and most of the limit is kept for the table.

The step from what was checked to words is, as in `#logic_neg_show`, outside the kernel: the names, and how a guard is written out. The parts are in `Cleap.Bridge.NegFindParts`.
-/

namespace Cleap.Bridge.NegFind

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.M194Stops (look)

/-- **What the search is asked.** -/
structure Problem where
  known : Known
  /-- The query as it was written. -/
  body : Expr
  /-- What computes the result from the private numbers, the inputs and `body`. -/
  number : Name
  names : List String
  rows : List Con

/-- What an answer of the search means: the statement for the kernel, with its proof. -/
abbrev Meaning := Direct → MetaM Claim

/-- **What the request asks for**: one search, or one for each alternative of a query with choices, for any result (step M178A) or for the value `m` (step M179A). `μ` is what gives an answer its meaning, here always `Meaning`, and `ν` is a way to read the query again, here always `Later`. They are parameters so that the theorems which Lean
makes for this type don't speak of `MetaM`. -/
inductive Task (μ ν : Type) where
  | plain (p : Problem) (claim : μ)
  | choice (t : Target) (k : Known) (m : Option Nat) (ways : List (Option M178Find.Way)) (later : List ν)

/-- Another reading of the query, if there is one. -/
abbrev Later := MetaM (Option Target)

/-- **The same query with each alternative written out, and the unknowns, guards and choices of the names that it needs in front**, and the proof that it has the same results (steps M202 and M211). -/
def front (t : Target) : MetaM Target :=
  return { t with body := ← mkAppM ``M211Each.each #[t.body], same := some (← mkAppM ``M211Each.same_each #[← mkAppM ``NegTable.Inp.env #[t.input], t.body]) }

/-- The alternatives of `t`'s query, with the requested number if there is one. -/
def alternatives (a : Asked) (t : Target) (k : Known) : MetaM (Except Why (Option Nat × List (Option M178Find.Way))) := do
  -- The cases have names of their own.
  let args := if t.cases.isSome then #[] else a.type.getAppArgs
  let found ← if a.isValue then (·.map fun (m, ws) => (some m, ws)) <$> M179Find.alternatives k t.body args else (·.map (none, ·)) <$> M178Find.alternatives k t.body args
  let some c := t.cases | return found
  return found.map fun (m, ws) => (m, (ws.zipIdx).map fun (w, i) => w.map fun w => match c.names[i]? with
    | some xs => if xs.length = w.names.length then { w with names := xs } else w
    | none => w)

/-- **`t`'s query, read by coefficients** (steps M163 and M170). If it isn't read so, it may have choices, and then each alternative is read by itself. -/
def coefficients (a : Asked) (t : Target) (k : Known) (later : List Later) : MetaM (Except Why (Task Meaning Later)) := do
  let (rows, claim) ← if a.isValue then pure (← mkAppM ``M170Value.valueRows #[k.nums, t.body, k.value], M170Value.claim)
    else pure (← mkAppM ``M163Any.anyRows #[k.nums, t.body], M163Any.claim)
  let some rows ← read? (Option (Nat × List Con)) rows | return .error (.unread "guards")
  let some (n, gs) := rows | return (← alternatives a t k).map fun (m, ws) => .choice t k m ws later
  let names ← if t.same.isNone then allNames n a.type.getAppArgs else (·.headD []) <$> M178Find.names [some n] a.type.getAppArgs
  return .ok (.plain ⟨k, t.body, ``M163Any.numberOf, names, gs⟩ (claim t k))

/-- **What is tried where the query isn't read as it was written**, in this order: with what its names have in front, and with a case for each number that it matches on (step M226A). Each starts from the query as it was written. -/
def readings (a : Asked) (t : Target) (k : Known) : List Later := [some <$> front t, M226Cases.cased a.type.getAppArgs k t]

/-- The first of these readings that reads something. -/
def reread (a : Asked) (k : Known) : List Later → MetaM (Except Why (Task Meaning Later))
  | [] => return .error (.outside .form)
  | next :: later => do
    if let some t ← next then if let .ok p ← coefficients a t k later then return .ok p
    reread a k later

/-- **The request in rows**, or why the search isn't for it. A plain list of guards is read as it stands where any result will do. A requested value is always read by coefficients (step M170), and so is any result of a query that
gives names to sums (step M163). A query of which nothing is read so is read in other ways (`readings`). -/
def problem (a : Asked) : MetaM (Except Why (Task Meaning Later)) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  if let some w := w then if w matches .supplied | .listing | .input then return .error (.outside w)
  if a.isValue || w.isSome then
    match ← coefficients a t k (readings a t k) with
    | .error (.outside .form) => return ← reread a k (readings a t k)
    | p => return p
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  return .ok (.plain ⟨k, t.body, ``numberOf, privateNames n (← operandNames a.type.getAppArgs), gs⟩ fun d => d.claim t k)

/-- What is asked of the alternatives. -/
def question (t : Target) (k : Known) (m : Option Nat) : M178Find.Question MetaM := { m.elim (M178Find.anyResult t k) (M179Find.oneValue t k) with cases := (t.cases.map (·.ways)).getD [] }

/-- **Another reading of the alternatives**, if it reads more of them than `ws`. Where they are the same alternatives, it has to read each that `ws` has (step M202A). -/
def more (a : Asked) (k : Known) (next : Later) (ws : List (Option M178Find.Way)) : MetaM (Option (M178Find.Question MetaM × List (Option M178Find.Way))) := do
  let some t ← next | return none
  let .ok (m, ws') ← alternatives a t k | return none
  unless ws.countP Option.isSome < ws'.countP Option.isSome && (t.cases.isSome || (ws.zip ws').all fun (w, w') => w.isNone || w'.isSome) do return none
  return some (question t k m, ws')

/-- **The fast way**, with the stage of each end. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) : ExceptT First MetaM α := throwThe First ⟨w, s, []⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws later) =>
      let (cases, c) ← M178Find.search watch (question t k m) lim ws (later.map (more a k))
      return if cases.isEmpty then .choice c else .cases cases c
    | .error w => ended .request w
  let (found, spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  -- What the search used up is noticed only here.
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

/-- **The reply.** The fast way has one part in `part` of the heartbeat limit, and the rest is kept for the table. -/
def respond (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer watch a lim).run)

/-- `#logic_neg_find e`, for an answer `e`: whether the query has a result at the request's input, or whether the requested value is one. It has the recursion depth of
`#logic_neg_show`, for itself only, and declares nothing. `(changing := x)` before `e` names a public input. Where there is no result, or the requested value isn't one, the reply then also says how far the nearest number of `x` is that gives one, or that
no number helps, while the other inputs stay as they are. -/
syntax (name := logicNegFind) "#logic_neg_find " (atomic("(" &"changing" " := ") ident ") ")? term : command

@[command_elab logicNegFind] def elabLogicNegFind : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[2]⟩ findCmd
      let input ← match stx[1].getArgs with
        | #[_, _, _, x, _] => some <$> withRef x (return (x.getId.eraseMacroScopes.toString, ← Change.named a x.getId))
        | _ => pure none
      -- The steps of `M226Cases.cased` are lemmas for the time of the command.
      withoutModifyingEnv do match ← respond a, input with
        | .done r, some (name, i) => logInfo (← M198Seek.replyText a name i r commandLimits)
        | r, _ => r.say findCmd

end Cleap.Bridge.NegFind
