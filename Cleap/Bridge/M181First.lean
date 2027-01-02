import Cleap.Bridge.NegFind
import Cleap.Bridge.M173Refute

/-!
# Cleap.Bridge.M181First: a quick look for a solution before the search of `#logic_neg_find` (step M181, an experiment)

doc/TASK-LEAN-AFTER-1379.md M181; doc/reports/REPORT-M181.md. `#m181_find` is a private copy of `#logic_neg_find`, and no other command uses it. Before each search it makes step M173's few greedy passes over the rows, divided as
in step M174. If they end at numbers that satisfy every row, **those numbers are tried as the answer**, by the check that the command has for every answer: the result is worked out on the query as it was written, and the kernel
confirms it there.

* `point`: step M173's look, which now hands the numbers on. `point_seen`: it finds something exactly where that one does. `point_sol`: what it finds satisfies the request's own rows.
* `trying`: **the attempt has a budget of its own**, one part in `share` of the fast way's, for the look itself and for the kernel too. Whatever goes wrong with it, the old way follows and
  has the budget that it has today, because **nothing that an attempt uses is counted against it**. So no answer of the search can be lost to the attempt. Only the table, which comes last, can have about a sixteenth of the limit less.
* The search, its limits, the kernel's check and the words are the command's.
* **A query with choices** gets the look for each alternative just before its search. So an alternative that had a result keeps it, and the first one with a result is still the one that is named.
-/

namespace Cleap.Bridge.M181First

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.LeastPoint (Con Sol dot)
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M173Refute (pass holdsAt holdsAt_iff seen)
open Cleap.Bridge.M174Divide (tight sol_tight look)
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.NegFind (Direct Known Target Why Choice Lacking Problem Meaning Task read? confirms? withShare commandLimits)
open Cleap.Bridge.M178Find (Way Part Question withPart)

/-! ## The look -/

/-- **The first numbers that satisfy every row**, in at most `passes` passes from 0. The innermost unknown comes first. -/
def point (n : Nat) (rows : List Row) (passes : Nat) : Option (List Nat) := go passes (List.replicate n 0)
where
  go : Nat → List Nat → Option (List Nat)
    | 0, y => if holdsAt rows y then some y else none
    | k + 1, y => if holdsAt rows y then some y else go k (pass rows y)

theorem go_seen {rows : List Row} {k : Nat} {y : List Nat} : (point.go rows k y).isSome = seen.go rows k y := by
  induction k generalizing y with
  | zero => unfold point.go seen.go; cases holdsAt rows y <;> rfl
  | succ k ih => unfold point.go seen.go; cases holdsAt rows y <;> simp [ih]

/-- **It is step M173's look.** -/
theorem point_seen {n : Nat} {rows : List Row} {k : Nat} : (point n rows k).isSome = seen n rows k := go_seen

theorem go_holds {rows : List Row} {k : Nat} {y z : List Nat} (h : point.go rows k y = some z) : holdsAt rows z = true := by
  induction k generalizing y with
  | zero =>
    unfold point.go at h
    split at h
    · cases h; assumption
    · cases h
  | succ k ih =>
    unfold point.go at h
    split at h
    · cases h; assumption
    · exact ih h

theorem pass_length : ∀ {rows : List Row} {y : List Nat}, (pass rows y).length = y.length
  | [], _ => rfl
  | r :: rows, y => by
    unfold pass
    dsimp only
    split
    · exact pass_length
    · split
      · exact pass_length
      · rw [pass_length, List.length_modify]

theorem go_length {rows : List Row} {k : Nat} {y z : List Nat} (h : point.go rows k y = some z) : z.length = y.length := by
  induction k generalizing y with
  | zero =>
    unfold point.go at h
    split at h <;> cases h
    rfl
  | succ k ih =>
    unfold point.go at h
    split at h
    · cases h; rfl
    · rw [ih h, pass_length]

/-- The rows of a request, divided by their common divisors. -/
def divided (gs : List Con) : List Row := (gs.map tight).map fun c => (c.cs, c.k)

/-- The look that the command makes: three passes, as step M173 measured. -/
def quick (n : Nat) (gs : List Con) : Option (List Nat) := point n (divided gs) 3

/-- **What it finds satisfies the request's own rows**, with a number for each unknown. The command doesn't rely on this: the kernel confirms the numbers on the query. -/
theorem point_sol {n : Nat} {gs : List Con} {k : Nat} {y : List Nat} (h : point n (divided gs) k = some y) : y.length = n ∧ Sol gs y := by
  refine ⟨(go_length h).trans List.length_replicate, sol_tight.mp fun c hc => ?_⟩
  have := holdsAt_iff.mp (go_holds h) (c.cs, c.k) (List.mem_map_of_mem hc)
  exact decide_eq_true this

/-- **Where there is evidence against the rows, the look finds nothing**, so the search is asked as before. -/
theorem point_none {n : Nat} {gs : List Con} {k : Nat} (h : ∀ y, ¬ Sol gs y) : point n (divided gs) k = none := match e : point n (divided gs) k with
  | none => rfl
  | some y => absurd (point_sol e).2 (h y)

/-! ## The attempt -/

/-- The part of the fast way's budget that an attempt may use. -/
def share : Nat := 4

/-- `x`, as if `used` heartbeats had not been used. -/
def without {α : Type} (used : Nat) (x : MetaM α) : MetaM α := withTheReader Core.Context (fun c => { c with initHeartbeats := c.initHeartbeats + used }) x

/-- **An attempt at an answer**: the look and, if it sees numbers, `attempt` with them. Both have one budget of their own, that is counted from now, and a limit of Lean's ends the attempt only. Then comes what was there before, and
**nothing of the attempt is counted against it**, also where the look sees nothing. `used` keeps what all attempts have used, for what comes after `otherwise`. -/
def trying {α : Type} (used : IO.Ref Nat) (see : Unit → Option (List Nat)) (attempt : List Nat → ExceptT First MetaM α) (otherwise : ExceptT First MetaM α) : ExceptT First MetaM α := do
  let start ← IO.getNumHeartbeats
  let tried : MetaM (Option (Except First α)) := withTheReader Core.Context (fun c => { c with initHeartbeats := start }) <| withShare share do
    match see () with
    | some y => some <$> (attempt y).run
    | none => return none
  match ← (liftM tried : ExceptT First MetaM _) with
  | some (.ok a) => return a
  | some (.error _) | none =>
    let spent := (← IO.getNumHeartbeats) - start
    used.modify (· + spent)
    ExceptT.mk (without spent otherwise.run)

/-- What finds the numbers to try: `quick`. The tests also give others. -/
abbrev Quick := Nat → List Con → Option (List Nat)

/-! ## The command's parts, with the attempt before each search -/

/-- `NegFind.answer`, with the attempt. -/
def answer (q : Quick) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (NegFind.problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws _) => return .choice (← choose (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) ws)
    | .error w => ended .request w
  let check {α : Type} (spent : Bool) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let confirmed (spent : Bool) (found : Direct) : ExceptT First MetaM NegFind.Reply := do
    match ← check spent do confirms? (← claim found) with
    | none => return .direct found
    | some w => ended .check w
  let shown (spent : Bool) (y : List Nat) : ExceptT First MetaM NegFind.Reply := do
    check spent (watch .check)
    let us := y.reverse
    let some (some r) ← check spent do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
    confirmed spent (.yes p.names us r)
  let search : ExceptT First MetaM NegFind.Reply := do
    let ((found, barriers), spent) ← stage .search do
      let r := look p.names.length p.rows lim ()
      return (r, ← over)
    match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check spent (watch .check)
      let some m ← check spent (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      confirmed spent (.no p.names p.rows m D)
    | .yes y => shown spent y
  trying (← IO.mkRef 0) (fun _ => q p.names.length p.rows) (shown false) search
where
  /-- `M178Find.one`, with the attempt. `late` gives the check of what the search finds a part of its own (steps M197A and M220A). -/
  one (used over : IO.Ref Nat) (late : {α : Type} → MetaM α → MetaM α) (asked : Question MetaM) (i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
    let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, .check, []⟩) x
    let shown (y : List Nat) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
      let us := y.reverse
      let some r ← check do watch .check; asked.result us i
        | throwThe First ⟨.unread "result", .check, []⟩
      if let some w ← check do confirms? (← asked.claimYes i us r) then throwThe First ⟨w, .check, []⟩
      return .inr (us, r)
    let search : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
      let (found, barriers) ← within (fun r => return ⟨.spent r, .search, []⟩) do
        watch .search
        let r := look w.names.length w.rows lim ()
        M178Find.noteOver over
        return r
      match found with
      | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
      | .no D => return .inl ⟨w.names, w.rows, D⟩
      | .yes y => ExceptT.mk (late (shown y).run)
    trying used (fun _ => q w.names.length w.rows) shown search
  /-- `M178Find.search`, word for word but for `one`, and the last checks don't pay for the attempts either. -/
  choose (asked : Question MetaM) (ws : List (Option Way)) : ExceptT First MetaM Choice := do
    let used ← IO.mkRef 0
    let over ← IO.mkRef 0
    let fast ← readThe Core.Context
    let all := (ws.filterMap id).length
    let late (before : Nat) {α : Type} (x : MetaM α) : MetaM α := do
      let u ← used.get
      withTheReader Core.Context (fun c => { c with initHeartbeats := fast.initHeartbeats + u, maxHeartbeats := fast.maxHeartbeats }) (M178Find.withNoted over (M186Policy.late (← over.get)) all before x)
    let mut parts : List Part := []
    let mut before := 0
    for (w, i) in ws.zipIdx do
      let some w := w
        | parts := parts ++ [.unread]
          continue
      let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart M186Policy.remaining all before (one used over (late before) asked i w).run
      before := before + 1
      match ← (liftM tried : ExceptT First MetaM _) with
      | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
      | .ok (.inl l) => parts := parts ++ [.no l]
      | .error f => parts := parts ++ [.open f]
    let checked (c : MetaM NegShow.Claim) : MetaM (Option First) := do
      match ← without (← used.get) (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
      | .ok w => return w.map (⟨·, .check, []⟩)
      | .error f => return some f
    let nos := parts.filterMap fun | .no l => some l | .open _ | .unread => none
    if nos.length = ws.length then
      if let some f ← (liftM (withPart M186Policy.remaining ws.length ws.length (checked (asked.claimNo nos))) : ExceptT First MetaM _) then throwThe First f
      return asked.no nos
    let told ← parts.zipIdx.mapM fun (p, i) => do
      let .no l := p | return p.text asked i ws.length
      return ((← checked (asked.claimPart i l)).elim p .open).text asked i ws.length
    throwThe First ⟨.alternatives told, .search, []⟩

/-- `NegFind.respond`, with the attempt. -/
def respond (a : Asked) (q : Quick := quick) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer q watch a lim).run)

/-- `#m181_find e`: `#logic_neg_find e` with a quick look for a solution before each search. Experimental (step M181). It has no `(changing := x)`. -/
syntax (name := m181Find) "#m181_find " term : command

@[command_elab m181Find] def elabM181Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← respond (← NegShow.ask ⟨stx[1]⟩ NegFind.findCmd)).say NegFind.findCmd

end Cleap.Bridge.M181First
