import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M186Shares: what each alternative of a query with choices spends (step M186, an experiment)

doc/TASK-LEAN-AFTER-1379.md M186; doc/reports/REPORT-M186.md. `#logic_neg_find` searches the alternatives of a query with choices one after the other (step M178A). Each has an equal part of the heartbeats of the fast way. A search can't be stopped,
so one may use more than its part, and an easy one uses hardly anything of it.

* `Policy`: **how much the next alternative may use**, as a pure function of the limit, of what has been used, and of the alternatives that are left. `equal` is the command's. `remaining` lets each one use all that is left, and never
  less than `equal` (`equal_le_remaining`). `remaining_within` bounds what they use together.
* `search`, `respond`: **a private copy** of `M178Find.search` and `NegFind.respond` for queries with a choice, with the policy as a parameter and a note of each part's cost: every alternative, each check, and the table.
  With `equal` and no notes it is meant to be the command, which the tests and the measurement compare.

No command reads this module.
-/

namespace Cleap.Bridge.M186Shares

open Lean Meta
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegFind (Target Known Why Choice Lacking read? withShare Task problem commandLimits)
open Cleap.Bridge.M144Stops (First Watch within over after)
open Cleap.Bridge.M174Divide (look)
open Cleap.Bridge.M178Find (Way Part claimYes claimNo claimPart numberOf)

/-! ## The policies -/

/-- **The heartbeats for the next alternative**: of `limit` for the fast way, `used` are gone, and it is the first of `left + 1` that are left of `all`. -/
def Policy : Type := (limit used all left : Nat) → Nat

/-- An equal part, whatever the others used: the command's. -/
def equal : Policy := fun limit _ all _ => limit / all

/-- **All that is left**, and never less than `equal` gives. -/
def remaining : Policy := fun limit used all _ => max (limit - used) (limit / all)

/-- No alternative has less than in the command. -/
theorem equal_le_remaining (limit used all left : Nat) : equal limit used all left ≤ remaining limit used all left := Nat.le_max_right _ _

/-- The heartbeats used after the alternatives, if one of them with `left` after it uses `use left used`, but no more than it may. -/
def spent (p : Policy) (limit all : Nat) (use : Nat → Nat → Nat) : (left used : Nat) → Nat
  | 0, used => used
  | left + 1, used => spent p limit all use left (used + min (use left used) (p limit used all left))

/-- **Where no alternative exceeds what it may use, all of them use less than twice the limit of the fast way**, which is less than half of the whole limit. With `equal` they stay within it. -/
theorem remaining_within {limit all : Nat} (use : Nat → Nat → Nat) : ∀ {left used : Nat}, spent remaining limit all use left used ≤ max limit used + left * (limit / all)
  | 0, used => by
    show used ≤ _
    have := Nat.le_max_right limit used
    omega
  | left + 1, used => by
    refine Nat.le_trans (remaining_within (left := left) use) ?_
    have h1 := Nat.min_le_right (use left used) (remaining limit used all left)
    generalize min (use left used) (remaining limit used all left) = u at h1 ⊢
    rw [Nat.succ_mul]
    generalize left * (limit / all) = l
    unfold remaining at h1
    generalize limit / all = e at h1 ⊢
    simp only [Nat.max_def] at h1 ⊢
    split <;> split at h1 <;> split <;> omega

theorem equal_within {limit all : Nat} (use : Nat → Nat → Nat) : ∀ {left used : Nat}, spent equal limit all use left used ≤ used + left * (limit / all)
  | 0, used => by show used ≤ _; omega
  | left + 1, used => by
    refine Nat.le_trans (equal_within (left := left) use) ?_
    have h1 : min (use left used) (equal limit used all left) ≤ limit / all := Nat.min_le_right _ _
    rw [Nat.succ_mul]
    omega

/-! ## Notes -/

/-- A part of the work: an alternative, the check of all contradictions at once, the check of one, or the query's table. -/
inductive Piece where
  | way (i : Nat)
  | joint
  | single (i : Nat)
  | table
  deriving Repr, DecidableEq

/-- **What a part has cost**, in heartbeats and microseconds. `allowed` is its limit, 0 for none, and `kernel` what the kernel used of its own count, of which it had `kernelAllowed`. -/
structure Cost where
  piece : Piece
  allowed : Nat
  used : Nat
  micros : Nat
  kernel : Nat := 0
  kernelAllowed : Nat := 0
  ended : String
  deriving Repr

abbrev Note : Type := Cost → BaseIO Unit

/-- The kernel's count of one check, on a thread of its own as in `M132Fresh.checkAnew`. -/
@[noinline] def counted (env : Environment) (beats depth : USize) (decl : Declaration) (token? : Option IO.CancelToken) : BaseIO (Except Kernel.Exception Environment × Nat) := do
  IO.wait (← BaseIO.asTask (prio := .dedicated) do
    let h ← IO.getNumHeartbeats
    let r ← M132Fresh.checkHere env beats depth decl token?
    return (r, (← IO.getNumHeartbeats) - h))

/-- `NegFind.confirms?`, which also adds up what the kernel used. -/
def confirms? (kernel : IO.Ref Nat) (c : Claim) : MetaM (Option Why) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_logicNegFind, levelParams := [], type := c.statement, value := c.proof }
  let (r, beats) ← counted (← getEnv) (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk?
  kernel.modify (· + beats)
  match r with
  | .ok _ => return none
  | .error (.appTypeMismatch ..) => return some .refused
  | .error x => match ← M128Verdict.Verdict.failed x with
    | .stopped l _ => return some (.unchecked l)
    | _ => return some .refused

/-- `x`, and a note of its cost. `allowed` is what its context has left. -/
def noted {α : Type} (note : Note) (piece : Piece) (ended : α → String) (x : IO.Ref Nat → MetaM α) : MetaM α := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let c ← readThe Core.Context
  let kernel ← IO.mkRef 0
  let a ← x kernel
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let allowed := if c.maxHeartbeats = 0 then 0 else max 1 (c.maxHeartbeats - (h0 - c.initHeartbeats))
  note { piece, allowed, used := h1 - h0, micros := (t1 - t0) / 1000, kernel := ← kernel.get, kernelAllowed := Core.getMaxHeartbeats (← getOptions), ended := ended a }
  return a

/-! ## The private copy -/

/-- `M178Find.withPart`, with a policy. -/
def withPart {α : Type} (p : Policy) (all i : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (p c.maxHeartbeats (now - c.initHeartbeats) all (all - i - 1)) }) x

/-- `M178Find.one`. -/
def one (kernel : IO.Ref Nat) (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
  let ((found, barriers), spent) ← within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
  | .no D => return .inl ⟨w.names, w.rows, D⟩
  | .yes y =>
    let us := y.reverse
    let some (some r) ← check do
        watch .check
        read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, mkRawNatLit i, k.nums, t.body])
      | throwThe First ⟨.unread "result", .check, []⟩
    if let some w ← check do confirms? kernel (← claimYes t k i us r) then throwThe First ⟨w, .check, []⟩
    return .inr (us, r)

def ending : Except First (Lacking ⊕ List Nat × Nat) → String
  | .ok (.inl _) => "no"
  | .ok (.inr _) => "yes"
  | .error f => f.text

/-- `M178Find.search`. -/
def search (p : Policy) (note : Note) (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (ws : List Way) : ExceptT First MetaM Choice := do
  let mut parts : List Part := []
  for (w, i) in ws.zipIdx do
    let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart p ws.length i (noted note (.way i) ending fun kernel => (one kernel watch t k lim i w).run)
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (piece : Piece) (c : MetaM Claim) : MetaM (Option First) := noted note piece (fun | none => "accepted" | some f => f.text) fun kernel => do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? kernel (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  let nos := parts.filterMap fun | .no l => some l | .open _ => none
  if nos.length = ws.length then
    if let some f ← checked .joint (claimNo t k nos) then throwThe First f
    return .no nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text i ws.length
    return ((← checked (.single i) (claimPart t k i l)).elim p .open).text i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

/-- `NegFind.answer` for a query with a choice. Any other request isn't one for this step. -/
def answer (p : Policy) (note : Note) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Reply := do
  match ← within (fun r => return ⟨.spent r, .request, []⟩) (do watch .request; problem a) with
  | .ok (.choice t k ws) => return .choice (← search p note watch t k lim ws)
  | .ok (.plain ..) => throwError "a query without a choice"
  | .error w => throwThe First ⟨w, .request, []⟩

/-- `NegFind.respond`. -/
def respond (p : Policy) (note : Note) (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  match ← withShare part (answer p note watch a lim).run with
  | .ok r => after watch a (.ok r)
  | .error f => noted note .table (fun | .done _ => "a reply" | .both _ s => s.limit.text) fun _ => after watch a (.error f)

end Cleap.Bridge.M186Shares
