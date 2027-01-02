import Cleap.Bridge.M186Shares

/-!
# Cleap.Bridge.M193Final: a reserve for the last check of a query with choices (step M193, an experiment)

doc/TASK-LEAN-AFTER-1440.md M193; doc/reports/REPORT-M193.md. Where every alternative of a query has a contradiction, the kernel checks them all at once, and only then "no result" is said. This joint check starts with what the alternatives left of the fast way.
A search can't be stopped. So one that is over its part leaves nothing, and contradictions that are there are thrown away.

* `Reserve`: what the joint check may use, as a pure function. `rest` is all that is left, the command's until step M193A. `part` is **the one reserve that this step tries**, the command's since then: all that is left, and never less than an equal part of an alternative. That is the rule of
  `M186Policy.remaining`, for one more piece of work, so there is no new number.
* `search`, `answer`, `respond`: `M186Shares`' private copies, with the reserve as a parameter. With `part` they are meant to be the command, and were that with `rest` before step M193A.
* `total_within`: **the bound, with every overshoot in it**. `cut_nothing`: a reserve that is only kept back from the alternatives is gone as soon as they are over by as much.

No command reads this module.
-/

namespace Cleap.Bridge.M193Final

open Lean Meta
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegFind (Choice Lacking withShare problem commandLimits)
open Cleap.Bridge.M144Stops (First Watch within after)
open Cleap.Bridge.M178Find (Way Part Question withPart)
open Cleap.Bridge.M186Policy (Policy remaining)
open Cleap.Bridge.M186Shares (Piece Note noted one ending confirms?)

/-! ## The reserve -/

/-- **The heartbeats for the joint check**: of `limit` for the fast way, `used` are gone after `all` alternatives. -/
def Reserve : Type := (limit used all : Nat) → Nat

/-- What is left: the command's until step M193A. -/
def rest : Reserve := fun limit used _ => limit - used

/-- **What is left, and never less than an equal part.** -/
def part : Reserve := fun limit used all => remaining limit used all 0

/-- The check never has less than what is left. -/
theorem rest_le_part (limit used all : Nat) : rest limit used all ≤ part limit used all := Nat.le_max_left _ _

/-- **And never less than an equal part**, whatever the alternatives used. -/
theorem equal_le_part (limit used all : Nat) : limit / all ≤ part limit used all := Nat.le_max_right _ _

/-! ## What all parts use, with what they are over -/

/-- One part's work: what it uses of its allowance, and what it uses beyond. A search can't be stopped, so nothing bounds the second number. -/
structure Work where
  inside : Nat
  over : Nat

/-- What is used after the alternatives. -/
def ways (limit all : Nat) : List Work → Nat → Nat
  | [], used => used
  | w :: ws, used => ways limit all ws (used + min w.inside (remaining limit used all ws.length) + w.over)

/-- What is used after the joint check too. -/
def total (r : Reserve) (limit all : Nat) (ws : List Work) (joint : Work) : Nat :=
  let used := ways limit all ws 0
  used + min joint.inside (r limit used all) + joint.over

def overs (ws : List Work) : Nat := (ws.map (·.over)).sum

private theorem step (limit used e inside : Nat) : used + min inside (max (limit - used) e) ≤ max limit used + e := by
  simp only [Nat.max_def, Nat.min_def]
  repeat' split
  all_goals omega

theorem ways_within (limit all : Nat) : ∀ (ws : List Work) (used : Nat), ways limit all ws used ≤ max limit used + ws.length * (limit / all) + overs ws
  | [], used => by
    show used ≤ max limit used + 0 * _ + 0
    have := Nat.le_max_right limit used
    omega
  | w :: ws, used => by
    refine Nat.le_trans (ways_within limit all ws _) ?_
    have h := step limit used (limit / all) w.inside
    show _ ≤ max limit used + (ws.length + 1) * (limit / all) + overs (w :: ws)
    have ho : overs (w :: ws) = w.over + overs ws := by simp [overs]
    rw [ho, Nat.succ_mul]
    unfold remaining
    generalize ws.length * (limit / all) = l
    generalize min w.inside (max (limit - used) (limit / all)) = u at h ⊢
    generalize limit / all = e at h ⊢
    simp only [Nat.max_def] at h ⊢
    repeat' split
    all_goals split at h <;> omega

/-- **All parts together**: the limit of the fast way, an equal part for each alternative and one for the joint check, and all that anything was over. Without the last term nothing is true, since a search can't be stopped. -/
theorem total_within (limit all : Nat) (ws : List Work) (joint : Work) : total part limit all ws joint ≤ limit + (ws.length + 1) * (limit / all) + (overs ws + joint.over) := by
  have h := ways_within limit all ws 0
  have s := step limit (ways limit all ws 0) (limit / all) joint.inside
  unfold total part remaining
  dsimp only
  generalize ways limit all ws 0 = used at h s ⊢
  generalize min joint.inside (max (limit - used) (limit / all)) = u at s ⊢
  rw [Nat.succ_mul]
  generalize ws.length * (limit / all) = l at h ⊢
  generalize limit / all = e at h s ⊢
  simp only [Nat.max_def] at h s
  split at s <;> split at h <;> omega

/-- The other kind of reserve: `kept` is taken from what the alternatives may use, and nothing else changes. **It is gone when they are over their limit by as much**, so it can't protect the check from a search that isn't stopped. -/
theorem cut_nothing {limit kept used over : Nat} (h : used = (limit - kept) + over) (ho : kept ≤ over) : rest limit used 1 = 0 := by
  unfold rest
  omega

/-! ## The private copy -/

/-- `x` with what the reserve gives the joint check, counted from now. -/
def withReserve {α : Type} (r : Reserve) (all : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (r c.maxHeartbeats (now - c.initHeartbeats) all) }) x

/-- `M186Shares.search` with the command's policy, and a reserve. -/
def search (r : Reserve) (note : Note) (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List (Option Way)) : ExceptT First MetaM Choice := do
  let all := (ws.filterMap id).length
  let mut parts : List Part := []
  let mut before := 0
  for (w, i) in ws.zipIdx do
    let some w := w
      | parts := parts ++ [.unread]
        continue
    let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart remaining all before (noted note (.way i) ending fun kernel => (one kernel watch q lim i w).run)
    before := before + 1
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr (us, n)) => return .yes i ws.length w.names us n
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (piece : Piece) (c : MetaM Claim) : MetaM (Option First) := noted note piece (fun | none => "accepted" | some f => f.text) fun kernel => do
    match ← (within (ε := First) (fun s => return ⟨.spent s, .check, []⟩) do watch .check; confirms? kernel (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  let nos := parts.filterMap fun | .no l => some l | .open _ | .unread => none
  if nos.length = ws.length then
    if let some f ← (liftM (withReserve r ws.length (checked .joint (q.claimNo nos))) : ExceptT First MetaM _) then throwThe First f
    return q.no nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text q i ws.length
    return ((← checked (.single i) (q.claimPart i l)).elim p .open).text q i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

/-- `M186Shares.answer`. -/
def answer (r : Reserve) (note : Note) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Reply := do
  match ← within (fun s => return ⟨.spent s, .request, []⟩) (do watch .request; problem a) with
  | .ok (.choice t k m ws _) => return .choice (← search r note watch (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) lim ws)
  | .ok (.plain ..) => throwError "a query without a choice"
  | .error w => throwThe First ⟨w, .request, []⟩

/-- `M186Shares.respond`. -/
def respond (r : Reserve) (note : Note) (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  match ← withShare part (answer r note watch a lim).run with
  | .ok x => after watch a (.ok x)
  | .error f => noted note .table (fun | .done _ => "a reply" | .both _ s => s.limit.text) fun _ => after watch a (.error f)

end Cleap.Bridge.M193Final
