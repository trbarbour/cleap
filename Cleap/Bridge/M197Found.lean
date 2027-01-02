import Cleap.Bridge.M193Final

/-!
# Cleap.Bridge.M197Found: heartbeats for checking a result that was found too late (step M197, an experiment)

doc/TASK-LEAN-AFTER-1508.md M197; doc/reports/REPORT-M197.md. An alternative of a query with choices has one part of the fast way's heartbeats, for its search and for the check of what it finds. A search can't be stopped. So one that uses up the part leaves nothing for the check,
and a result that is there is thrown away.

* `Allowance`: what the check of a found result may use, as a pure function. `left` was the command's: what its search left of the part. `share` is **the one allowance that this step tries**: all that is left of the fast way, and never less than an equal part. That is the rule of
  `M186Policy.remaining`, which each search and the joint check of "no result" have already, so there is no new number.
* `left_le_share`: no check gets less than it has now.
* `run_within`: **the bound for the whole fast way**, with every search, every check and all that they are over. `three_quarters`: where nothing is over, the fast way leaves the table a quarter of the whole limit, whatever is found.
* `search`, `answer`, `respond`: a private copy of the command with the allowance as a parameter, and a note of what each part costs. With `left` it is meant to be the command before step M197A.

`#logic_neg_find` had `share` from step M197A, by Tim's choice of 31 December 2026, and has `M220Spare.spare` since step M220A, in its own code (`M178Find.one`). Since step M212 this copy also makes the command's later readings (steps M202A, M211A and M226A) and has its words, so with `M220Spare.spare` it is meant to be the command. No command reads this module.
-/

namespace Cleap.Bridge.M197Found

open Lean Meta
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegFind (Choice Lacking withShare problem commandLimits)
open Cleap.Bridge.M144Stops (First Watch within after)
open Cleap.Bridge.M194Stops (look)
open Cleap.Bridge.M178Find (Way Part Question withPart)
open Cleap.Bridge.M186Policy (remaining)
open Cleap.Bridge.M186Shares (confirms?)
open Cleap.Bridge.M193Final (Work overs)

/-! ## The allowance -/

/-- **The heartbeats for the check of a found result.** Of `limit` for the fast way, `used` are gone, and there are `all` alternatives. The one with the result had `part`, and its search has used `gone` of it. -/
def Allowance : Type := (limit used all part gone : Nat) → Nat

/-- What the search left of its part: the command's until step M197A. -/
def left : Allowance := fun _ _ _ part gone => part - gone

/-- **All that is left of the fast way, and never less than an equal part**: the command's from step M197A until step M220A. -/
def share : Allowance := fun limit used all _ _ => remaining limit used all 0

/-- An allowance that also sees the alternatives of the round that come after this one, and what all pieces so far were over (step M220). -/
def Rule : Type := (others over : Nat) → Allowance

/-- One that doesn't look at them. -/
def Allowance.rule (r : Allowance) : Rule := fun _ _ => r

/-- **No check gets less than now.** `before` was used when the alternative began. -/
theorem left_le_share (limit before all gone others : Nat) : left limit (before + gone) all (remaining limit before all others) gone ≤ share limit (before + gone) all (remaining limit before all others) gone := by
  unfold left share remaining
  generalize limit / all = e
  simp only [Nat.max_def]
  repeat' split
  all_goals omega

/-- After a search that used up its part `left` has nothing for the check. -/
theorem left_nothing {limit used all part gone : Nat} (h : part ≤ gone) : left limit used all part gone = 0 := Nat.sub_eq_zero_of_le h

/-- With `share` it has an equal part at least, whatever was used. -/
theorem equal_le_share (limit used all part gone : Nat) : limit / all ≤ share limit used all part gone := Nat.le_max_right _ _

/-! ## The bound -/

/-- One alternative: its search, and the check of a result if one was found and nothing before it was accepted. -/
structure Tried where
  search : Work
  check : Option Work

/-- What the fast way does after the alternatives. -/
inductive Last where
  /-- A result was accepted. -/
  | none
  /-- Every alternative has a contradiction. -/
  | joint (w : Work)
  /-- Contradictions checked one by one, beside an open alternative. They have what is left of the fast way, and no part of their own. -/
  | singles (ws : List Work)

/-- The pieces of work that have a part of their own. -/
def parted : List Tried → List Work
  | [] => []
  | t :: ts => t.search :: (t.check.toList ++ parted ts)

def singles (limit : Nat) : List Work → Nat → Nat
  | [], used => used
  | w :: ws, used => singles limit ws (used + min w.inside (limit - used) + w.over)

/-- **What the fast way uses in all.** -/
def run (limit all : Nat) (ts : List Tried) : Last → Nat
  | .none => M193Final.ways limit all (parted ts) 0
  | .joint w => M193Final.ways limit all (parted ts ++ [w]) 0
  | .singles ws => singles limit ws (M193Final.ways limit all (parted ts) 0)

/-- What everything was over. -/
def allOver (ts : List Tried) : Last → Nat
  | .none => overs (parted ts)
  | .joint w => overs (parted ts ++ [w])
  | .singles ws => overs (parted ts) + overs ws

/-- The results that were found. -/
def found : List Tried → Nat
  | [] => 0
  | t :: ts => t.check.toList.length + found ts

/-- A joint check needs a contradiction in every alternative, so there is none beside a found result. -/
def Last.Fits (ts : List Tried) : Last → Prop
  | .joint _ => found ts = 0
  | _ => True

theorem singles_within (limit : Nat) : ∀ (ws : List Work) (used : Nat), singles limit ws used ≤ max limit used + overs ws
  | [], used => Nat.le_max_right limit used
  | w :: ws, used => by
    refine Nat.le_trans (singles_within limit ws _) ?_
    have h : overs (w :: ws) = w.over + overs ws := by simp [overs]
    rw [h]
    simp only [Nat.max_def, Nat.min_def]
    repeat' split
    all_goals omega

theorem length_parted : ∀ ts : List Tried, (parted ts).length = ts.length + found ts
  | [] => rfl
  | t :: ts => by
    have h := length_parted ts
    simp only [parted, found, List.length_cons, List.length_append] at h ⊢
    omega

private theorem one_part (limit all used others inside : Nat) : used + min inside (remaining limit used all others) ≤ max limit (used + limit / all) := by
  unfold remaining
  generalize limit / all = e
  simp only [Nat.max_def, Nat.min_def]
  repeat' split
  all_goals omega

/-- `M193Final.ways_within` with one equal part less: only a part that begins when nearly nothing is left goes beyond the limit, and the first one doesn't. -/
theorem ways_sharp (limit all : Nat) : ∀ (w : Work) (ws : List Work) (used : Nat), M193Final.ways limit all (w :: ws) used ≤ max limit (used + limit / all) + ws.length * (limit / all) + overs (w :: ws)
  | w, [], used => by
    have h := one_part limit all used 0 w.inside
    simp only [M193Final.ways, overs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.zero_mul]
    omega
  | w, v :: ws, used => by
    have h := one_part limit all used (v :: ws).length w.inside
    refine Nat.le_trans (ways_sharp limit all v ws _) ?_
    have ho : overs (w :: v :: ws) = w.over + overs (v :: ws) := by simp [overs]
    rw [ho, List.length_cons, Nat.succ_mul]
    rw [List.length_cons] at h
    generalize ws.length * (limit / all) = l
    generalize min w.inside _ = u at h ⊢
    generalize limit / all = e at h ⊢
    simp only [Nat.max_def] at h ⊢
    repeat' split
    all_goals split at h <;> omega

theorem ways_all (limit all : Nat) (ws : List Work) : M193Final.ways limit all ws 0 ≤ limit + (ws.length - 1) * (limit / all) + overs ws := by
  cases ws with
  | nil => exact Nat.zero_le _
  | cons w ws =>
    have h := ways_sharp limit all w ws 0
    have e : limit / all ≤ limit := Nat.div_le_self limit all
    rwa [Nat.zero_add, Nat.max_eq_left e] at h

/-- **The bound.** The limit of the fast way, an equal part for each alternative, one more for each found result after the first, and all that anything was over. It is reached (`Cleap.Tests.M197Tests`). -/
theorem run_within (limit all : Nat) (ts : List Tried) (last : Last) (fits : last.Fits ts) : run limit all ts last ≤ limit + (ts.length + (found ts - 1)) * (limit / all) + allOver ts last := by
  have most {k : Nat} (h : k ≤ ts.length + (found ts - 1)) : k * (limit / all) ≤ (ts.length + (found ts - 1)) * (limit / all) := Nat.mul_le_mul_right _ h
  have plain := ways_all limit all (parted ts)
  rw [length_parted] at plain
  have fine := most (k := ts.length + found ts - 1) (by omega)
  cases last with
  | none => exact Nat.le_trans plain (Nat.add_le_add_right (Nat.add_le_add_left fine _) _)
  | joint w =>
    have h := ways_all limit all (parted ts ++ [w])
    rw [List.length_append, length_parted, show found ts = 0 from fits] at h
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add_left (most (Nat.le_add_right _ _)) _) _)
  | singles ws =>
    refine Nat.le_trans (singles_within limit ws _) ?_
    show _ ≤ _ + (overs (parted ts) + overs ws)
    generalize (ts.length + (found ts - 1)) * (limit / all) = shares at fine ⊢
    simp only [Nat.max_def]
    split <;> omega

theorem found_le : ∀ ts : List Tried, found ts ≤ ts.length
  | [] => Nat.le_refl 0
  | t :: ts => by
    have h := found_le ts
    have one : t.check.toList.length ≤ 1 := by cases t.check <;> simp
    simp only [found, List.length_cons]
    omega

/-- **With at most one found result and nothing over**, the fast way uses at most twice its limit, which is a quarter of the whole limit. That is what `left` has, where a check is inside its alternative's part. So only a second found result, after a check that failed, can cost the table more. -/
theorem one_found {limit all : Nat} (ts : List Tried) (last : Last) (few : ts.length ≤ all) (fits : last.Fits ts) (one : found ts ≤ 1) (h : allOver ts last = 0) : run limit all ts last ≤ 2 * limit := by
  have b := run_within limit all ts last fits
  have m : (ts.length + (found ts - 1)) * (limit / all) ≤ all * (limit / all) := Nat.mul_le_mul_right _ (by omega)
  have d := Nat.mul_div_le limit all
  omega

/-- **With any number of found results and nothing over**, at most three times: a quarter of the whole limit is left for the table. `ts` may be shorter than `all`, since a result ends the search. -/
theorem three_quarters {limit all : Nat} (ts : List Tried) (last : Last) (few : ts.length ≤ all) (fits : last.Fits ts) (h : allOver ts last = 0) : run limit all ts last ≤ 3 * limit := by
  have b := run_within limit all ts last fits
  have f := found_le ts
  have m : (ts.length + (found ts - 1)) * (limit / all) ≤ (2 * all) * (limit / all) := Nat.mul_le_mul_right _ (by omega)
  have d := Nat.mul_div_le limit all
  rw [Nat.mul_assoc] at m
  omega

/-! ## Notes -/

/-- A part of the work. The check of a found result is one by itself. -/
inductive Piece where
  | search (i : Nat)
  | found (i : Nat)
  | joint
  | single (i : Nat)
  /-- A later reading of the query. -/
  | reading
  | table
  deriving Repr, DecidableEq

/-- `M186Shares.Cost` for these pieces. -/
structure Cost where
  piece : Piece
  /-- The alternatives of its round, or 0 if it has no equal part. -/
  all : Nat := 0
  /-- 0 for no limit. -/
  allowed : Nat
  used : Nat
  micros : Nat
  kernel : Nat
  kernelAllowed : Nat
  ended : String
  deriving Repr

abbrev Note : Type := Cost → BaseIO Unit

/-- `M186Shares.noted`. -/
def noted {α : Type} (note : Note) (piece : Piece) (all : Nat) (ended : α → String) (x : IO.Ref Nat → MetaM α) : MetaM α := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let c ← readThe Core.Context
  let kernel ← IO.mkRef 0
  let a ← x kernel
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let allowed := if c.maxHeartbeats = 0 then 0 else max 1 (c.maxHeartbeats - (h0 - c.initHeartbeats))
  note { piece, all, allowed, used := h1 - h0, micros := (t1 - t0) / 1000, kernel := ← kernel.get, kernelAllowed := Core.getMaxHeartbeats (← getOptions), ended := ended a }
  return a

/-! ## The private copy -/

/-- `x`, inside an alternative's part, with what the allowance gives it, counted from now. `fast` is the context of the fast way. -/
def withAllowance {α : Type} (r : Allowance) (fast : Core.Context) (all : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with
    initHeartbeats := now
    maxHeartbeats := if fast.maxHeartbeats = 0 then 0 else max 1 (r fast.maxHeartbeats (now - fast.initHeartbeats) all c.maxHeartbeats (now - c.initHeartbeats)) }) x

def ending {α : Type} (good : α → String) : Except First α → String
  | .ok a => good a
  | .error f => f.text

/-- `M178Find.one`, with the check of a found result in `checked`. -/
def one (note : Note) (checked : {α : Type} → MetaM α → MetaM α) (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (all i : Nat) (w : Way) : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := do
  let searched ← noted note (.search i) all (ending fun r => match r with | .ok (.no _) => "no" | .ok (.yes _) => "yes" | .error _ => "open") fun _ => (within (ε := First) (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return r).run
  match searched with
  | .error f => return .error f
  | .ok (.error s) => return .error ⟨.searches s, .search, []⟩
  | .ok (.ok (.no D)) => return .ok (.inl ⟨w.names, w.rows, D⟩)
  | .ok (.ok (.yes y)) =>
    let us := y.reverse
    checked <| noted note (.found i) all (ending fun _ => "accepted") fun kernel => ExceptT.run do
      let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, .check, []⟩) x
      let some r ← check do watch .check; q.result us i
        | throwThe First ⟨.unread "result", .check, []⟩
      if let some w ← check do confirms? kernel (← q.claimYes i us r) then throwThe First ⟨w, .check, []⟩
      return .inr (us, r)

/-- `M178Find.search`, with each of its rounds. -/
def search (r : Rule) (note : Note) (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List (Option Way)) (more : List (List (Option Way) → MetaM (Option (Question MetaM × List (Option Way)))) := []) : ExceptT First MetaM (List String × Choice) := do
  let fast ← readThe Core.Context
  -- What the pieces were over, which only a `Rule` asks for.
  let over ← IO.mkRef 0
  let note : Note := fun c => do
    if c.allowed ≠ 0 then over.modify (· + (c.used - c.allowed))
    note c
  let round (q : Question MetaM) (todo : List (Part ⊕ Way)) : ExceptT First MetaM (Choice ⊕ List Part) := do
    let all := todo.countP Sum.isRight
    let mut parts : List Part := []
    let mut before := 0
    for (x, i) in todo.zipIdx do
      match x with
      | .inl p => parts := parts ++ [p]
      | .inr w =>
        let others := all - before - 1
        let checked {α : Type} (x : MetaM α) : MetaM α := do withAllowance (r others (← over.get)) fast all x
        let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart remaining all before (one note checked watch q lim all i w)
        before := before + 1
        match ← (liftM tried : ExceptT First MetaM _) with
        | .ok (.inr (us, n)) => return .inl (.yes i todo.length w.names us n)
        | .ok (.inl l) => parts := parts ++ [.no l]
        | .error f => parts := parts ++ [.open f]
    return .inr parts
  let mut q := q
  let mut ws := ws
  let mut parts : List Part := []
  match ← round q (ws.map fun w => w.elim (.inl .unread) .inr) with
  | .inl c => return (q.cases, c)
  | .inr ps => parts := ps
  for next in more do if ws.any Option.isNone then
    let read : MetaM (Except First (Option (Question MetaM × List (Option Way)))) := withPart remaining ws.length ws.length <| noted note .reading ws.length (ending fun x => if x.isSome then "more" else "nothing") fun _ => (within (fun r => return ⟨.spent r, .request, []⟩) (next ws)).run
    if let .ok (some (q', ws')) ← (liftM read : ExceptT First MetaM _) then
      q := q'
      let known := ws.zip parts
      ws := ws'
      match ← round q (ws.map (M178Find.again known)) with
      | .inl c => return (q.cases, c)
      | .inr ps => parts := ps
  let checked (piece : Piece) (all : Nat) (c : MetaM Claim) : MetaM (Option First) := noted note piece all (fun | none => "accepted" | some f => f.text) fun kernel => do
    match ← (within (ε := First) (fun s => return ⟨.spent s, .check, []⟩) do watch .check; confirms? kernel (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  let nos := parts.filterMap fun | .no l => some l | .open _ | .unread => none
  if nos.length = ws.length then
    if let some f ← (liftM (withPart remaining ws.length ws.length (checked .joint ws.length (q.claimNo nos))) : ExceptT First MetaM _) then throwThe First f
    return (q.cases, q.no nos)
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text q i ws.length
    return ((← checked (.single i) 0 (q.claimPart i l)).elim p .open).text q i ws.length
  throwThe First ⟨.alternatives ((if q.cases.isEmpty then [] else [NegFind.casesText q.cases]) ++ told), .search, []⟩

/-- `NegFind.answer` for a query with a choice. Any other request isn't one for this step. -/
def answer (r : Rule) (note : Note) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Reply := do
  match ← within (fun s => return ⟨.spent s, .request, []⟩) (do watch .request; problem a) with
  | .ok (.choice t k m ws later) =>
    let (cases, c) ← search r note watch (NegFind.question t k m) lim ws (later.map (NegFind.more a k))
    return if cases.isEmpty then .choice c else .cases cases c
  | .ok (.plain ..) => throwError "a query without a choice"
  | .error w => throwThe First ⟨w, .request, []⟩

/-- `NegFind.respond`. -/
def respond (r : Rule) (note : Note) (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  match ← withShare part (answer r note watch a lim).run with
  | .ok x => after watch a (.ok x)
  | .error f => noted note .table 0 (fun | .done _ => "a reply" | .both _ s => s.limit.text) fun _ => after watch a (.error f)

end Cleap.Bridge.M197Found
