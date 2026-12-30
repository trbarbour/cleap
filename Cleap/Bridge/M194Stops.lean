import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M194Stops: which limit stopped which search (step M194, an experiment)

doc/TASK-LEAN-AFTER-1440.md M194; doc/reports/REPORT-M194.md. When `#logic_neg_find` has no answer by its fast way, its message names the limits of the first search only, without their values, and it doesn't say whether step M182's second search ran.
For a query without a choice it names none of them, unless the table stops too. Here the message has both searches.

* `Second`: **what became of the second search**, as a value: it stopped at limits of its own, or it wasn't made, and why.
* `look`: `M182Retry.look`, which also hands over the second search's limits. `look_same`: **the answer and the first search's limits are the command's**, so no answer can change.
* `Stops.text`: a pure function of the limits and of what was reached. `mem_reached`: each kind of limit that was reached is named once, and no other. `whyNot_missed`: it says that no second search was made exactly where `M182Retry.missed` is false.
* `one`, `search`, `answer`, `respond`: **private copies** of the command's parts, which differ in nothing but the words after a stopped search.

No command reads this module.
-/

namespace Cleap.Bridge.M194Stops

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.M144Stops (First Stage Stopped Watch within over)
open Cleap.Bridge.NegFind
open Cleap.Bridge.M178Find (Question withPart)
open Cleap.Bridge.M182Retry (missed small order)

/-! ## The two searches -/

/-- How one search ended without an answer. -/
structure Ended where
  why : End
  barriers : List Barrier
  deriving DecidableEq

/-- Why there was no second search. -/
inductive WhyNot where
  /-- The first one used up its steps. -/
  | steps
  /-- The first one met a table with too long numbers. -/
  | table
  /-- The first one left no division out, and a second search is only for those. -/
  | complete
  deriving DecidableEq, Repr

inductive Second where
  | stopped (e : Ended)
  | skipped (w : WhyNot)
  deriving DecidableEq

/-- **Both searches, where neither has an answer.** -/
structure Stops where
  first : Ended
  second : Second
  deriving DecidableEq

def isSteps (b : Barrier) : Bool := b matches .steps
def isTable (b : Barrier) : Bool := b matches .table _
def isDivision (b : Barrier) : Bool := b matches .divisor _

/-- Why no second search is made after these limits, or `none` where one is. -/
def whyNot (bs : List Barrier) : Option WhyNot :=
  if bs.any isSteps then some .steps
  else if bs.any isTable then some .table
  else if bs.any isDivision then none
  else some .complete

/-- `M182Retry.again`, with its limits. -/
def again (n : Nat) (gs : List Con) (lim : Limits) : Found × List Barrier :=
  let r := M175Order.runBy order n gs (small lim)
  (M144Stops.foundOf r, r.barriers)

/-- **`M182Retry.look`, and what stopped both searches where there is no answer.** -/
@[noinline] def look (n : Nat) (gs : List Con) (lim : Limits) : Unit → (Found × List Barrier) × Option Stops := fun _ =>
  match M174Divide.look n gs lim () with
  | (.stopped why, bs) => match whyNot bs with
    | some w => ((.stopped why, bs), some ⟨⟨why, bs⟩, .skipped w⟩)
    | none => match again n gs lim with
      | (.stopped later, cs) => ((.stopped why, bs), some ⟨⟨why, bs⟩, .stopped ⟨later, cs⟩⟩)
      | (found, _) => ((found, bs), none)
  | r => (r, none)

private theorem any_or {α : Type} (p q : α → Bool) : ∀ xs : List α, (xs.any fun x => p x || q x) = (xs.any p || xs.any q)
  | [] => rfl
  | x :: xs => by
    rw [List.any_cons, List.any_cons, List.any_cons, any_or p q xs]
    cases p x <;> cases q x <;> cases xs.any p <;> rfl

theorem missed_eq (bs : List Barrier) : missed bs = (bs.any isDivision && !(bs.any isSteps || bs.any isTable)) := by
  rw [← any_or]
  rfl

/-- **The message says that there was no second search exactly where the command makes none.** -/
theorem whyNot_missed (bs : List Barrier) : whyNot bs = none ↔ missed bs = true := by
  rw [missed_eq]
  unfold whyNot
  cases bs.any isSteps <;> cases bs.any isTable <;> cases bs.any isDivision <;> simp

/-- **No answer changes**: the first part is what the command's search gives. -/
theorem look_same (n : Nat) (gs : List Con) (lim : Limits) : (look n gs lim ()).1 = M182Retry.look n gs lim () := by
  unfold look M182Retry.look
  generalize M174Divide.look n gs lim () = r
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why =>
    dsimp only
    cases h : whyNot bs with
    | some w =>
      have : missed bs = false := Bool.eq_false_iff.mpr fun hm => nomatch h ▸ (whyNot_missed bs).mpr hm
      rw [this]
      rfl
    | none =>
      rw [(whyNot_missed bs).mp h]
      show _ = if true = true then _ else _
      rw [ite_eq_left rfl]
      have ha : M182Retry.again n gs lim = (again n gs lim).1 := rfl
      rw [ha]
      obtain ⟨g, cs⟩ := again n gs lim
      cases g <;> rfl
  | _ => rfl

/-- There are stops exactly where there is no answer. -/
theorem look_stops (n : Nat) (gs : List Con) (lim : Limits) : (look n gs lim ()).2.isSome = ((look n gs lim ()).1.1 matches .stopped _) := by
  unfold look
  generalize M174Divide.look n gs lim () = r
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why =>
    dsimp only
    cases whyNot bs with
    | some w => rfl
    | none =>
      dsimp only
      obtain ⟨g, cs⟩ := again n gs lim
      cases g <;> rfl
  | _ => rfl

/-! ## The words -/

/-- How long the number is that a table was stopped at. -/
def bits? : M92Joint.Halt → Option Nat
  | .start b | .objective b | .step (.long b) => some b
  | .step .zero => none

/-- **The kinds of limits, in the order in which they are named.** -/
inductive Kind where
  | steps | divisions | facts | lines | rounds | table | sum | final | replay | error
  deriving DecidableEq, Repr

def kinds : List Kind := [.steps, .divisions, .facts, .lines, .rounds, .table, .sum, .final, .replay, .error]

/-- Divisions are left out only where no more facts fit, so what was reached then is the limit for facts. -/
def kind : Barrier → Kind
  | .divisor ⟨.exhausted, _⟩ => .divisions
  | .divisor ⟨.skipped, _⟩ | .facts => .facts
  | .rounds => .rounds
  | .steps => .steps
  | .archive => .lines
  | .table _ => .table
  | .sum _ => .sum
  | .final _ => .final
  | .replay _ => .replay
  | .error _ => .error

/-- How long a number would have been. -/
def need? : Barrier → Option Nat
  | .table h => bits? h
  | .sum w => some w.bits
  | .final b | .replay b => some b
  | _ => none

/-- **A limit with its value**, and the most that was needed, if that is known. A search has two halves, and a number can be too long in each. -/
def Kind.text (lim : Limits) (need : Option Nat) : Kind → String
  | .steps => s!"{lim.pivots} steps"
  | .divisions => s!"{lim.divisors} divisions"
  | .facts => s!"{lim.facts} facts"
  | .lines => s!"{lim.archive} derived lines"
  | .rounds => s!"{lim.rounds} rounds"
  | .table => s!"numbers of {lim.caps.table} bits in a table{more}"
  | .sum => s!"sums of {lim.caps.rounds} bits{more}"
  | .final => s!"a last sum of {lim.caps.final} bits{more}"
  | .replay => s!"sums of {lim.caps.rounds} bits in its own check{more}"
  | .error => "a derivation that it refused itself"
where more := (need.map fun b => s!", where about {b} were needed").getD ""

/-- Each kind that was reached, once. -/
def reached (bs : List Barrier) : List Kind := kinds.filter fun k => bs.any fun b => kind b == k

theorem mem_reached {bs : List Barrier} {k : Kind} : k ∈ reached bs ↔ ∃ b ∈ bs, kind b = k := by
  unfold reached
  rw [List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨_, b, hb, h⟩
    exact ⟨b, hb, eq_of_beq h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨by cases k <;> decide, b, hb, h ▸ beq_self_eq_true _⟩

def limitsText (lim : Limits) (bs : List Barrier) : String :=
  "; ".intercalate ((reached bs).map fun k => k.text lim ((bs.filter (kind · == k)).filterMap need?).max?)

/-- What one search says of itself, after its name. -/
def Ended.text (lim : Limits) (e : Ended) : String := match e.why, e.barriers with
  | .fault, _ => "put together something that it refuses itself, which is an error in the search"
  | _, [] => "found nothing more to try"
  | _, bs => s!"reached its limits ({limitsText lim bs})"

def WhyNot.text : WhyNot → String
  | .steps => "no second search is made after the limit for steps"
  | .table => "no second search is made after the limit for the numbers in a table"
  | .complete => "there was no second search, since no division was left out"

/-- **After "since"**, in place of "the fast search reached one of its own limits". -/
def Stops.text (lim : Limits) (s : Stops) : String := match s.second with
  | .stopped e => s!"the first search {s.first.text lim}, and the second one {e.text (small lim)}"
  | .skipped w => s!"the first search {s.first.text lim}, and {w.text}"

/-! ## The private copy -/

/-- How the fast way ended, with both searches if they are why. -/
structure Why2 where
  first : First
  stops : Option Stops := none

/-- Where a search stopped, it is `Stops.text`, and the command's words otherwise. -/
def Why2.text (lim : Limits) (w : Why2) : String := (w.stops.map (·.text lim)).getD w.first.text

/-- `M178Find.Part`. -/
inductive Part where
  | no (l : Lacking)
  | open (why : Why2)
  | unread

def Part.text (lim : Limits) {μ : Type → Type} (q : Question μ) (i k : Nat) : Part → String
  | .no l => M178Find.Part.text q i k (.no l)
  | .open w => s!"{alternativeText i k} is open, since {w.text lim}"
  | .unread => M178Find.unreadText i k

def within2 {α : Type} (stop : Resource → First) (x : MetaM α) : ExceptT Why2 MetaM α := ExceptT.mk do
  return (← (within (fun r => return stop r) x).run).mapError fun f => ⟨f, none⟩

/-- `M178Find.one`. -/
def one (watch : Watch) (q : Question MetaM) (lim : Limits) (i : Nat) (w : M178Find.Way) : ExceptT Why2 MetaM (Lacking ⊕ List Nat × Nat) := do
  let (((found, barriers), stops), spent) ← within2 (⟨.spent ·, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT Why2 MetaM α := within2 (fun r => ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe Why2 ⟨⟨.stopped why, .search, barriers⟩, stops⟩
  | .no D => return .inl ⟨w.names, w.rows, D⟩
  | .yes y =>
    let us := y.reverse
    let some r ← check do watch .check; q.result us i
      | throwThe Why2 ⟨⟨.unread "result", .check, []⟩, none⟩
    if let some w ← check do confirms? (← q.claimYes i us r) then throwThe Why2 ⟨⟨w, .check, []⟩, none⟩
    return .inr (us, r)

/-- `M178Find.search`. -/
def search (watch : Watch) (q : Question MetaM) (lim : Limits) (ws : List (Option M178Find.Way)) : ExceptT Why2 MetaM Choice := do
  let all := (ws.filterMap id).length
  let mut parts : List Part := []
  let mut before := 0
  for (w, i) in ws.zipIdx do
    let some w := w
      | parts := parts ++ [.unread]
        continue
    let tried : MetaM (Except Why2 (Lacking ⊕ List Nat × Nat)) := withPart M186Policy.remaining all before (one watch q lim i w).run
    before := before + 1
    match ← (liftM tried : ExceptT Why2 MetaM _) with
    | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (c : MetaM Claim) : MetaM (Option Why2) := do
    match ← (within2 (⟨.spent ·, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok w => return w.map (⟨⟨·, .check, []⟩, none⟩)
    | .error f => return some f
  let nos := parts.filterMap fun | .no l => some l | .open _ | .unread => none
  if nos.length = ws.length then
    if let some f ← checked (q.claimNo nos) then throwThe Why2 f
    return q.no nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text lim q i ws.length
    return ((← checked (q.claimPart i l)).elim p .open).text lim q i ws.length
  throwThe Why2 ⟨⟨.alternatives told, .search, []⟩, none⟩

/-- `NegFind.answer`. -/
def answer (watch : Watch) (a : Asked) (lim : Limits) : ExceptT Why2 MetaM NegFind.Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT Why2 MetaM α := within2 (⟨.spent ·, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List Barrier := []) (stops : Option Stops := none) : ExceptT Why2 MetaM α := throwThe Why2 ⟨⟨w, s, bs⟩, stops⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws) => return .choice (← search watch (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) lim ws)
    | .error w => ended .request w
  let (((found, barriers), stops), spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT Why2 MetaM α := within2 (fun r => ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers stops
    | .no D =>
      check (watch .check)
      let some m ← check (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do confirms? (← claim found) with
  | none => return .direct found
  | some w => ended .check w

/-- **What the user reads.** `reply` is `M144Stops.Reply` as the command makes it, and `ended` is there where the fast way had no answer. -/
structure Told where
  reply : M144Stops.Reply
  ended : Option Why2 := none

/-- The command's text where the fast way answers. After a stopped search it is the command's too, with both searches in place of "the fast search reached one of its own limits". -/
def Told.text (lim : Limits) (t : Told) : String := match t.reply, t.ended with
  | .done (.table w ops r), some e => s!"{w.before}asked the query's table, as `#logic_neg_show` does, since {(e.stops.map (·.text lim)).getD w.text}:\n{r.text ops}"
  | .both f s, some e =>
    let more := (s.limit.remedy.map fun o => s!"\nUse {o} to raise the limit that stopped the table.").getD ""
    s!"{f.why.before}undecided: the query's table was asked, since {e.text lim},\n\
      and it stopped at {s.limit.text}, while {s.stage.text}.\n\
      {s.cutsText}{more}"
  | r, _ => r.text

/-- `NegFind.respond`. -/
def respond (a : Asked) (lim : Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Told := do
  match ← withShare part (answer watch a lim).run with
  | .ok r => return { reply := ← M144Stops.after watch a (.ok r) }
  | .error w => return { reply := ← M144Stops.after watch a (.error w.first), ended := some w }

end Cleap.Bridge.M194Stops
