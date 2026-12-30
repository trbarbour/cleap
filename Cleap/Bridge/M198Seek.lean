import Cleap.Bridge.M188Seek
import Cleap.Bridge.M194Stops
import Cleap.Bridge.M198Gaps

/-!
# Cleap.Bridge.M198Seek: the command's search for the nearest change, with what it asked and what stopped it (step M198, an experiment)

doc/TASK-LEAN-AFTER-1508.md M198; doc/reports/REPORT-M198.md. The search is that of `#logic_neg_find (changing := x)` and asks nothing more. It also keeps every question with its end, and of the one that stopped the limits of both searches (step M194A).

* `look`: one question, with the reasons. `look_same`: its answer is the command's.
* `one`: one alternative, with its questions. **`one_same`: without them it is `M180Seek.one`**, so the exclusion and the plan are the command's.
* An alternative that isn't read takes no search and stays open as a whole. The command says nothing about a change then.
* `Direction.text`: a complete answer has the command's words. In an open one each alternative that is open is named with **the numbers that it leaves open** (`M198Gaps.gap?`), how far it was asked, and why both searches ended.

What is open is computed from the kernel's own result (`M198Gaps.parts?`). How far was asked and why it stopped is what the search reports of itself, and no proof is about it. No command uses this.
-/

namespace Cleap.Bridge.M198Seek

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M148Short (Bound)
open Cleap.Bridge.M167Repair (reach)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.M180Seek (One)
open Cleap.Bridge.M194Stops (Answer whyNot whyNot_missed found)
open Cleap.Bridge.M194Words (Stops)
open Cleap.Bridge.M198Gaps
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change (reason)
open Cleap.Bridge.NegShow (Asked Claim)

/-! ## One question -/

/-- `M182Retry.find`, with the reasons. -/
def look (n : Nat) (gs : List Con) (lim : Limits) : Except Stops Answer := match M144Stops.look n gs lim () with
  | (.no D, _) => .ok (.no D)
  | (.yes y, _) => .ok (.yes y)
  | (.stopped why, bs) => match whyNot bs with
    | some w => .error ⟨⟨lim, why, bs⟩, .skipped w⟩
    | none => match M194Stops.again n gs lim with
      | (.no D, _) => .ok (.no D)
      | (.yes y, _) => .ok (.yes y)
      | (.stopped later, cs) => .error ⟨⟨lim, why, bs⟩, .stopped ⟨M182Retry.small lim, later, cs⟩⟩

/-- **The command's answer.** -/
theorem look_same (n : Nat) (gs : List Con) (lim : Limits) : found (look n gs lim) = M182Retry.find n gs lim := by
  unfold look M182Retry.find
  generalize M144Stops.look n gs lim () = r
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why =>
    dsimp only
    cases h : whyNot bs with
    | some w =>
      have : M182Retry.missed bs = false := Bool.eq_false_iff.mpr fun hm => nomatch h ▸ (whyNot_missed bs).mpr hm
      rw [this]
      rfl
    | none =>
      rw [(whyNot_missed bs).mp h, ite_eq_left rfl]
      have ha : M182Retry.again n gs lim = (M194Stops.again n gs lim).1 := rfl
      rw [ha]
      obtain ⟨g, cs⟩ := M194Stops.again n gs lim
      cases g <;> rfl
  | _ => rfl

/-- `M167Seek.Question.ask`, with the reasons. -/
def ask (q : Question) (lim : Limits) (range : Option Nat) : Except Stops Answer :=
  look q.n (q.rows ++ (reach q.side q.today :: (range.map q.within).toList).map (Bound.row q.n (q.n - 1))) lim

theorem ask_same (q : Question) (lim : Limits) (range : Option Nat) : found (ask q lim range) = q.ask lim range := look_same ..

/-! ## One alternative -/

/-- How a question ended: nothing there, a plan at this distance, or no answer. -/
inductive Ending where
  | no
  | yes (distance : Nat)
  | stopped (s : Stops)
  deriving Repr

/-- One question: whether there is a result at most `range` away, or at any distance. -/
structure Asking where
  range : Option Nat
  ending : Ending
  deriving Repr

/-- Why an alternative was left before its exclusion reached as far as it should. -/
inductive Cause where
  /-- The question about this range stopped. -/
  | asked (range : Option Nat) (s : Stops)
  /-- There were too many questions. -/
  | many
  /-- One of Lean's limits. -/
  | lean (w : Why)
  /-- The alternative isn't read. -/
  | unread
  deriving Repr

/-- What the command keeps of it. -/
def Cause.end_ : Cause → NegFind.End
  | .asked _ s => s.first.why
  | _ => .limit

/-- `M180Seek.One`, with every question, the last one first. -/
structure Walk where
  asked : List Asking
  out : Option M167Repair.Found
  plan : Option M167Seek.Plan
  why : Option Cause

/-- What the command keeps. -/
def Walk.one (w : Walk) : One := ⟨w.asked.length, w.out, w.plan, w.why.map Cause.end_⟩

/-- `M180Seek.narrow`. -/
def narrow (q : Question) (lim : Limits) (first : Cause) : (fuel lo : Nat) → (hi : Option Nat) → (width : Nat) → Option Derivation → Option M167Seek.Plan → List Asking → Walk
  | 0, lo, _, _, D, plan, asked => ⟨asked, D.map (.upTo (q.at_ lo) · none), plan, some .many⟩
  | fuel + 1, lo, hi, width, D, plan, asked =>
    let next := lo + width - 1
    let out := D.map (M167Repair.Found.upTo (q.at_ lo) · none)
    let go (d : Nat) := match ask q lim (some d) with
      | .ok (.no D) => narrow q lim first fuel (d + 1) hi (2 * width) (some D) plan (⟨some d, .no⟩ :: asked)
      | .ok (.yes y) => let p := q.plan y; narrow q lim first fuel lo (some p.distance) width D (some p) (⟨some d, .yes p.distance⟩ :: asked)
      | .error s => ⟨⟨some d, .stopped s⟩ :: asked, out, plan, some (.asked (some d) s)⟩
    match hi with
    | none => if q.side = .atMost ∧ q.today ≤ lo + 1 then ⟨asked, out, plan, some first⟩ else go (if q.side = .atMost then min next (q.today - 1) else next)
    | some h => if h ≤ lo then ⟨asked, out, plan, none⟩ else go (min next ((lo + h - 1) / 2))

/-- `M180Seek.one`. -/
def one (q : Question) (lim : Limits) (hi : Option Nat) : Walk :=
  let range := hi.map (· - 1)
  match ask q lim range with
  | .ok (.no D) => ⟨[⟨range, .no⟩], some (match hi with | none => .never D | some h => .upTo (q.at_ h) D none), none, none⟩
  | .ok (.yes y) => let p := q.plan y; narrow q lim .many 200 0 (some p.distance) 1 none (some p) [⟨range, .yes p.distance⟩]
  | .error s => narrow q lim (.asked range s) 200 0 hi 1 none none [⟨range, .stopped s⟩]

theorem narrow_same (q : Question) (lim : Limits) (first : Cause) : ∀ (fuel lo : Nat) (hi : Option Nat) (width : Nat) (D : Option Derivation) (plan : Option M167Seek.Plan) (asked : List Asking),
    (narrow q lim first fuel lo hi width D plan asked).one = M180Seek.narrow q lim first.end_ fuel lo hi width D plan asked.length
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, lo, hi, width, D, plan, asked => by
    have go (d : Nat) : Walk.one (match ask q lim (some d) with
        | .ok (.no D) => narrow q lim first fuel (d + 1) hi (2 * width) (some D) plan (⟨some d, .no⟩ :: asked)
        | .ok (.yes y) => narrow q lim first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (⟨some d, .yes (q.plan y).distance⟩ :: asked)
        | .error s => ⟨⟨some d, .stopped s⟩ :: asked, D.map (M167Repair.Found.upTo (q.at_ lo) · none), plan, some (.asked (some d) s)⟩) =
        (match q.ask lim (some d) with
        | .no D => M180Seek.narrow q lim first.end_ fuel (d + 1) hi (2 * width) (some D) plan (asked.length + 1)
        | .yes y => M180Seek.narrow q lim first.end_ fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (asked.length + 1)
        | .stopped w => ⟨asked.length + 1, D.map (M167Repair.Found.upTo (q.at_ lo) · none), plan, some w⟩ : One) := by
      rw [← ask_same]
      cases ask q lim (some d) with
      | error s => rfl
      | ok a => cases a <;> exact narrow_same q lim first fuel ..
    unfold narrow M180Seek.narrow
    cases hi with
    | none =>
      dsimp only
      split
      · rfl
      · exact go _
    | some h =>
      dsimp only
      split
      · rfl
      · exact go _

/-- **The command's search of one alternative**: the same number of questions, exclusion, plan and end. -/
theorem one_same (q : Question) (lim : Limits) (hi : Option Nat) : (one q lim hi).one = M180Seek.one q lim hi := by
  unfold one M180Seek.one
  dsimp only
  rw [← ask_same]
  cases ask q lim (hi.map (· - 1)) with
  | error s => exact narrow_same ..
  | ok a => cases a with
    | no D => rfl
    | yes y => exact narrow_same ..

/-! ## All of them -/

/-- What is known about one alternative. -/
structure Part where
  asked : List Asking := []
  out : Option M167Repair.Found := none
  why : Option Cause := some (.lean (.spent .heartbeats))

structure Sought where
  parts : List Part
  plan : Option Plan

/-- `M180Seek.ask`. -/
def askPart (q : Question) (lim : Limits) (hi : Option Nat) (old : Part) : MetaM (Part × Option M167Seek.Plan) := do
  if ← M144Stops.over then return (old, none)
  let o ← IO.lazyPure fun _ => one q lim hi
  return (⟨o.asked ++ old.asked, o.out, o.why⟩, o.plan)

/-- **`M180Seek.seek`**, where an alternative that isn't read is passed over. -/
def seek (qs : List (Option Question)) (lim : Limits) : MetaM Sought := do
  let mut parts : Array (Option Question × Option Nat × Part) := #[]
  let mut plan : Option Plan := none
  let mut best : Option Nat := none
  for (q, w) in qs.zipIdx do
    let some q := q
      | parts := parts.push (none, none, { why := some .unread })
        continue
    let (one, p) ← askPart q lim best {}
    if let some p := p then
      best := some p.distance
      plan := some ⟨w, q.at_ p.distance, p.us⟩
    parts := parts.push (some q, best, one)
  for w in List.range parts.size do
    let some (some q, hi, old) := parts[w]? | continue
    if old.why.isSome ∧ best ≠ hi then
      let (one, p) ← askPart q lim best old
      if let some p := p then
        best := some p.distance
        plan := some ⟨w, q.at_ p.distance, p.us⟩
      parts := parts.set! w (some q, best, one)
  return ⟨parts.toList.map (·.2.2), plan⟩

/-! ## With the kernel's check -/

deriving instance ToExpr for Low
deriving instance ToExpr for Parts

/-- What is asked: the request's numbers, the query, with a guard for the requested value if there is one (step M188), and today's number of the input. -/
structure Request where
  target : Target
  known : Known
  value : Option Nat
  body : Expr
  input : Nat
  today : Nat
  questions : Side → List (Option Question)

/-- `none` where there are too many alternatives, or none is read. -/
def request? (a : Asked) (i : Nat) : MetaM (Option Request) := do
  let t ← Target.of a
  let k ← t.known
  let some value ← read? (Option Nat) k.value | throwError "{findCmd}: the requested value couldn't be read"
  let body ← match value with
    | some m => mkAppM ``M188Fixed.pin #[mkRawNatLit m, t.body]
    | none => pure t.body
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let some today ← read? (Option Nat) (← mkAppM ``M171Change.today? #[k.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (List (Option (Nat × List Con))) (← mkAppM ``openAll #[k.nums, body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  if rows.all Option.isNone then return none
  return some ⟨t, k, value, body, i, today, fun side => rows.map (·.map fun (n, gs) => ⟨n, gs, today, side⟩)⟩

/-- The statement about the query's own term and input, with `parts_reading` as its proof. The kernel computes the premise. -/
def claim (r : Request) (side : Side) (s : Sought) (ps : Parts) : MetaM Claim := do
  let got ← mkAppM ``parts? #[r.known.nums, r.body, mkRawNatLit r.input, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr ps]
  return { statement := ← mkAppM ``Parts.Means #[← mkAppM ``NegTable.Inp.env #[r.target.input], r.body, mkRawNatLit r.input, toExpr side, toExpr ps]
           proof := ← mkAppM ``parts_reading #[r.known.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- What the evidence should come to. The kernel decides whether it does. -/
def Sought.proposal (s : Sought) : Parts :=
  ⟨s.parts.map fun p => match p.out with | none => .unknown | some (.never _) => .all | some (.upTo n _ _) => .before n, s.plan.map fun p => (p.at_, p.way)⟩

/-- An alternative that is open: its place from 0, the numbers that it leaves open, and why. -/
structure Open where
  way : Nat
  gap : Gap
  why : Cause
  deriving Repr

/-- One direction: what the kernel has accepted, and what is open. -/
structure State where
  parts : Parts
  open_ : List Open

inductive Direction where
  | known (k : State)
  /-- The whole direction stopped, or the kernel refused. -/
  | lost (w : Why)

structure Changed where
  today : Nat
  ways : Nat
  value : Option Nat
  more : Direction
  less : Direction
  /-- Every question of each alternative, upwards and downwards, the last one first. -/
  asked : List (List Asking) × List (List Asking)

/-- **The gaps with their causes.** A gap without a cause would be an error of the search, and is shown as one. -/
def openOf (side : Side) (today : Nat) (ps : Parts) (causes : List (Option Cause)) : List Open :=
  ((ps.gaps side today).zip causes).zipIdx.filterMap fun ((g, c), w) => g.map (⟨w, ·, c.getD .many⟩)

/-- **How input `i` has to change, and what is open.** -/
def change (a : Asked) (i : Nat) (lim : Limits) : MetaM (Option Changed) := do
  let some r ← request? a i | return none
  let go (side : Side) : MetaM (Direction × List (List Asking)) := do
    let run : MetaM (Direction × List (List Asking)) := do
      let s ← seek (r.questions side) lim
      let asked := s.parts.map (·.asked)
      let ps := s.proposal
      if let some w ← confirms? (← claim r side s ps) then return (.lost w, asked)
      return (.known ⟨ps, openOf side r.today ps (s.parts.map (·.why))⟩, asked)
    match ← (M144Stops.within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error w => return (.lost w, [])
  let (more, up) ← go .atLeast
  let (less, down) ← go .atMost
  return some ⟨r.today, (r.questions .atLeast).length, r.value, more, less, up, down⟩

/-! ## The words -/

/-- The last number of a gap, or none upwards without an end. -/
def Gap.last? (more : Bool) (g : Gap) : Option Nat := match g.before, more with
  | some n, true => some (n - 1)
  | some n, false => some (n + 1)
  | none, true => none
  | none, false => some 0

/-- The numbers of a gap, in the order of the direction. -/
def gapText (more : Bool) (g : Gap) : String := match Gap.last? more g with
  | some l => if l = g.first then s!"at {l}" else s!"from {g.first} {if more then "up" else "down"} to {l}"
  | none => s!"from {g.first} on"

/-- Why a gap is open. `today` is needed for how far the question went. -/
def causeText (today : Nat) (more : Bool) (g : Gap) : Cause → String
  | .asked none s => s!"asked about every number, {s.text}"
  -- Not even today's number was excluded.
  | .asked (some 0) s => s!"asked about {today} alone, {s.text}"
  | .asked (some d) s =>
    let far := if more then today + d else today - d
    let rest := if Gap.last? more g = some far then "" else s!"; beyond {far} it wasn't asked"
    s!"asked {if more then "up" else "down"} to {far}, {s.text}{rest}"
  | .many => "there were too many questions"
  | .lean w => reason w
  | .unread => "it isn't a plain list of guards with a sum as its result"

/-- One open alternative. Without a choice there is only one, and it isn't named. -/
def Open.text (today ways : Nat) (more : Bool) (o : Open) : String :=
  s!"{if ways = 1 then "it" else alternativeText o.way ways} is open {gapText more o.gap} ({causeText today more o.gap o.why})"

/-- For all alternatives together. -/
def Parts.low (side : Side) (ps : Parts) : Low := ps.lows.foldr (Low.meet side) .all

/-- One direction, or nothing where no number helps. **Without gaps the words are the command's**, and with them it only says more of each open alternative. -/
def Direction.text (today ways : Nat) (more : Bool) : Direction → Option String
  | .lost w => some s!"whether {if more then "more" else "less"} helps is undecided, since {reason w}"
  | .known ⟨ps, os⟩ =>
    let since := " and ".intercalate (os.map (·.text today ways more))
    let by_ (n : Nat) := if more then s!"{n - today} more" else s!"{today - n} less"
    let way (w : Nat) := if ways = 1 then "" else s!", by {alternativeText w ways}"
    let low := match Parts.low (if more then .atLeast else .atMost) ps with | .before n => some n | _ => none
    match ps.plan, os with
    | some (n, w), [] => some s!"exactly {by_ n} is enough ({n}){way w}"
    | none, [] => none
    | some (n, w), _ => some s!"{by_ n} is enough ({n}){way w}; {(low.map fun l => s!"at least {by_ l} is needed ({l}), and ").getD ""}whether a smaller change is enough is undecided, since {since}"
    | none, _ => some (match low with
      | some l => s!"at least {by_ l} is needed ({l}), and whether that is enough is undecided, since {since}"
      | none => s!"whether {if more then "more" else "less"} helps is undecided, since {since}")

/-- **The line about the input.** `shown` is whether the plain reply has excluded today's number. Otherwise the line says first that it hasn't. -/
def Changed.text (name : String) (shown : Bool) (c : Changed) : String :=
  let said := match c.more.text c.today c.ways true, c.less.text c.today c.ways false with
    | none, none => "no number helps while the other inputs stay as they are"
    | some x, none | none, some x => x
    | some x, some y => s!"{x}; {y}"
  let first := if shown then "" else s!"the fast search hasn't decided about {c.today} itself; "
  s!"{name}{(c.value.map fun m => s!", for the result {m}").getD ""}: {first}{said}"

/-- **The reply with the line about input `i`**, as `M188Seek.replyText`. Where the table was asked, that says nothing about a change. Here the alternatives that are read still get their search. -/
def replyText (a : Asked) (name : String) (i : Nat) (r : Reply) (lim : Limits) : MetaM String := do
  if r matches .direct (.yes ..) | .choice (.yes ..) then return ← M188Seek.replyText a name i r lim
  let some c ← change a i lim | return ← M188Seek.replyText a name i r lim
  return NegFind.Change.withLine r.text (c.text name !(r matches .table ..))

end Cleap.Bridge.M198Seek
