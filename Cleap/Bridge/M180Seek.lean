import Cleap.Bridge.M171Seek
import Cleap.Bridge.M178Find
import Cleap.Bridge.M180Nearest

/-!
# Cleap.Bridge.M180Seek: looking for the nearest change of an input over all alternatives (steps M180 and M180A)

doc/TASK-LEAN-AFTER-1379.md M180; doc/reports/REPORT-M180.md, doc/reports/REPORT-M180A.md. The rows are step M171's, for each alternative of step M178. The kernel's check is `M180Nearest.nearest?`.

* The alternatives are searched in their order. **Once one has a result at some distance, the others are only asked about nearer numbers.** So most of them take a single search, and a far repair of their own isn't looked for.
* In one alternative the range is widened and halved as in step M167. The best plan is kept also where a later search stops.
* `replyText`: the whole reply of `#logic_neg_find (changing := x)`. For a query without choices the search is step M171's.
-/

namespace Cleap.Bridge.M180Seek

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M171Change (today?)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegFind.Change (reason withLine)
open Cleap.Bridge.NegShow (Asked Claim)

/-! ## One alternative -/

/-- What the search of one alternative brings. It is trusted in nothing. -/
structure One where
  /-- The number of single searches. -/
  asked : Nat
  /-- What is excluded. -/
  out : Option M167Repair.Found
  /-- The nearest plan that was seen. -/
  plan : Option M167Seek.Plan
  /-- Why the exclusion doesn't reach as far as it should. -/
  why : Option NegFind.End

/-- The distances below `lo` are excluded, the last time by `D`. Only those below `hi` matter, since there is a plan at `hi`, in this alternative or in another. The next range is `width` wider, but ends halfway to `hi`. `first` is why the question about every number stopped. -/
def narrow (q : Question) (lim : M92Joint.Limits) (first : NegFind.End) : (fuel lo : Nat) → (hi : Option Nat) → (width : Nat) → Option Derivation → Option M167Seek.Plan → Nat → One
  | 0, lo, _, _, D, plan, asked => ⟨asked, D.map (.upTo (q.at_ lo) · none), plan, some .limit⟩
  | fuel + 1, lo, hi, width, D, plan, asked =>
    let next := lo + width - 1
    let out := D.map (M167Repair.Found.upTo (q.at_ lo) · none)
    let go (d : Nat) := match q.ask lim (some d) with
      | .no D => narrow q lim first fuel (d + 1) hi (2 * width) (some D) plan (asked + 1)
      | .yes y => let p := q.plan y; narrow q lim first fuel lo (some p.distance) width D (some p) (asked + 1)
      | .stopped w => ⟨asked + 1, out, plan, some w⟩
    match hi with
    -- Downwards there is nothing beyond 0, and a range as far as 0 would be the first question again.
    | none => if q.side = .atMost ∧ q.today ≤ lo + 1 then ⟨asked, out, plan, some first⟩ else go (if q.side = .atMost then min next (q.today - 1) else next)
    | some h => if h ≤ lo then ⟨asked, out, plan, none⟩ else go (min next ((lo + h - 1) / 2))

/-- **One alternative**, asked only about distances below `hi` if there is one. -/
def one (q : Question) (lim : M92Joint.Limits) (hi : Option Nat) : One := match q.ask lim (hi.map (· - 1)) with
  | .no D => ⟨1, some (match hi with | none => .never D | some h => .upTo (q.at_ h) D none), none, none⟩
  | .yes y => let p := q.plan y; narrow q lim .limit 200 0 (some p.distance) 1 none (some p) 1
  | .stopped w => narrow q lim w 200 0 hi 1 none none 1

/-! ## All of them -/

/-- What is known about one alternative while the others are searched. -/
structure Part where
  /-- The searches, and their time in microseconds. -/
  cost : Nat × Nat := (0, 0)
  out : Option M167Repair.Found := none
  /-- Why the exclusion doesn't reach as far as it was asked for. -/
  why : Option Why := some (.spent .heartbeats)

/-- What one direction brings. -/
structure Sought where
  parts : List Part
  plan : Option Plan

/-- One alternative, for the distances below `hi`. After a limit of Lean's was reached it stays as it was. -/
def ask (q : Question) (lim : M92Joint.Limits) (hi : Option Nat) (old : Part) : MetaM (Part × Option M167Seek.Plan) := do
  if ← M144Stops.over then return (old, none)
  let t ← IO.monoNanosNow
  let o ← IO.lazyPure fun _ => one q lim hi
  return (⟨(old.cost.1 + o.asked, old.cost.2 + ((← IO.monoNanosNow) - t) / 1000), o.out, o.why.map .stopped⟩, o.plan)

/-- **All alternatives in their order.** Where the search of an early one stopped, it is asked once more if a later one has a plan: then only about the nearer numbers. A plan that comes out there is nearer still. -/
def seek (qs : List Question) (lim : M92Joint.Limits) : MetaM Sought := do
  let mut parts : Array (Question × Option Nat × Part) := #[]
  let mut plan : Option Plan := none
  let mut best : Option Nat := none
  for (q, w) in qs.zipIdx do
    let (one, p) ← ask q lim best {}
    if let some p := p then
      best := some p.distance
      plan := some ⟨w, q.at_ p.distance, p.us⟩
    parts := parts.push (q, best, one)
  for w in List.range parts.size do
    let some (q, hi, old) := parts[w]? | continue
    if old.why.isSome ∧ best ≠ hi then
      let (one, p) ← ask q lim best old
      if let some p := p then
        best := some p.distance
        plan := some ⟨w, q.at_ p.distance, p.us⟩
      parts := parts.set! w (q, best, one)
  return ⟨parts.toList.map (·.2.2), plan⟩

/-! ## With the kernel's check -/

deriving instance ToExpr for M167Repair.Found
deriving instance ToExpr for Plan
deriving instance ToExpr for Nearest

/-- The statement about the query's own term and input, with `nearest_reading` as its proof. The kernel computes the premise. -/
def claim (t : Target) (k : Known) (i : Nat) (side : Side) (s : Sought) (a : Nearest) : MetaM Claim := do
  let got ← mkAppM ``nearest? #[k.nums, t.body, mkRawNatLit i, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr a]
  return { statement := ← mkAppM ``Nearest.Means #[← mkAppM ``NegTable.Inp.env #[t.input], t.body, mkRawNatLit i, toExpr side, toExpr a]
           proof := ← mkAppM ``nearest_reading #[k.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

/-- The answer that goes with a proposal. The kernel decides whether it holds. -/
def Sought.answer (side : Side) (s : Sought) : Option Nearest :=
  let low := (s.parts.map (·.out)).foldr (fun f l => (match f with | none => Low.unknown | some (.never _) => Low.all | some (.upTo n _ _) => Low.before n).meet side l) Low.all
  match low, s.plan with
  | .before n, some p => some (if n = p.at_ then .exactly n p.way else .enough p.at_ p.way (some n))
  | _, some p => some (.enough p.at_ p.way none)
  | .unknown, none => none
  | .before n, none => some (.atLeast n)
  | .all, none => some .never

/-- One direction, as it is shown. -/
inductive Way where
  /-- With the alternatives that are open, if it isn't exact. -/
  | answer (a : Nearest) (stops : List (Nat × Why))
  | undecided (stops : List (Nat × Why))
  /-- The whole direction stopped, or the kernel refused. -/
  | lost (w : Why)

/-- What is known about one input: today's number, both directions, and what each alternative cost. -/
structure Changed where
  today : Nat
  ways : Nat
  more : Way
  less : Way
  /-- The searches and microseconds in each alternative, upwards and downwards. -/
  cost : List (Nat × Nat) × List (Nat × Nat)

/-- What is asked of the search: the target, its known inputs, today's number of input `i`, and a question for each alternative. `none` where an alternative isn't read as a whole, or there are too many. **Nothing is searched then.** -/
def questions? (a : Asked) (i : Nat) : MetaM (Option (Target × Known × Nat × (Side → List Question))) := do
  let t ← Target.of a
  let k ← t.known
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[t.body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let some today ← read? (Option Nat) (← mkAppM ``today? #[k.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some rows ← read? (List (Option (Nat × List Con))) (← mkAppM ``openAll #[k.nums, t.body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  let some today := today | return none
  let some rows := rows.mapM id | return none
  return some (t, k, today, fun side => rows.map fun (n, gs) => ⟨n, gs, today, side⟩)

/-- **How input `i` has to change**, for a request for any result that has none. `none` where the query isn't read. -/
def change (a : Asked) (i : Nat) (lim : M92Joint.Limits) : MetaM (Option Changed) := do
  let some (t, k, today, qs) ← questions? a i | return none
  let go (side : Side) : MetaM (Way × List (Nat × Nat)) := do
    let run : MetaM (Way × List (Nat × Nat)) := do
      let s ← seek (qs side) lim
      let cost := s.parts.map (·.cost)
      let stops := s.parts.zipIdx.filterMap fun (p, w) => p.why.map (w, ·)
      let some a := s.answer side | return (.undecided stops, cost)
      return (match ← confirms? (← claim t k i side s a) with
        | some w => .lost w
        | none => .answer a stops, cost)
    match ← (M144Stops.within (fun r => return Why.spent r) run).run with
    | .ok r => return r
    | .error w => return (.lost w, [])
  let (more, up) ← go .atLeast
  let (less, down) ← go .atMost
  return some ⟨today, (qs .atLeast).length, more, less, up, down⟩

/-! ## The words -/

/-- Why something is undecided: each open alternative with its reason. -/
def openText (k : Nat) (stops : List (Nat × Why)) : String :=
  match stops.map fun (w, y) => s!"{alternativeText w k} is open ({reason y})" with
  | [] => "a search reached its limit"
  | xs => " and ".intercalate xs

/-- One direction, or nothing where no number helps. -/
def Way.text (today k : Nat) (more : Bool) : Way → Option String
  | .answer (.exactly n w) _ => some s!"exactly {by_ n} is enough ({n}), by {alternativeText w k}"
  | .answer (.enough n w least) ss =>
    let needed := match least with
      | none => ""
      | some l => s!"at least {by_ l} is needed ({l}), and "
    some s!"{by_ n} is enough ({n}), by {alternativeText w k}; {needed}whether a smaller change is enough is undecided, since {openText k ss}"
  | .answer (.atLeast n) ss => some s!"at least {by_ n} is needed ({n}), and whether that is enough is undecided, since {openText k ss}"
  | .answer .never _ => none
  | .undecided ss => some s!"whether {if more then "more" else "less"} helps is undecided, since {openText k ss}"
  | .lost w => some s!"whether {if more then "more" else "less"} helps is undecided, since {reason w}"
where by_ (n : Nat) : String := if more then s!"{n - today} more" else s!"{today - n} less"

/-- **The line about the input.** Where only one direction helps, the other isn't mentioned. -/
def Changed.text (name : String) (c : Changed) : String :=
  let said := match c.more.text c.today c.ways true, c.less.text c.today c.ways false with
    | none, none => "no number helps while the other inputs stay as they are"
    | some x, none | none, some x => x
    | some x, some y => s!"{x}; {y}"
  s!"{name}: {said}"

/-- **The reply with the line about input `i`** (steps M167A, M171A and M180A). How it has to change is looked for only where the fast search has shown that a request for any result has none. -/
def replyText (a : Asked) (name : String) (i : Nat) (r : NegFind.Reply) (lim : M92Joint.Limits) : MetaM String := do
  let unread := s!"{name}: how it has to change isn't read for this query"
  let line : MetaM String := match r with
    | .direct (.no _ _ none _) => return ((← M171Seek.change a i lim).map fun (c, _) => c.text name).getD unread
    | .choice (.no _) => return ((← change a i lim).map (·.text name)).getD unread
    | .direct (.yes ..) | .choice (.yes ..) => return s!"{name}: no change is needed"
    | .direct (.no _ _ (some _) _) | .choice (.excluded ..) => return s!"{name}: how it has to change is only said for a request for any result (`Request.any`)"
    | .table .. => return s!"{name}: how it has to change is only said where the fast search answers"
  return withLine r.text (← line)

end Cleap.Bridge.M180Seek
