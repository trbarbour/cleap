import Cleap.Bridge.M180Seek

/-!
# Cleap.Bridge.M189Retry: the second search inside the search for a change of an input (step M189, an experiment)

doc/TASK-LEAN-AFTER-1440.md M189; doc/reports/REPORT-M189.md. `#logic_neg_find (changing := x)` looks for the nearest number of `x` with many single searches (`M180Seek.seek`). They are the first search alone, on the guards as written. The plain reply
has a small second search after a missed division since step M182A. Here the search for a change can have it too.

* `Finder`: one single search. `plain` is the command's in this place, `retry` adds step M182's second search after a miss that it may repair, and `whole` is all that the plain reply uses: common divisors are divided out before the first search too.
* `narrow`, `one`, `ask`, `seek`, `change`: **private copies** of `M180Seek`'s, with the finder as a parameter. What they bring goes to `M180Seek.claim`, so the kernel's check is the command's.
* `retry_keeps`: an answer of a single search is never lost or changed. `one_keeps`: **where the command settles an alternative and its first question was answered, the retry changes nothing.** Where the first question stopped, a second search may
  bring a plan that is far away, and the ranges after it are others. So nothing is proved there, and the step counts it.

No command reads this module.
-/

namespace Cleap.Bridge.M189Retry

open Lean Meta
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M148Short (Bound)
open Cleap.Bridge.M167Repair (reach)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M180Nearest (Plan)
open Cleap.Bridge.M180Seek (One Part Sought Way Changed questions? claim)
open Cleap.Bridge.NegFind (Found confirms? Why)
open Cleap.Bridge.NegShow (Asked)

/-! ## One single search -/

/-- The unknowns, the rows and the limits. -/
abbrev Finder : Type := Nat → List Con → Limits → Found

/-- The command's, for a change of an input. -/
def plain : Finder := fun n gs lim => NegFind.search n gs lim

/-- The same, and step M182's second search after a miss that it may repair. -/
def retry : Finder := fun n gs lim => match M144Stops.look n gs lim () with
  | (.stopped why, bs) => if M182Retry.missed bs then match M182Retry.again n gs lim with
      | .stopped _ => .stopped why
      | found => found
    else .stopped why
  | (found, _) => found

/-- The command's, for the plain reply. -/
def whole : Finder := fun n gs lim => (M182Retry.look n gs lim ()).1

/-- `g` has every answer of `f`. -/
def Keeps (f g : Finder) : Prop := ∀ n gs lim, (∀ why, f n gs lim ≠ .stopped why) → g n gs lim = f n gs lim

/-- **No answer of a single search is lost.** -/
theorem retry_keeps : Keeps plain retry := fun n gs lim h => by
  unfold plain at h ⊢
  rw [← M144Stops.look_search] at h ⊢
  unfold retry
  generalize M144Stops.look n gs lim () = r at h ⊢
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why => exact absurd rfl (h why)
  | _ => rfl

/-! ## The search for a change, with a finder -/

/-- `M167Seek.Question.ask`. -/
def askBy (f : Finder) (q : Question) (lim : Limits) (range : Option Nat) : Found :=
  f q.n (q.rows ++ (reach q.side q.today :: (range.map q.within).toList).map (Bound.row q.n (q.n - 1))) lim

/-- With the command's finder it is the command's question. -/
theorem askBy_plain (q : Question) (lim : Limits) (range : Option Nat) : askBy plain q lim range = q.ask lim range := rfl

/-- `M180Seek.narrow`. -/
def narrow (f : Finder) (q : Question) (lim : Limits) (first : NegFind.End) : (fuel lo : Nat) → (hi : Option Nat) → (width : Nat) → Option Derivation → Option M167Seek.Plan → Nat → One
  | 0, lo, _, _, D, plan, asked => ⟨asked, D.map (.upTo (q.at_ lo) · none), plan, some .limit⟩
  | fuel + 1, lo, hi, width, D, plan, asked =>
    let next := lo + width - 1
    let out := D.map (M167Repair.Found.upTo (q.at_ lo) · none)
    let go (d : Nat) := match askBy f q lim (some d) with
      | .no D => narrow f q lim first fuel (d + 1) hi (2 * width) (some D) plan (asked + 1)
      | .yes y => let p := q.plan y; narrow f q lim first fuel lo (some p.distance) width D (some p) (asked + 1)
      | .stopped w => ⟨asked + 1, out, plan, some w⟩
    match hi with
    | none => if q.side = .atMost ∧ q.today ≤ lo + 1 then ⟨asked, out, plan, some first⟩ else go (if q.side = .atMost then min next (q.today - 1) else next)
    | some h => if h ≤ lo then ⟨asked, out, plan, none⟩ else go (min next ((lo + h - 1) / 2))

/-- `M180Seek.one`. -/
def one (f : Finder) (q : Question) (lim : Limits) (hi : Option Nat) : One := match askBy f q lim (hi.map (· - 1)) with
  | .no D => ⟨1, some (match hi with | none => .never D | some h => .upTo (q.at_ h) D none), none, none⟩
  | .yes y => let p := q.plan y; narrow f q lim .limit 200 0 (some p.distance) 1 none (some p) 1
  | .stopped w => narrow f q lim w 200 0 hi 1 none none 1

/-- **The copy is the command's search.** -/
theorem narrow_plain (q : Question) (lim : Limits) (first : NegFind.End) : ∀ (fuel lo : Nat) (hi : Option Nat) (width : Nat) (D : Option Derivation) (plan : Option M167Seek.Plan) (asked : Nat),
    narrow plain q lim first fuel lo hi width D plan asked = M180Seek.narrow q lim first fuel lo hi width D plan asked
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, lo, hi, width, D, plan, asked => by
    unfold narrow M180Seek.narrow
    simp only [askBy_plain, narrow_plain q lim first fuel]
    rfl

theorem one_plain (q : Question) (lim : Limits) (hi : Option Nat) : one plain q lim hi = M180Seek.one q lim hi := by
  unfold one M180Seek.one
  simp only [askBy_plain, narrow_plain]
  rfl

/-- Where the search ends without a reason to be open, every question was answered. So a finder that keeps the answers brings the same. -/
theorem narrow_keeps {f g : Finder} (h : Keeps f g) (q : Question) (lim : Limits) (first : NegFind.End) : ∀ (fuel lo : Nat) (hi : Option Nat) (width : Nat) (D : Option Derivation) (plan : Option M167Seek.Plan) (asked : Nat),
    (narrow f q lim first fuel lo hi width D plan asked).why = none → narrow g q lim first fuel lo hi width D plan asked = narrow f q lim first fuel lo hi width D plan asked
  | 0, _, _, _, _, _, _ => nofun
  | fuel + 1, lo, hi, width, D, plan, asked => by
    have step (d : Nat) : ((match askBy f q lim (some d) with
        | .no D => narrow f q lim first fuel (d + 1) hi (2 * width) (some D) plan (asked + 1)
        | .yes y => narrow f q lim first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (asked + 1)
        | .stopped w => ⟨asked + 1, D.map (M167Repair.Found.upTo (q.at_ lo) · none), plan, some w⟩ : One)).why = none →
        (match askBy g q lim (some d) with
        | .no D => narrow g q lim first fuel (d + 1) hi (2 * width) (some D) plan (asked + 1)
        | .yes y => narrow g q lim first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (asked + 1)
        | .stopped w => ⟨asked + 1, D.map (M167Repair.Found.upTo (q.at_ lo) · none), plan, some w⟩ : One) =
        (match askBy f q lim (some d) with
        | .no D => narrow f q lim first fuel (d + 1) hi (2 * width) (some D) plan (asked + 1)
        | .yes y => narrow f q lim first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (asked + 1)
        | .stopped w => ⟨asked + 1, D.map (M167Repair.Found.upTo (q.at_ lo) · none), plan, some w⟩ : One) := by
      have same := h q.n (q.rows ++ (reach q.side q.today :: ((some d).map q.within).toList).map (Bound.row q.n (q.n - 1))) lim
      change (∀ why, askBy f q lim (some d) ≠ .stopped why) → askBy g q lim (some d) = askBy f q lim (some d) at same
      generalize askBy f q lim (some d) = a at same ⊢
      cases a with
      | no D' => rw [same nofun]; exact narrow_keeps h q lim first fuel _ _ _ _ _ _
      | yes y => rw [same nofun]; exact narrow_keeps h q lim first fuel _ _ _ _ _ _
      | stopped w => exact nofun
    unfold narrow
    cases hi with
    | none => dsimp only; split; exact nofun; exact step _
    | some k => dsimp only; split; exact fun _ => rfl; exact step _

/-- **What an alternative settles stays as it is**, unless its first question stopped. -/
theorem one_keeps {f g : Finder} (h : Keeps f g) {q : Question} {lim : Limits} {hi : Option Nat} (first : ∀ why, askBy f q lim (hi.map (· - 1)) ≠ .stopped why) (hs : (one f q lim hi).why = none) :
    one g q lim hi = one f q lim hi := by
  have same : askBy g q lim (hi.map (· - 1)) = askBy f q lim (hi.map (· - 1)) := h _ _ lim first
  unfold one at hs ⊢
  rw [same]
  generalize askBy f q lim (hi.map (· - 1)) = a at first hs ⊢
  cases a with
  | no D => rfl
  | yes y => exact narrow_keeps h q lim _ _ _ _ _ _ _ _ hs
  | stopped w => exact absurd rfl (first w)

/-! ## All alternatives, and both directions -/

/-- `M180Seek.ask`. -/
def ask (f : Finder) (q : Question) (lim : Limits) (hi : Option Nat) (old : Part) : MetaM (Part × Option M167Seek.Plan) := do
  if ← M144Stops.over then return (old, none)
  let t ← IO.monoNanosNow
  let o ← IO.lazyPure fun _ => one f q lim hi
  return (⟨(old.cost.1 + o.asked, old.cost.2 + ((← IO.monoNanosNow) - t) / 1000), o.out, o.why.map .stopped⟩, o.plan)

/-- `M180Seek.seek`. -/
def seek (f : Finder) (qs : List Question) (lim : Limits) : MetaM Sought := do
  let mut parts : Array (Question × Option Nat × Part) := #[]
  let mut plan : Option Plan := none
  let mut best : Option Nat := none
  for (q, w) in qs.zipIdx do
    let (one, p) ← ask f q lim best {}
    if let some p := p then
      best := some p.distance
      plan := some ⟨w, q.at_ p.distance, p.us⟩
    parts := parts.push (q, best, one)
  for w in List.range parts.size do
    let some (q, hi, old) := parts[w]? | continue
    if old.why.isSome ∧ best ≠ hi then
      let (one, p) ← ask f q lim best old
      if let some p := p then
        best := some p.distance
        plan := some ⟨w, q.at_ p.distance, p.us⟩
      parts := parts.set! w (q, best, one)
  return ⟨parts.toList.map (·.2.2), plan⟩

/-- `M180Seek.change`. -/
def change (f : Finder) (a : Asked) (i : Nat) (lim : Limits) : MetaM (Option Changed) := do
  let some (t, k, today, qs) ← questions? a i | return none
  let go (side : Side) : MetaM (Way × List (Nat × Nat)) := do
    let run : MetaM (Way × List (Nat × Nat)) := do
      let s ← seek f (qs side) lim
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

end Cleap.Bridge.M189Retry
