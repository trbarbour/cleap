import Cleap.Bridge.M182Retry

/-!
# Cleap.Bridge.M194Stops: the search of `#logic_neg_find`, and what stopped it (steps M194 and M194A)

doc/reports/REPORT-M194.md, doc/reports/REPORT-M194A.md; doc/trace/M194.md, doc/trace/M194A.md. **`look` is the search that the command calls**: step M182's two searches. It gives an answer, or what stopped both.

* `look_same`: the answer is that of `M182Retry.look`, so its theorems hold here too.
* `whyNot_missed`: the message says that no second search was made exactly where none is.

The words are in `Cleap.Bridge.M194Words`.
-/

namespace Cleap.Bridge.M194Stops

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.NegFind (Found)
open Cleap.Bridge.M182Retry (missed small order)
open Cleap.Bridge.M194Words

/-- What a search has found, before any check. A point has the innermost unknown first. -/
inductive Answer where
  | no (D : Derivation)
  | yes (y : List Nat)

def isSteps (b : Barrier) : Bool := b matches .steps
def isTable (b : Barrier) : Bool := b matches .table _
def isDivision (b : Barrier) : Bool := b matches .divisor _

/-- Why no second search is made after these limits, or `none` where one is. -/
def whyNot (bs : List Barrier) : Option WhyNot :=
  if bs.any isSteps then some .steps
  else if bs.any isTable then some .table
  else if bs.any isDivision then none
  else some .complete

/-- `M182Retry.again`, with what was in its way. -/
def again (n : Nat) (gs : List Con) (lim : Limits) : Found × List Barrier :=
  let r := M175Order.runBy order n gs (small lim)
  (M144Stops.foundOf r, r.barriers)

/-- **The command's search**: an answer, or what stopped both searches. Never inlined, so that it runs where it is asked. -/
@[noinline] def look (n : Nat) (gs : List Con) (lim : Limits) : Unit → Except Stops Answer := fun _ =>
  match M174Divide.look n gs lim () with
  | (.no D, _) => .ok (.no D)
  | (.yes y, _) => .ok (.yes y)
  | (.stopped why, bs) => match whyNot bs with
    | some w => .error ⟨⟨lim, why, bs⟩, .skipped w⟩
    | none => match again n gs lim with
      | (.no D, _) => .ok (.no D)
      | (.yes y, _) => .ok (.yes y)
      | (.stopped later, cs) => .error ⟨⟨lim, why, bs⟩, .stopped ⟨small lim, later, cs⟩⟩

/-- Without the reasons. -/
def found : Except Stops Answer → Found
  | .ok (.no D) => .no D
  | .ok (.yes y) => .yes y
  | .error s => .stopped s.first.why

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

/-- **It is step M182's search**, with an answer where that has one, and the same one. -/
theorem look_same (n : Nat) (gs : List Con) (lim : Limits) : found (look n gs lim ()) = (M182Retry.look n gs lim ()).1 := by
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
      show _ = (if true = true then _ else _ : Found × List Barrier).1
      rw [ite_eq_left rfl]
      have ha : M182Retry.again n gs lim = (again n gs lim).1 := rfl
      rw [ha]
      obtain ⟨g, cs⟩ := again n gs lim
      cases g <;> rfl
  | _ => rfl

end Cleap.Bridge.M194Stops
