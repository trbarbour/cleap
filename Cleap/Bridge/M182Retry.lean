import Cleap.Bridge.M174Divide
import Cleap.Bridge.M175Order

/-!
# Cleap.Bridge.M182Retry: a small second search after a missed division (steps M182, M182A, M189A and M199A)

doc/TASK-LEAN-AFTER-1379.md M182; doc/reports/REPORT-M182.md, doc/reports/REPORT-M182A.md. The search of `#logic_neg_find` tries 1,000 divisions at most. If that is what stopped it, a second search may find what the first one missed.

* `missed`: **which misses are worth it.** A division wasn't tried, and neither the steps nor a table were at their limit.
* `small`: the second search's limits, about a quarter of the first one's. Sums may have 1,024 bits in every round.
* `again`: the second search. Easy facts are divided first (step M175), and it gets **the guards as they were written**. The first search has them divided by their common divisors, and that has cost some points.
* `look`: the command's two searches: that search, and `again` after such a miss. The command calls it through `M194Stops.look`, which also says what stopped them. `look_keeps`: **an answer of the first search is never lost or changed.** `look_cases`: nothing else can come of it.
* `find`: the same without dividing the guards first. It was the search for a change of an input from step M189A until step M199A, which uses `look` for it too. Only studies call it now. `find_keeps`: nothing is lost there either.

**Nothing here is trusted**: each answer brings its evidence, and the kernel checks it on the query.
-/

namespace Cleap.Bridge.M182Retry

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.M144Stops (foundOf)
open Cleap.Bridge.M175Order (Order firstOf easy runBy)
open Cleap.Bridge.NegFind (Found)

/-- A division wasn't tried, and the search ended neither at the limit for its steps nor at a table with too long numbers. -/
def missed (bs : List Barrier) : Bool := bs.any (· matches .divisor _) && !bs.any fun b => b matches .steps || b matches .table _

/-- The limits of the second search. -/
def small (lim : Limits) : Limits := { M145Equal.wider lim 1024 1024 with pivots := 500, divisors := 300, facts := 40 }

/-- Easy facts first: those whose divisions all fit into the trials of one search of the command, with sums of 128 bits. -/
def order : Order := firstOf (easy 128 1000)

/-- **The second search.** -/
def again (n : Nat) (gs : List Con) (lim : Limits) : Found := foundOf (runBy order n gs (small lim))

/-- **The first search, and the second one after a miss that it may repair.** With it, what stopped the first search. -/
@[noinline] def look (n : Nat) (gs : List Con) (lim : Limits) : Unit → Found × List Barrier := fun _ =>
  match M174Divide.look n gs lim () with
  | (.stopped why, bs) => if missed bs then match again n gs lim with
      | .stopped _ => (.stopped why, bs)
      | found => (found, bs)
    else (.stopped why, bs)
  | r => r

/-- **Nothing is lost.** -/
theorem look_keeps {n : Nat} {gs : List Con} {lim : Limits} (h : ∀ why, (M174Divide.look n gs lim ()).1 ≠ .stopped why) : look n gs lim () = M174Divide.look n gs lim () := by
  unfold look
  generalize M174Divide.look n gs lim () = r at h ⊢
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why => exact absurd rfl (h why)
  | _ => rfl

/-- **The first search on the guards as they were written, and the second one after a miss that it may repair.** From step M189A until step M199A the search for a change of an input asked each of its questions so. -/
def find (n : Nat) (gs : List Con) (lim : Limits) : Found := match M144Stops.look n gs lim () with
  | (.stopped why, bs) => if missed bs then match again n gs lim with
      | .stopped _ => .stopped why
      | found => found
    else .stopped why
  | (found, _) => found

/-- **No answer of the first search is lost or changed.** -/
theorem find_keeps {n : Nat} {gs : List Con} {lim : Limits} (h : ∀ why, NegFind.search n gs lim ≠ .stopped why) : find n gs lim = NegFind.search n gs lim := by
  rw [← M144Stops.look_search] at h ⊢
  unfold find
  generalize M144Stops.look n gs lim () = r at h ⊢
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why => exact absurd rfl (h why)
  | _ => rfl

/-- **The reply is the first search's or an answer of the second.** -/
theorem look_cases (n : Nat) (gs : List Con) (lim : Limits) : look n gs lim () = M174Divide.look n gs lim () ∨
    (look n gs lim ()).1 = again n gs lim ∧ (look n gs lim ()).2 = (M174Divide.look n gs lim ()).2 ∧ (∀ why, again n gs lim ≠ .stopped why) ∧ missed (M174Divide.look n gs lim ()).2 = true := by
  unfold look
  generalize M174Divide.look n gs lim () = r
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why =>
    dsimp only
    split
    · next hm =>
      cases again n gs lim with
      | stopped _ => exact .inl rfl
      | _ => exact .inr ⟨rfl, rfl, nofun, hm⟩
    · exact .inl rfl
  | _ => exact .inl rfl

end Cleap.Bridge.M182Retry
