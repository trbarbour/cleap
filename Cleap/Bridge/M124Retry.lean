import Cleap.Bridge.M106Order

/-!
# Cleap.Bridge.M124Retry: the divided guards first, and the guards as they are after a stop (step M124, an experiment)

doc/TASK-LEAN-AFTER-976.md M124 (PR 1017); doc/reports/REPORT-M124.md. Step M106 found that dividing the guards by their common divisors before the search gives more answers, but it can lose a
point. Here a stop on the divided guards is followed by a second search on the guards as they are. The question is who pays for it.

* `Plan`: the limits of the first search, and those of the second one, which may depend on what the first one used. `keeping`: one budget for both, of which a part is kept for the second
  search. `shared` keeps nothing, so the second search has what is left. `extra`: the whole budget again.
* `retry`: the finder. **A request without a common divisor is searched once, with the whole budget** (`retry_primitive`).
* `spent_keeping`, `spent_extra`: what both searches use together is within the budget, or within twice the budget.
* `shared_keeps`, `extra_keeps`: no answer of the divided guards is lost, and it is the same answer. `extra_covers`: none of the guards as they are either. `retry_covers`: in general, what the
  second search answers with its own limits isn't lost.
* `closed_both`: "nothing new follows" is only said if both searches say so.
* `seek_excl`, `seek_result`: what the answers say of the original term, for each plan.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M124Retry

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M30Bound (Reply Stop)
open Cleap.Bridge.M46Allow (Found Limits Work Missed)
open Cleap.Bridge.M56Scale (changes scaled divides primitive)
open Cleap.Bridge.M106Order (Order find findPrimitive)

/-! ## Who pays -/

/-- What a search used of the two things that both searches pay for. -/
structure Used where
  steps : Nat
  divisors : Nat
  deriving DecidableEq, Repr

def used (w : Work) : Used := ⟨w.pivots, w.divisors⟩

/-- The limits that are left. Rounds and facts are limits of one search. -/
def Limits.less (lim : Limits) (u : Used) : Limits := { lim with pivots := lim.pivots - u.steps, divisors := lim.divisors - u.divisors }

structure Plan where
  first : Limits → Limits
  second : Limits → Used → Limits

/-- **One budget**, of which `part` is kept for the second search. That one has everything that the first one left. -/
def keeping (part : Limits → Used) : Plan := ⟨fun lim => Limits.less lim (part lim), Limits.less⟩

/-- Nothing is kept. -/
def shared : Plan := keeping fun _ => ⟨0, 0⟩

/-- One part in `k` of the budget is kept. -/
def reserved (k : Nat) : Plan := keeping fun lim => ⟨lim.pivots / k, lim.divisors / k⟩

/-- **The whole budget again** for the second search. -/
def extra : Plan := ⟨id, fun lim _ => lim⟩

/-! ## The finder -/

variable {n : Nat} {gs : List Con}

/-- An exclusion or a point. -/
def answered (r : Found n gs) : Bool := r.excludes || r.solves

/-- The stop after two stops. If one search came to an end where nothing new follows, the other one's stop counts, with its limit or its missed divisor. If neither did, a missed divisor
is named, the second search's before the first one's. -/
def together : Found n gs → Found n gs → Found n gs
  | .replied (.stopped .closed), r => r
  | r, .replied (.stopped .closed) => r
  | .short m why, .replied _ => .short m why
  | _, r => r

/-- The work of the first search, and of the second one if there was one. -/
structure Spent where
  first : Work
  second : Option Work
  deriving DecidableEq, Repr

def Spent.total (s : Spent) : Used := match s.second with
  | none => used s.first
  | some w => ⟨s.first.pivots + w.pivots, s.first.divisors + w.divisors⟩

/-- **The finder**: the guards divided by their common divisors, and after a stop the guards as they are. -/
def retry (o : Order) (p : Plan) (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × Spent :=
  if changes n gs = 0 then let e := find o lim n gs; (e.1, ⟨e.2, none⟩) else
  let e := findPrimitive o (p.first lim) n gs
  if answered e.1 then (e.1, ⟨e.2, none⟩) else
  let e' := find o (p.second lim (used e.2)) n gs
  (if answered e'.1 then e'.1 else together e.1 e'.1, ⟨e.2, some e'.2⟩)

/-! ## One search at a time -/

/-- **Nothing changes for a request without a common divisor**: one search with the whole budget, for each plan. -/
theorem retry_primitive (o : Order) (p : Plan) (lim : Limits) (h : changes n gs = 0) :
    retry o p lim n gs = ((find o lim n gs).1, ⟨(find o lim n gs).2, none⟩) := ite_eq_left h

theorem retry_first {o : Order} {p : Plan} {lim : Limits} (h : changes n gs ≠ 0) (ha : answered (findPrimitive o (p.first lim) n gs).1 = true) :
    retry o p lim n gs = ((findPrimitive o (p.first lim) n gs).1, ⟨(findPrimitive o (p.first lim) n gs).2, none⟩) :=
  (ite_eq_right h).trans (ite_eq_left ha)

theorem answered_together {r r' : Found n gs} (h : answered r = false) (h' : answered r' = false) : answered (together r r') = false := by
  unfold together
  split
  · exact h'
  · exact h
  · exact h
  · exact h'

/-- After a stop on the divided guards, there is an answer exactly if the second search has one. -/
theorem retry_second {o : Order} {p : Plan} {lim : Limits} (h : changes n gs ≠ 0) (ha : answered (findPrimitive o (p.first lim) n gs).1 = false) :
    answered (retry o p lim n gs).1 = answered (find o (p.second lim (used (findPrimitive o (p.first lim) n gs).2)) n gs).1 := by
  unfold retry
  rw [ite_eq_right h]
  dsimp only
  rw [ite_eq_right (by rw [ha]; exact Bool.false_ne_true)]
  dsimp only
  split
  · rfl
  · rename_i h2
    have h2 := Bool.eq_false_iff.mpr h2
    rw [answered_together ha h2, h2]

/-- **What the second search answers with its own limits isn't lost**, whether it comes to that search or not. -/
theorem retry_covers {o : Order} {p : Plan} {lim : Limits} (h : changes n gs ≠ 0)
    (ha : answered (find o (p.second lim (used (findPrimitive o (p.first lim) n gs).2)) n gs).1 = true) : answered (retry o p lim n gs).1 = true := by
  cases h1 : answered (findPrimitive o (p.first lim) n gs).1 with
  | true => rw [retry_first h h1]; exact h1
  | false => rw [retry_second h h1]; exact ha

/-! ## What a plan can't lose -/

theorem less_zero (lim : Limits) : Limits.less lim ⟨0, 0⟩ = lim := rfl

/-- **With one budget and nothing kept, each answer of the divided guards stays**, with its evidence. -/
theorem shared_keeps {o : Order} {lim : Limits} (h : changes n gs ≠ 0) (ha : answered (findPrimitive o lim n gs).1 = true) :
    (retry o shared lim n gs).1 = (findPrimitive o lim n gs).1 := congrArg Prod.fst (retry_first (p := shared) h ha)

theorem extra_keeps {o : Order} {lim : Limits} (h : changes n gs ≠ 0) (ha : answered (findPrimitive o lim n gs).1 = true) :
    (retry o extra lim n gs).1 = (findPrimitive o lim n gs).1 := congrArg Prod.fst (retry_first (p := extra) h ha)

/-- **With the whole budget again, no answer of the guards as they are is lost** either. It can be another answer of the same kind. -/
theorem extra_covers {o : Order} {lim : Limits} (ha : answered (find o lim n gs).1 = true) : answered (retry o extra lim n gs).1 = true := by
  by_cases h : changes n gs = 0
  · rw [retry_primitive o extra lim h]; exact ha
  · exact retry_covers (p := extra) h ha

/-- Two answers of different plans never contradict each other. -/
theorem agree {r r' : Found n gs} (h : r.excludes = true) : r'.solves = false := by
  cases h' : r'.solves with
  | false => rfl
  | true => obtain ⟨y, -, hy⟩ := Found.solvable h'; exact absurd hy (Found.unsolvable h y)

/-- **"Nothing new follows" is said only if both searches say so**, without a limit in the way and without a missed divisor. -/
theorem closed_both {r r' : Found n gs} : together r r' = .replied (.stopped .closed) ↔ r = .replied (.stopped .closed) ∧ r' = .replied (.stopped .closed) := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']; rfl⟩
  unfold together at h
  split at h
  · exact ⟨rfl, h⟩
  · rename_i hr
    exact absurd h hr
  · cases h
  · rename_i hr' _
    exact absurd h hr'

/-! ## The budget -/

theorem find_within (o : Order) (lim : Limits) : (find o lim n gs).2.pivots ≤ lim.pivots ∧ (find o lim n gs).2.divisors ≤ lim.divisors := ⟨Nat.sub_le .., Nat.sub_le ..⟩

/-- The divisions of the guards are paid for as well. -/
theorem primitive_within (o : Order) (lim : Limits) : (findPrimitive o lim n gs).2.pivots ≤ lim.pivots ∧ (findPrimitive o lim n gs).2.divisors ≤ lim.divisors := by
  unfold findPrimitive
  dsimp only
  split
  · exact find_within o lim
  · rename_i h
    have := find_within (n := n) (gs := scaled n gs) o { lim with divisors := lim.divisors - changes n gs }
    exact ⟨this.1, by have := this.2; dsimp only at this ⊢; omega⟩

/-- **One budget is one budget**: both searches together stay within it, whatever part is kept. -/
theorem spent_keeping (o : Order) (part : Limits → Used) (lim : Limits) :
    (retry o (keeping part) lim n gs).2.total.steps ≤ lim.pivots ∧ (retry o (keeping part) lim n gs).2.total.divisors ≤ lim.divisors := by
  have h1 := primitive_within (n := n) (gs := gs) o ((keeping part).first lim)
  have h2 := find_within (n := n) (gs := gs) o ((keeping part).second lim (used (findPrimitive o ((keeping part).first lim) n gs).2))
  have h3 : ((keeping part).first lim).pivots ≤ lim.pivots ∧ ((keeping part).first lim).divisors ≤ lim.divisors := ⟨Nat.sub_le .., Nat.sub_le ..⟩
  have h4 : ((keeping part).second lim (used (findPrimitive o ((keeping part).first lim) n gs).2)).pivots = lim.pivots - (findPrimitive o ((keeping part).first lim) n gs).2.pivots ∧
      ((keeping part).second lim (used (findPrimitive o ((keeping part).first lim) n gs).2)).divisors = lim.divisors - (findPrimitive o ((keeping part).first lim) n gs).2.divisors := ⟨rfl, rfl⟩
  unfold retry
  split
  · exact find_within o lim
  · dsimp only
    split
    · exact ⟨Nat.le_trans h1.1 h3.1, Nat.le_trans h1.2 h3.2⟩
    · dsimp only [Spent.total]
      exact ⟨by omega, by omega⟩

/-- With the whole budget again it is at most twice the budget. -/
theorem spent_extra (o : Order) (lim : Limits) :
    (retry o extra lim n gs).2.total.steps ≤ 2 * lim.pivots ∧ (retry o extra lim n gs).2.total.divisors ≤ 2 * lim.divisors := by
  have h1 := primitive_within (n := n) (gs := gs) o lim
  have h2 := find_within (n := n) (gs := gs) o lim
  unfold retry
  split
  · dsimp only [Spent.total, used]; exact ⟨by omega, by omega⟩
  · dsimp only [extra, id]
    split
    · dsimp only [Spent.total, used]; exact ⟨by omega, by omega⟩
    · dsimp only [Spent.total]; exact ⟨by omega, by omega⟩

/-! ## What an answer says of the original term -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {o : Order} {p : Plan} {lim : Limits}

/-- The finder on the guards of a request. -/
def seek (o : Order) (p : Plan) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Spent := retry o p lim _ _

theorem seek_excl (h : (seek o p lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

/-- In the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek o p lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M124Retry
