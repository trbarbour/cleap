/-!
# Cleap.Bridge.M186Policy: how the alternatives of a query share the time of the fast way (steps M186, M186A, M193A and M197A)

doc/reports/REPORT-M186.md, doc/reports/REPORT-M186A.md; doc/trace/M186.md, doc/trace/M186A.md. `#logic_neg_find` searches the alternatives of a query with choices one after the other (`M178Find.search`). A search can't be stopped, so one may use
more than it is allowed, and an easy one uses hardly anything.

* `Policy`: **how much the next alternative may use**, as a pure function of the limit, of what has been used, and of the alternatives that are left.
* `remaining`: **the command's**, by Tim's choice of 30 December 2026. Each one may use all that is left, and never less than an equal part (`equal_le_remaining`). `remaining_within` bounds what they use together, and `remaining_with_check` that with the joint check of "no result", which is one more part (step M193A).
* `total_within`: **the bound for all that the command does with this rule**, also with a check for each found result (step M197A), a second reading of the query (step M202A), and what the searches are over.
* `equal`: an equal part for each, the command's before.
-/

namespace Cleap.Bridge.M186Policy

/-- **The heartbeats for the next alternative**: of `limit` for the fast way, `used` are gone, and it is the first of `left + 1` that are left of `all`. -/
def Policy : Type := (limit used all left : Nat) → Nat

/-- An equal part, whatever the others used: the command's until step M186A. -/
def equal : Policy := fun limit _ all _ => limit / all

/-- **All that is left**, and never less than `equal` gives: the command's. -/
def remaining : Policy := fun limit used all _ => max (limit - used) (limit / all)

/-- No alternative has less than with equal parts. -/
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

/-- **With the joint check of "no result" as one more part** (step M193A): where no part exceeds what it may use, all of them use at most two and a half times the limit of the fast way, which is five eighths of the whole limit. What a search uses beyond its part comes on top, since it can't be
stopped (`M193Final.total_within`). -/
theorem remaining_with_check {limit all : Nat} (h : 2 ≤ all) (use : Nat → Nat → Nat) : spent remaining limit all use (all + 1) 0 ≤ 2 * limit + limit / 2 := by
  refine Nat.le_trans (remaining_within use) ?_
  have h1 := Nat.mul_div_le limit all
  have h2 := Nat.div_le_div_left h (by decide : 0 < 2) (a := limit)
  rw [Nat.succ_mul, Nat.max_eq_left (Nat.zero_le _)]
  omega

/-- A piece of the fast way's work: it would use `inside`, but no more than it may, and is over by `over`, since a search can't be stopped. `all` is the number of alternatives of its round. It is 0 for work that has only what is left and no equal part. -/
structure Load where
  all : Nat
  inside : Nat
  over : Nat

/-- What has been used after the pieces, one after the other. -/
def total (limit : Nat) : List Load → (used : Nat) → Nat
  | [], used => used
  | p :: ps, used => total limit ps (used + min p.inside (remaining limit used p.all 0) + p.over)

/-- The equal parts of the pieces. -/
def shares (limit : Nat) (ps : List Load) : Nat := (ps.map fun p => limit / p.all).sum

def overs (ps : List Load) : Nat := (ps.map (·.over)).sum

/-- **The bound of the fast way** (step M197A): its limit, an equal part for each piece but the first, and all that the pieces are over. So one more check costs the table at most one equal part. The bound is reached (`Cleap.Tests.M197Tests`). -/
theorem total_within (limit : Nat) : ∀ (p : Load) (ps : List Load) (used : Nat), total limit (p :: ps) used ≤ max limit (used + limit / p.all) + shares limit ps + overs (p :: ps)
  | p, [], used => by
    simp only [total, shares, overs, remaining, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    generalize limit / p.all = e
    simp only [Nat.max_def, Nat.min_def]
    repeat' split
    all_goals omega
  | p, q :: ps, used => by
    refine Nat.le_trans (total_within limit q ps _) ?_
    simp only [shares, overs, remaining, List.map_cons, List.sum_cons]
    generalize (ps.map fun p => limit / p.all).sum = s
    generalize (ps.map (·.over)).sum = o
    generalize limit / p.all = e
    generalize limit / q.all = f
    simp only [Nat.max_def, Nat.min_def]
    repeat' split
    all_goals omega

theorem equal_within {limit all : Nat} (use : Nat → Nat → Nat) : ∀ {left used : Nat}, spent equal limit all use left used ≤ used + left * (limit / all)
  | 0, used => by show used ≤ _; omega
  | left + 1, used => by
    refine Nat.le_trans (equal_within (left := left) use) ?_
    have h1 : min (use left used) (equal limit used all left) ≤ limit / all := Nat.min_le_right _ _
    rw [Nat.succ_mul]
    omega

end Cleap.Bridge.M186Policy
