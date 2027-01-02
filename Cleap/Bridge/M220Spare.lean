import Cleap.Bridge.M212Fall

/-!
# Cleap.Bridge.M220Spare: up to two equal parts for the check of a found result (steps M220 and M220A)

doc/TASK-LEAN-AFTER-1635.md M220; doc/reports/REPORT-M220.md. Step M212 found answers of the table that step M197A's rule loses: the check of a found result has one equal part, is stopped just before its end, and the table then has too little. A smaller part would lose answers that checks give now. So the one rule of this step gives more:

* `spare`: up to **two** equal parts, but the second only where each alternative that comes after can still have both of its parts, one for its search and one for a check, within three quarters of the whole limit.
* `accepts_mono`: **no answer of a check is lost**, against `share`, the rule of step M197A.
* `ran_spare`, `spare_le_left`: **the spending inequality.** A failed check costs the table at most one equal part more than with `share`, and two more than without any. So an answer of the table can still be lost, if it had less than that.
* `three_quarters`: with nothing over, a round leaves the table a quarter of the whole limit, as `M197Found.three_quarters` has it for `share`. What the searches are over comes on top.
* `failed_costs`, `less_misses`: **no rule avoids both kinds of loss.** Whatever it allows is lost to the table if the check fails, and one that allows less than another misses a check that the other accepts.

`#logic_neg_find` has this rule since step M220A, by Tim's choice of 1 January 2027 (`M186Policy.late`). No command reads this module.
-/

namespace Cleap.Bridge.M220Spare

open Cleap.Bridge.M186Policy (remaining)
open Cleap.Bridge.M197Found (Allowance Rule left share)

/-- **The rule of this step.** Of what was used, `over` was over what the pieces were allowed. That doesn't count against the second part, since no rule can bound it. Three times the limit of the fast way is three quarters of the whole limit. -/
def spare : Rule := fun others over limit used all _ _ => M186Policy.late over limit used all others

/-- No check gets less than now. -/
theorem share_le_spare (others over limit used all part gone : Nat) : share limit used all part gone ≤ spare others over limit used all part gone := Nat.le_max_left _ _

/-- And at most one equal part more. -/
theorem spare_le_share (others over limit used all part gone : Nat) : spare others over limit used all part gone ≤ share limit used all part gone + limit / all := by
  unfold spare M186Policy.late share remaining
  generalize limit / all = e
  generalize 3 * limit - 2 * others * e - (used - over) = x
  simp only [Nat.max_def, Nat.min_def]
  repeat' split
  all_goals omega

/-! ## A round, as a model -/

/-- One alternative: its search would use `search`, and is over by `over`. If it finds a result, `check` has what its check needs, and what it is over by if it is stopped. The second reading of the query is one without a result. -/
structure Step where
  all : Nat
  others : Nat
  search : Nat
  over : Nat
  check : Option (Nat × Nat) := none

/-- What was used, in the pieces' parts and beyond them. -/
structure Used where
  inside : Nat
  over : Nat
  deriving DecidableEq, Repr

def Used.sum (u : Used) : Nat := u.inside + u.over

/-- After the search. -/
def Step.searched (limit : Nat) (s : Step) (u : Used) : Used := ⟨u.inside + min s.search (remaining limit u.sum s.all 0), u.over + s.over⟩

/-- What the check may use. -/
def Step.allowed (r : Rule) (limit : Nat) (s : Step) (u : Used) : Nat :=
  let v := s.searched limit u
  r s.others v.over limit v.sum s.all (remaining limit u.sum s.all 0) (v.sum - u.sum)

/-- After the alternative, where no check is accepted. -/
def Step.after (r : Rule) (limit : Nat) (s : Step) (u : Used) : Used :=
  let v := s.searched limit u
  match s.check with
  | none => v
  | some (c, o) => ⟨v.inside + min c (s.allowed r limit u), v.over + o⟩

/-- What the fast way has used when the table is asked, all checks having failed. -/
def ran (r : Rule) (limit : Nat) : List Step → Used → Used
  | [], u => u
  | s :: ss, u => ran r limit ss (s.after r limit u)

/-- Whether some check has what it needs. -/
def accepts (r : Rule) (limit : Nat) : List Step → Used → Bool
  | [], _ => false
  | s :: ss, u => (s.check.any fun c => c.1 ≤ s.allowed r limit u) || accepts r limit ss (s.after r limit u)

/-- An equal part for each found result. -/
def parts (limit : Nat) (ss : List Step) : Nat := (ss.map fun s => if s.check.isSome then limit / s.all else 0).sum

/-! ## What a failed check costs -/

/-- With `share`, `d` more before an alternative are at most `d` more after it, and not less. -/
theorem after_later (limit : Nat) (s : Step) {u v : Used} {d : Nat} (h0 : u.sum ≤ v.sum) (h : v.sum ≤ u.sum + d) :
    (s.after share.rule limit u).sum ≤ (s.after share.rule limit v).sum ∧ (s.after share.rule limit v).sum ≤ (s.after share.rule limit u).sum + d := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  unfold Step.after Step.allowed Step.searched Used.sum M197Found.Allowance.rule share remaining at *
  simp only at *
  generalize limit / s.all = e
  cases s.check with
  | none => constructor <;> simp only [Nat.max_def, Nat.min_def] <;> repeat' split
            all_goals omega
  | some p =>
    obtain ⟨c, o⟩ := p
    simp only
    have up : ∀ x y n m k : Nat, x ≤ y → y ≤ x + k → x + min n (max (m - x) e) ≤ y + min n (max (m - y) e) ∧ y + min n (max (m - y) e) ≤ x + min n (max (m - x) e) + k := by
      intro x y n m k h1 h2
      constructor <;> simp only [Nat.max_def, Nat.min_def] <;> repeat' split
      all_goals omega
    have one := up _ _ s.search limit d h0 h
    have two := up (a + min s.search (max (limit - (a + b)) e) + (b + s.over)) (a' + min s.search (max (limit - (a' + b')) e) + (b' + s.over)) c limit d (by omega) (by omega)
    constructor <;> omega

theorem ran_later (limit : Nat) : ∀ (ss : List Step) {u v : Used} {d : Nat}, u.sum ≤ v.sum → v.sum ≤ u.sum + d → (ran share.rule limit ss v).sum ≤ (ran share.rule limit ss u).sum + d
  | [], _, _, _, _, h => h
  | s :: ss, _, _, _, h0, h =>
    have a := after_later limit s h0 h
    ran_later limit ss a.1 a.2

theorem after_spare (limit : Nat) (s : Step) (u : Used) :
    (s.after share.rule limit u).sum ≤ (s.after spare limit u).sum ∧ (s.after spare limit u).sum ≤ (s.after share.rule limit u).sum + if s.check.isSome then limit / s.all else 0 := by
  unfold Step.after
  cases s.check with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some p =>
    have h1 : s.allowed share.rule limit u ≤ s.allowed spare limit u := share_le_spare _ _ _ _ _ (remaining limit u.sum s.all 0) 0
    have h2 : s.allowed spare limit u ≤ s.allowed share.rule limit u + limit / s.all := spare_le_share _ _ _ _ _ (remaining limit u.sum s.all 0) 0
    simp only [Option.isSome_some, ite_true, Used.sum]
    constructor <;> omega

/-- **The spending inequality**: if all checks fail, the fast way uses at most one equal part more for each found result than with `share`. `M212Fall.ran_share` compares that one with no part at all, so together it is two. -/
theorem ran_spare (limit : Nat) : ∀ (ss : List Step) (u : Used), (ran spare limit ss u).sum ≤ (ran share.rule limit ss u).sum + parts limit ss
  | [], _ => Nat.le_refl _
  | s :: ss, u => by
    have a := after_spare limit s u
    have b := ran_spare limit ss (s.after spare limit u)
    have c := ran_later limit ss a.1 a.2
    simp only [ran, parts, List.map_cons, List.sum_cons] at b ⊢
    omega

/-- One check against what its search left, the rule before step M197A. -/
theorem spare_le_left (others over limit before all gone : Nat) :
    spare others over limit (before + gone) all (remaining limit before all others) gone ≤ left limit (before + gone) all (remaining limit before all others) gone + 2 * (limit / all) := by
  have h1 := spare_le_share others over limit (before + gone) all (remaining limit before all others) gone
  have h2 := M212Fall.share_le_left limit before all gone others
  omega

/-! ## No answer of a check is lost -/

/-- The same is used with both rules, or the fast way's limit is, so that `share` gives an equal part. -/
def Near (limit : Nat) (u v : Used) : Prop := u.sum = v.sum ∨ (limit ≤ u.sum ∧ limit ≤ v.sum)

theorem searched_near {limit : Nat} (s : Step) {u v : Used} (h : Near limit u v) : Near limit (s.searched limit u) (s.searched limit v) := by
  obtain h | ⟨h1, h2⟩ := h
  · refine .inl ?_
    have hu : (s.searched limit u).sum = u.sum + min s.search (remaining limit u.sum s.all 0) + s.over := by simp only [Step.searched, Used.sum]; omega
    have hv : (s.searched limit v).sum = v.sum + min s.search (remaining limit v.sum s.all 0) + s.over := by simp only [Step.searched, Used.sum]; omega
    rw [hu, hv, h]
  · refine .inr ⟨Nat.le_trans h1 ?_, Nat.le_trans h2 ?_⟩ <;> simp only [Step.searched, Used.sum] <;> omega

theorem allowed_near {limit : Nat} (s : Step) {u v : Used} (h : Near limit u v) : s.allowed share.rule limit u ≤ s.allowed spare limit v := by
  have g := searched_near s h
  refine Nat.le_trans ?_ (share_le_spare _ _ _ _ _ 0 0)
  show remaining limit (s.searched limit u).sum s.all 0 ≤ remaining limit (s.searched limit v).sum s.all 0
  obtain g | ⟨g1, g2⟩ := g
  · rw [g]; exact Nat.le_refl _
  · unfold remaining
    rw [Nat.sub_eq_zero_of_le g1]
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_max_right _ _⟩

/-- **Where a check is accepted with `share`, one is with this.** -/
theorem accepts_mono (limit : Nat) : ∀ (ss : List Step) {u v : Used}, Near limit u v → accepts share.rule limit ss u = true → accepts spare limit ss v = true
  | [], _, _, _, h => h
  | s :: ss, u, v, near, h => by
    have more := allowed_near s near
    have g := searched_near s near
    simp only [accepts, Bool.or_eq_true] at h ⊢
    cases hc : s.check with
    | none =>
      rw [hc] at h
      obtain h | h := h
      · exact absurd h (by simp)
      · refine .inr (accepts_mono limit ss ?_ h)
        simpa only [Step.after, hc] using g
    | some p =>
      obtain ⟨c, o⟩ := p
      rw [hc] at h
      simp only [Option.any_some, decide_eq_true_eq] at h ⊢
      by_cases yes : c ≤ s.allowed spare limit v
      · exact .inl yes
      · obtain h | h := h
        · exact absurd (Nat.le_trans h more) yes
        · refine .inr (accepts_mono limit ss (.inr ?_) h)
          -- Both checks are stopped, and each had at least all that was left.
          have all1 : limit - (s.searched limit u).sum ≤ s.allowed share.rule limit u := Nat.le_max_left _ _
          have all2 : limit - (s.searched limit v).sum ≤ s.allowed spare limit v := Nat.le_trans (Nat.le_max_left _ _) (share_le_spare _ _ _ _ _ 0 0)
          simp only [Step.after, hc, Used.sum] at all1 all2 ⊢
          constructor <;> omega

/-! ## What is left for the table -/

/-- The alternatives of one round of `all`, in their order: `others` counts down to 0. -/
def Round (all : Nat) : List Step → Prop
  | [] => True
  | s :: ss => s.all = all ∧ s.others = ss.length ∧ Round all ss

theorem inside_within {limit all : Nat} : ∀ (ss : List Step) (u : Used), Round all ss → ss.length ≤ all → u.inside + 2 * ss.length * (limit / all) ≤ 3 * limit → (ran spare limit ss u).inside ≤ 3 * limit
  | [], u, _, _, h => by simpa [ran] using h
  | s :: ss, u, ⟨ha, ho, hr⟩, few, h => by
    have fit : (ss.length + 1) * (limit / all) ≤ limit := Nat.le_trans (Nat.mul_le_mul_right _ few) (Nat.mul_div_le limit all)
    refine inside_within ss _ hr (Nat.le_trans (Nat.le_succ _) few) ?_
    have e1 : 2 * (ss.length + 1) * (limit / all) = 2 * ss.length * (limit / all) + 2 * (limit / all) := by rw [Nat.mul_add, Nat.add_mul]
    have e2 : 2 * ((ss.length + 1) * (limit / all)) = 2 * ss.length * (limit / all) + 2 * (limit / all) := by rw [← Nat.mul_assoc, e1]
    rw [List.length_cons, e1] at h
    unfold Step.after Step.allowed Step.searched spare M186Policy.late Used.sum remaining
    simp only [ha, ho]
    generalize 2 * ss.length * (limit / all) = l at *
    generalize (ss.length + 1) * (limit / all) = m at *
    generalize limit / all = e at *
    have hs : u.inside + min s.search (max (limit - (u.inside + u.over)) e) ≤ max limit (u.inside + e) := by
      simp only [Nat.max_def, Nat.min_def]
      repeat' split
      all_goals omega
    have hm : max limit (u.inside + e) + e + l ≤ 3 * limit := by
      simp only [Nat.max_def]
      split <;> omega
    generalize u.inside + min s.search _ = a at hs ⊢
    cases s.check with
    | none => show a + l ≤ _; omega
    | some p =>
      have out : a + (u.over + s.over) - (u.over + s.over) = a := Nat.add_sub_cancel _ _
      simp only [out]
      have ht : limit - (a + (u.over + s.over)) ≤ limit - a := Nat.sub_le_sub_left (Nat.le_add_right _ _) _
      generalize limit - (a + (u.over + s.over)) = t at ht ⊢
      have base : max limit (u.inside + e) ≤ 3 * limit - e - l := by omega
      generalize max limit (u.inside + e) = b at hs base hm
      show a + min p.1 (max (max t e) (min (2 * e) (3 * limit - l - a))) + l ≤ 3 * limit
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) ?_
      simp only [Nat.max_def, Nat.min_def]
      repeat' split
      all_goals omega

/-- **With nothing over, a round leaves the table a quarter of the whole limit**, however many checks fail. `limit` is the fast way's, a quarter itself. With `share` it is the same (`M197Found.three_quarters`). -/
theorem three_quarters {limit all : Nat} (ss : List Step) (round : Round all ss) (few : ss.length ≤ all) : (ran spare limit ss ⟨0, 0⟩).inside ≤ 3 * limit := by
  refine inside_within ss _ round few ?_
  have h1 := Nat.mul_le_mul_right (limit / all) few
  have h2 := Nat.mul_div_le limit all
  rw [Nat.mul_assoc]
  simp only
  omega

/-! ## No rule avoids both losses -/

/-- **Whatever a rule allows is lost to the table**, if the check needs one more. -/
theorem failed_costs (r : Rule) (limit : Nat) (s : Step) (u : Used) :
    let s' := { s with check := some (s.allowed r limit u + 1, 0) }
    accepts r limit [s'] u = false ∧ (s'.after r limit u).sum = (s.searched limit u).sum + s.allowed r limit u := by
  refine ⟨?_, ?_⟩
  · show (decide (s.allowed r limit u + 1 ≤ s.allowed r limit u) || false) = false
    rw [Bool.or_false]
    exact decide_eq_false (Nat.not_succ_le_self _)
  · show _ + min (s.allowed r limit u + 1) (s.allowed r limit u) + _ = _
    rw [Nat.min_eq_right (Nat.le_succ _)]
    show (s.searched limit u).inside + _ + ((s.searched limit u).over + 0) = (s.searched limit u).inside + (s.searched limit u).over + _
    omega

/-- **And a rule that allows less than another misses a check that the other accepts.** So a rule can't avoid both kinds of loss without knowing what a check needs. -/
theorem less_misses (r r' : Rule) (limit : Nat) (s : Step) (u : Used) (h : s.allowed r limit u < s.allowed r' limit u) :
    let s' := { s with check := some (s.allowed r' limit u, 0) }
    accepts r' limit [s'] u = true ∧ accepts r limit [s'] u = false := by
  refine ⟨?_, ?_⟩
  · show (decide (s.allowed r' limit u ≤ s.allowed r' limit u) || false) = true
    rw [Bool.or_false]
    exact decide_eq_true (Nat.le_refl _)
  · show (decide (s.allowed r' limit u ≤ s.allowed r limit u) || false) = false
    rw [Bool.or_false]
    exact decide_eq_false (Nat.not_le_of_lt h)

end Cleap.Bridge.M220Spare
