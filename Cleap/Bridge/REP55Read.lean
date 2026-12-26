import Cleap.Bridge.REP39Demand
import Cleap.Bridge.REP44Source

/-!
# Cleap.Bridge.REP55Read: the count of every program from its source, after a last demand (step REP55, an experiment)

doc/TASK-LEAN-AFTER-754.md, "REP55"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP55.md. Step REP44 counts from the
source alone, if the result is read. Step REP39 makes every result readable by a last match. Here both are joined, for programs
without labels: no check on the source is left.

* `Raw.read r` is `match r with | true => true | false => false`. The source has the same results (`Raw.read_outcomes`).
* **`Raw.count_read`**: the count, at positive fuel and with a budget of at least `r.nodes`, the bound of the program **before**
  the change. `Raw.count_read_from` has every place in the supply and every first label.
* The reason is `Raw.inner`, which puts the match at the ends of the program instead of around it. **`inner_run`**: both have the
  same term. **`inner_nodes`**: `inner` has the bound of `r`. `Raw.nodes_read`: the bound of `read` itself is never smaller.
* **`Raw.opens_nodes`**: so the bound of a program leaves room for two more nodes for each answer that is open.
* `Raw.count_halves`: the same count from the program as it is, if open answers are split afterwards.

**No command, rule or table reads this module**, and the generator doesn't add the match.
-/

namespace Cleap.REP35.Raw

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP36 Cleap.REP39

/-! ## The demand, around the program and at its ends -/

/-- **The last demand**: `match r with | true => true | false => false`. -/
def read {Γ : Nat} (r : Raw Γ) : Raw Γ := .test r (.lit true) (.lit false)

/-- The same demand below the alternatives and the `let`s at the head. Only a device for proofs. -/
def inner : {Γ : Nat} → Raw Γ → Raw Γ
  | _, or a b => .or (inner a) (inner b)
  | _, bind e body => .bind e (inner body)
  | _, r => r.read

/-- The labels are those of `r`. -/
theorem read_alloc {Γ : Nat} (r : Raw Γ) (k : Nat) : r.read.alloc k = ((r.alloc k).1.read, (r.alloc k).2) := rfl

/-- The result is read, whatever `r` returns. -/
theorem read_settled (r : Raw 0) : r.read.settled = true := rfl

/-- **The source has the same results**, in the same order and each as often, failures included. -/
theorem read_outcomes {Γ : Nat} (r : Raw Γ) (env : Fin Γ → Option Bool) : r.read.outcomes env = r.outcomes env := by
  show (r.outcomes env).flatMap _ = _
  induction r.outcomes env with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih]
    match x with
    | none | some true | some false => rfl

theorem read_ways (r : Raw 0) (v : Bool) : r.read.ways v = r.ways v := by unfold ways; rw [read_outcomes]

theorem read_alternatives {Γ : Nat} (r : Raw Γ) : r.read.alternatives = r.alternatives := List.append_nil _

/-- No draw is added, so the world is that of `r`, at every place and first label. -/
theorem read_world (ι : Names) (k : Nat) (r : Raw 0) : r.read.worldFrom ι k = r.worldFrom ι k :=
  Src.read_world ι (r.alloc k).1

theorem inner_outcomes {Γ : Nat} (r : Raw Γ) : ∀ env, r.inner.outcomes env = r.outcomes env := by
  induction r with
  | or a b iha ihb => intro env; simp only [inner, outcomes, iha, ihb]
  | bind e body _ ihb => intro env; simp only [inner, outcomes, ihb]
  | _ => exact read_outcomes _

theorem inner_settled {Γ : Nat} (r : Raw Γ) : ∀ env, r.inner.settledIn env = true := by
  induction r with
  | or a b iha ihb => intro env; simp only [inner, settledIn, iha, ihb, Bool.and_self]
  | bind e body _ ihb => exact fun _ => ihb _
  | _ => exact fun _ => rfl

theorem inner_alternatives {Γ : Nat} (r : Raw Γ) : r.inner.alternatives = r.alternatives := by
  induction r with
  | or a b iha ihb => simp only [inner, alternatives, iha, ihb]
  | bind e body _ ihb => simp only [inner, alternatives, ihb]
  | _ => exact read_alternatives _

theorem inner_need {Γ : Nat} (r : Raw Γ) : ∀ O, r.inner.need O = r.need O := by
  induction r with
  | or a b iha ihb => intro O; simp only [inner, need, iha, ihb]
  | bind e body _ ihb => intro O; simp only [inner, need, ihb]
  | _ => exact fun O => congrArg (fun l => most (O ++ l)) (read_alternatives _)

/-- **The demand at the ends costs nothing in the bound.** -/
theorem inner_nodes (r : Raw 0) : r.inner.nodes = r.nodes := r.inner_need []

/-- **Both have the same term**, and use the same labels, at every fuel. A match on alternatives is made of matches in them. -/
theorem inner_trans (ι : Names) (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → Bool.L) (k : Nat),
    r.inner.trans ι n env k = r.read.trans ι n env k := by
  induction r with
  | or a b iha ihb =>
    intro env k
    simp only [inner, read, trans] at iha ihb ⊢
    rw [iha, ihb]
    refine Prod.ext ?_ rfl
    have h : ∀ alts : Nat → Bool.L, REP31.test .true .false n (.choice (ι.id k) [0, 0] alts) =
        .choice (ι.id k) [0, 0] fun q => REP31.test .true .false n (alts q) := fun alts => by cases n <;> rfl
    refine Eq.trans ?_ (h _).symm
    refine congrArg _ (funext fun q => ?_)
    match q with
    | 0 | 1 => rfl
    | _ + 2 => cases n <;> rfl
  | bind e body _ ihb => exact fun env k => ihb _ _
  | _ => exact fun _ _ => rfl

theorem inner_run (ι : Names) (k : Nat) (r : Raw 0) : r.inner.runFrom ι k = r.read.runFrom ι k :=
  funext fun n => funext fun _ => congrArg Prod.fst (r.inner_trans ι n nobody k)

theorem inner_world (ι : Names) (k : Nat) (r : Raw 0) : r.inner.worldFrom ι k = r.worldFrom ι k := by
  have : ∀ {Γ : Nat} (r : Raw Γ) (k : Nat), (r.inner.alloc k).1.draws = (r.alloc k).1.draws ∧
      (r.inner.alloc k).2 = (r.alloc k).2 := by
    intro Γ r
    induction r with
    | or a b iha ihb => intro k; simp only [inner, alloc, Src.draws, iha, ihb, and_self]
    | bind e body _ ihb => intro k; simp only [inner, alloc, Src.draws, ihb, and_self]
    | _ => exact fun k => ⟨Src.read_draws (Raw.alloc _ k).1, rfl⟩
  exact congrArg (Src.worldOf ι) (this r k).1

/-! ## The bound -/

/-- **The bound of the program is enough for the program with the demand**, at every fuel, place and first label. -/
theorem enough_read (ι : Names) (k : Nat) (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) :
    (searchAt (r.read.runFrom ι k) n budget).flags.budgetCut = false := by
  rw [← inner_run]; exact enough_from ι k r.inner n (r.inner_nodes ▸ hb)

theorem alternatives_pos {Γ : Nat} (r : Raw Γ) : ∀ n ∈ r.alternatives, 0 < n := fun n hn => by
  rw [← r.draws_alloc 0] at hn
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
  exact draws_pos _ d hd

theorem most_append (l : List Nat) : ∀ l' : List Nat, (∀ n ∈ l', 0 < n) → most l ≤ most (l' ++ l)
  | [], _ => Nat.le_refl _
  | n :: l', h => Nat.le_trans (most_append l l' fun m hm => h m (List.mem_cons_of_mem _ hm))
      (Nat.le_trans (Nat.le_add_left _ 1) (most_fix (h n List.mem_cons_self) _))

/-- The bound never exceeds that of the world. -/
theorem need_most {Γ : Nat} (r : Raw Γ) : ∀ O, r.need O ≤ most (O ++ r.alternatives) := by
  induction r with
  | or a b iha ihb =>
    intro O
    have ha : most (O ++ a.alternatives) ≤ most (O ++ (a.alternatives ++ b.alternatives)) := by
      rw [most_perm (l := O ++ (a.alternatives ++ b.alternatives)) (l' := b.alternatives ++ (O ++ a.alternatives))
        (by rw [← List.append_assoc]; exact List.perm_append_comm)]
      exact most_append _ _ b.alternatives_pos
    have hb : most (O ++ b.alternatives) ≤ most (O ++ (a.alternatives ++ b.alternatives)) := by
      rw [most_perm (l := O ++ (a.alternatives ++ b.alternatives)) (l' := a.alternatives ++ (O ++ b.alternatives))
        (by rw [← List.append_assoc, ← List.append_assoc]; exact .append_right _ List.perm_append_comm)]
      exact most_append _ _ a.alternatives_pos
    have h2 := most_cons 2 (O ++ (a.alternatives ++ b.alternatives))
    show 1 + (a.need O + b.need O) ≤ most (O ++ 2 :: (a.alternatives ++ b.alternatives))
    rw [most_perm (List.perm_middle (l₁ := O))]
    have := iha O
    have := ihb O
    omega
  | bind e body _ ihb =>
    intro O
    show body.need (O ++ e.alternatives) ≤ most (O ++ (e.alternatives ++ body.alternatives))
    rw [← List.append_assoc]; exact ihb _
  | _ => exact fun _ => Nat.le_refl _

/-- **REP44's bound for the changed program is never better**: the match hides the alternatives at the head. -/
theorem nodes_read (r : Raw 0) : r.nodes ≤ r.read.nodes := by
  show _ ≤ most ([] ++ r.read.alternatives)
  rw [read_alternatives]; exact r.need_most []

/-! ## The count -/

/-- **The count of every program from its source, at every place and from every first label.** The world is that of `r`. -/
theorem count_read_from (ι : Names) (k : Nat) (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    r.ways v = shares (r.worldFrom ι k) (occurrences bit v (searchAt (r.read.runFrom ι k) (n + 1) budget).answers) := by
  have h := count_from ι k (r := r.inner) (r.inner_settled _) n (r.inner_nodes ▸ hb) v
  rw [inner_run, inner_world] at h
  rw [← h]; unfold ways; rw [inner_outcomes]

/-- **The count of every program from its source alone.** Read the result at the end, take positive fuel and the budget
`r.nodes` or more: the shares of the answers `v` add up to the number of ways in which `r` gives `v`. -/
theorem count_read (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.read.run (n + 1) budget).answers) :=
  count_read_from .top 0 r n hb v

/-- **From the program as it is**: split its open answers afterwards. -/
theorem count_halves (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    r.ways v = shares (r.world .top) (occurrences bit v ((searchAt r.run (n + 1) budget).answers.flatMap halves)) := by
  have hq := r.enough (n + 1) hb
  have e : erase r.label = r := r.erase_alloc 0
  rw [run_eq] at hq ⊢
  have h := Src.ways_halves (p := r.label) (r.alloc_fresh 0) n hq v
  rwa [← ways_erase, e] at h

/-- **The bound leaves room for the open answers**: two more nodes for each. -/
theorem opens_nodes (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) :
    (searchAt r.run (n + 1) budget).nodes + 2 * opens (searchAt r.run (n + 1) budget).answers ≤ r.nodes := by
  have hq := r.enough (n + 1) hb
  have h' : (searchAt r.label.read.run (n + 1) r.nodes).flags.budgetCut = false := by
    have := enough_read .top 0 r (n + 1) (Nat.le_refl _)
    rwa [runFrom_top, run_eq] at this
  rw [run_eq] at hq ⊢
  exact (Src.read_trace (p := r.label) (r.alloc_fresh 0) n hq r.nodes).1.mp h'

end Cleap.REP35.Raw
