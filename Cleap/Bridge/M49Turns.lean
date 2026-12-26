import Cleap.Bridge.M40Point

/-!
# Cleap.Bridge.M49Turns: small boxes for a while, then splits, with one budget (step M49, an experiment)

doc/TASK-LEAN-AFTER-654.md M49; doc/reports/REPORT-M49.md. Step M40 proposed to try its boxes for about 200 numbers and then its search `dive`, and had not timed
the pair. Here the two are one program (`turns`). **They share one budget**: a number tried costs 1 and a simplex step costs `rate`, and what a prefix
without success has used is missing from the search after it.

* `Origin`: which of the two found the numbers. There is no form for numbers from outside, such as a file or another solver. Those stay with
  `M40Point.given`, and can't be counted as found here.
* `turns_cost`: whatever happens, the work is within the budget. `turns_first`, `turns_then`: what the program does in the two cases.
* `turns_zero`: without a prefix it is `dive` alone, with the whole budget.
* `turns_sound`, `turns_excl`: the numbers are checked on the original term, as in step M40, so a request without a result is never answered.

**No rule, table or command reads this module.**
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M49Turns

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M40Point
open Cleap.Bridge.M34Find (Left)

/-- **One budget for both searches.** -/
structure Budget where
  /-- In numbers tried. -/
  total : Nat := 30000
  /-- What a simplex step costs. In step M40 one step of `dive` took as long as 15 numbers. -/
  rate : Nat := 15
  splits : Nat := 20
  deriving Inhabited

def Budget.cost (b : Budget) (w : Effort) : Nat := w.tried + b.rate * w.steps

/-- Which search handed over the numbers. -/
inductive Origin where
  | boxes
  | dive
  deriving DecidableEq, Repr

/-- What the program did: the proposal, whose it is, and the work of the prefix apart from that of the search after it. -/
structure Run where
  proposal : Proposal
  /-- Nothing where there are no numbers. -/
  origin : Option Origin
  first : Effort
  second : Effort
  deriving DecidableEq, Repr

def Run.effort (r : Run) : Effort :=
  ⟨r.first.splits + r.second.splits, r.first.steps + r.second.steps, r.first.tried + r.second.tried⟩

/-- `dive`, with what is left of the budget. -/
def rest (b : Budget) (used n : Nat) (gs : List Con) : Proposal × Effort := dive b.splits ((b.total - used) / b.rate) n gs

/-- **The program**: at most `pre` numbers in the boxes, and `dive` if none of them is a solution. -/
def turns (b : Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) : Run :=
  if pre = 0 then
    let (p, w) := rest b 0 n gs
    ⟨p, match p with | .numbers _ => some .dive | _ => none, {}, w⟩
  else match boxes sides (min pre b.total) n gs with
    | (.numbers y, w) => ⟨.numbers y, some .boxes, w, {}⟩
    | (_, w) =>
      let (p, v) := rest b w.tried n gs
      ⟨p, match p with | .numbers _ => some .dive | _ => none, w, v⟩

/-- As a search of step M40. -/
def proposer (b : Budget) (sides : List Nat) (pre : Nat) : Proposer := fun n gs =>
  let r := turns b sides pre n gs
  (r.proposal, r.effort)

/-! ## The work -/

theorem settle_le : ∀ (fuel : Nat) (t : M30Bound.Tab), (t.settle fuel).2 ≤ fuel
  | fuel, t => by
    unfold M30Bound.Tab.settle
    dsimp only
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · cases fuel with
        | zero => exact Nat.le_refl _
        | succ fuel => exact Nat.le_succ_of_le (settle_le fuel _)

theorem descend_le (n : Nat) : ∀ (depth : Nat) (left : Left) (gs : List Con), (descend n depth left gs).2.pivots ≤ left.pivots
  | depth, left, gs => by
    unfold descend
    have h := settle_le left.pivots (M30Bound.start n (gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k))))
    split
    · rename_i e; rw [e] at h; exact h
    · rename_i e; rw [e] at h; exact h
    · rename_i t pivots e
      rw [e] at h
      split
      · exact h
      · split
        · exact h
        · exact h
        · exact h
        · rename_i depth splits j k _ _
          have h1 := descend_le n depth ⟨splits, pivots⟩ (M34Split.below n j k gs)
          split
          · rename_i e1; rw [e1] at h1; exact Nat.le_trans h1 h
          · rename_i e1
            rw [e1] at h1
            exact Nat.le_trans (descend_le n depth _ (M34Split.above n j k gs)) (Nat.le_trans h1 h)

theorem dive_le (splits pivots n : Nat) (gs : List Con) : (dive splits pivots n gs).2.steps ≤ pivots ∧ (dive splits pivots n gs).2.tried = 0 :=
  ⟨Nat.sub_le _ _, rfl⟩

theorem rest_cost (b : Budget) {used : Nat} (h : used ≤ b.total) (n : Nat) (gs : List Con) : used + b.cost (rest b used n gs).2 ≤ b.total := by
  obtain ⟨h1, h2⟩ := dive_le b.splits ((b.total - used) / b.rate) n gs
  have h3 := Nat.mul_le_mul_left b.rate h1
  have h4 := Nat.mul_div_le (b.total - used) b.rate
  unfold Budget.cost rest
  rw [h2]
  omega

/-- **The budget is one budget**: what the two searches do together costs at most `total`, a prefix without success included. -/
theorem turns_cost (b : Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) : b.cost (turns b sides pre n gs).effort ≤ b.total := by
  have hc : ∀ (p : Proposal) (o : Option Origin) (v w : Effort), v.steps = 0 → v.tried + b.cost w ≤ b.total → b.cost (Run.effort ⟨p, o, v, w⟩) ≤ b.total := by
    intro p o v w hv h
    unfold Budget.cost at h ⊢
    show v.tried + w.tried + b.rate * (v.steps + w.steps) ≤ _
    rw [hv, Nat.zero_add]; omega
  have hb : (boxes sides (min pre b.total) n gs).2.steps = 0 := by unfold boxes; split <;> rfl
  have ht := Nat.le_trans (boxes_le sides (min pre b.total) n gs) (Nat.min_le_right _ _)
  unfold turns
  split
  · exact hc _ _ _ _ rfl (rest_cost b (Nat.zero_le _) n gs)
  · split
    · rename_i e; rw [e] at hb ht; exact hc _ _ _ _ hb (by show _ + (0 + b.rate * 0) ≤ _; omega)
    · rename_i e; rw [e] at hb ht; exact hc _ _ _ _ hb (rest_cost b ht n gs)

/-! ## The two cases -/

/-- **Without a prefix it is `dive`** with the whole budget. -/
theorem turns_zero (b : Budget) (sides : List Nat) (n : Nat) (gs : List Con) :
    (turns b sides 0 n gs).proposal = (dive b.splits (b.total / b.rate) n gs).1 ∧ (turns b sides 0 n gs).second = (dive b.splits (b.total / b.rate) n gs).2 :=
  ⟨rfl, rfl⟩

/-- **Numbers in the prefix end the program**: `dive` isn't started. -/
theorem turns_first {b : Budget} {sides : List Nat} {pre n : Nat} {gs : List Con} {y : List Nat} {w : Effort} (hp : pre ≠ 0)
    (h : boxes sides (min pre b.total) n gs = (.numbers y, w)) : turns b sides pre n gs = ⟨.numbers y, some .boxes, w, {}⟩ := by
  unfold turns
  rw [ite_eq_right hp, h]

/-- **Otherwise the reply is that of `dive`**, with what the prefix left of the budget. -/
theorem turns_then {b : Budget} {sides : List Nat} {pre n : Nat} {gs : List Con} {w : Effort} {p : Proposal} (hp : pre ≠ 0) (hn : ∀ y, p ≠ .numbers y)
    (h : boxes sides (min pre b.total) n gs = (p, w)) :
    (turns b sides pre n gs).proposal = (dive b.splits ((b.total - w.tried) / b.rate) n gs).1 ∧ (turns b sides pre n gs).first = w := by
  unfold turns
  rw [ite_eq_right hp, h]
  cases p with
  | numbers y => exact absurd rfl (hn y)
  | ended | spent => exact ⟨rfl, rfl⟩

/-- **The origin is told exactly where there are numbers.** -/
theorem turns_origin (b : Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) :
    (turns b sides pre n gs).origin.isSome = match (turns b sides pre n gs).proposal with | .numbers _ => true | _ => false := by
  unfold turns
  split
  · dsimp only; split <;> rfl
  · split
    · rfl
    · dsimp only; split <;> rfl

/-! ## On the original term -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {b : Budget} {sides : List Nat} {pre : Nat}

/-- **What was found is a result of the original term.** -/
theorem turns_sound (h : (recoverAny (proposer b sides pre) ρ e).isFound = true) : ∃ v, Total v ∧ Derives ρ e v := recoverAny_sound h

theorem turns_value (h : (recoverValue (proposer b sides pre) ρ e v).isFound = true) : Derives ρ e v := recoverValue_sound h

/-- **A request without a result is never answered**, with no prefix and no budget. -/
theorem turns_excl (h : Cleap.Bridge.AbsRules.Excl ρ e) : (recoverAny (proposer b sides pre) ρ e).isFound = false := recoverAny_of_excl h

end Request

end Cleap.Bridge.M49Turns
