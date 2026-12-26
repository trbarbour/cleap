import Cleap.Bridge.M40Point

/-!
# Cleap.Bridge.M62Choose: which search for numbers goes first (step M62, an experiment)

doc/TASK-LEAN-AFTER-692.md M62; doc/reports/REPORT-M62.md. Step M40 has two searches for numbers. Its boxes are quick where a solution is near 0, and its search
`dive` is needed where all of them are far away. Here a look at the rows decides which plan is followed, before any search has run.

* `Feature`: what the look tests, row by row, against a number: the constant, the constant against the largest coefficient, or `reach`, the constant against the
  sum of the coefficients that can work against it.
* `near_scaled`: the last two don't change if a row is multiplied by a positive number. The first does (`M62Tests`).
* `reach_far`: if `reach` says "far" at `B`, then **no solution has all its numbers up to `B`**. So the boxes up to there would be in vain.
* `Plan`, `follow`: boxes and then `dive`, or `dive` and then boxes, each with a share for the first. `follow_cost`, `choose_cost`: both with the look stay within one budget.
* `choose_sound`, `choose_excl`: the numbers are checked on the original term, as in step M40. **Any choice is sound**, so the feature is a matter of time alone.

**No rule, table or command reads this module.**
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M62Choose

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Point (Within)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M34Find (Left)

/-! ## The look at the rows -/

/-- The largest coefficient, without its sign. -/
def top (cs : List Int) : Nat := cs.foldr (fun c m => max c.natAbs m) 0

/-- The sum of the negative coefficients, without their sign. Only these can make up for a positive constant. -/
def pull (cs : List Int) : Nat := cs.foldr (fun c m => (-c).toNat + m) 0

inductive Feature where
  /-- The constant alone. -/
  | constant
  /-- The constant against the largest coefficient. -/
  | ratio
  /-- A positive constant against `pull`. -/
  | reach
  deriving DecidableEq, Repr

/-- **Whether a row looks near at `B`.** Nothing is divided. -/
def Feature.row (f : Feature) (B : Nat) (c : Con) : Bool :=
  match f with
  | .constant => c.k.natAbs ≤ B
  | .ratio => c.k.natAbs ≤ B * top c.cs
  | .reach => c.k.toNat ≤ B * pull c.cs

/-- **Whether the rows look near**: each of them does. -/
def Feature.near (f : Feature) (B : Nat) (gs : List Con) : Bool := gs.all (f.row B)

/-- A row times `m`. For a positive `m` it says the same. -/
def times (m : Nat) (c : Con) : Con := ⟨c.guard, c.cs.map (m * ·), m * c.k⟩

theorem top_times (m : Nat) (cs : List Int) : top (cs.map (m * ·)) = m * top cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show max ((m : Int) * c).natAbs (top (cs.map (m * ·))) = m * max c.natAbs (top cs)
    rw [ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]

theorem toNat_times (m : Nat) (z : Int) : ((m : Int) * z).toNat = m * z.toNat := by
  cases z with
  | ofNat a => exact Int.toNat_natCast (m * a)
  | negSucc a =>
    have h : ((m : Int) * Int.negSucc a) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (Int.le_of_lt (Int.negSucc_lt_zero a))
    rw [Int.toNat_of_nonpos h]; rfl

theorem pull_times (m : Nat) (cs : List Int) : pull (cs.map (m * ·)) = m * pull cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (-((m : Int) * c)).toNat + pull (cs.map (m * ·)) = m * ((-c).toNat + pull cs)
    rw [ih, ← Int.mul_neg, toNat_times, Nat.mul_add]

theorem row_times {f : Feature} (hf : f ≠ .constant) {m : Nat} (hm : 0 < m) (B : Nat) (c : Con) : f.row B (times m c) = f.row B c := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | constant => exact absurd rfl hf
  | ratio =>
    refine decide_eq_true_iff.trans (Iff.trans ?_ decide_eq_true_iff.symm)
    show ((m : Int) * c.k).natAbs ≤ B * top (c.cs.map (m * ·)) ↔ c.k.natAbs ≤ B * top c.cs
    rw [top_times, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left_iff hm
  | reach =>
    refine decide_eq_true_iff.trans (Iff.trans ?_ decide_eq_true_iff.symm)
    show ((m : Int) * c.k).toNat ≤ B * pull (c.cs.map (m * ·)) ↔ c.k.toNat ≤ B * pull c.cs
    rw [pull_times, toNat_times, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left_iff hm

/-- **Positive factors change nothing**, not even a different one for each row. -/
theorem near_scaled {f : Feature} (hf : f ≠ .constant) (m : Con → Nat) (hm : ∀ c, 0 < m c) (B : Nat) (gs : List Con) :
    f.near B (gs.map fun c => times (m c) c) = f.near B gs := by
  unfold Feature.near
  rw [List.all_map]
  congr 1
  funext c
  exact row_times hf (hm c) B c

/-- The rows themselves say the same after it. -/
theorem holds_times {m : Nat} (hm : 0 < m) (c : Con) (y : List Nat) : (times m c).holds y = c.holds y := by
  have hd : ∀ (cs : List Int) (y : List Nat), dot (cs.map (m * ·)) y = m * dot cs y := by
    intro cs
    induction cs with
    | nil => intro y; cases y <;> simp [dot]
    | cons c cs ih =>
      intro y
      cases y with
      | nil => simp [dot]
      | cons x y => simp only [List.map_cons, dot, ih, Int.mul_add, Int.mul_assoc]
  apply Bool.eq_iff_iff.mpr
  refine decide_eq_true_iff.trans (Iff.trans ?_ decide_eq_true_iff.symm)
  show dot (c.cs.map (m * ·)) y + m * c.k ≤ 0 ↔ dot c.cs y + c.k ≤ 0
  rw [hd, ← Int.mul_add]
  constructor
  · intro h
    exact Int.not_lt.mp fun k => Int.not_lt.mpr h (Int.mul_pos (Int.natCast_pos.mpr hm) k)
  · intro h
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h

theorem dot_low {B : Nat} : ∀ {cs : List Int} {y : List Nat}, (∀ x ∈ y, x ≤ B) → -((B * pull cs : Nat) : Int) ≤ dot cs y
  | [], y, _ => by cases y <;> simp [dot, pull]
  | c :: cs, [], _ => by
    show _ ≤ (0 : Int)
    omega
  | c :: cs, x :: y, h => by
    have h1 := dot_low (cs := cs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h2 : -((B * (-c).toNat : Nat) : Int) ≤ c * x := by
      have hx := h x (List.mem_cons_self ..)
      cases c with
      | ofNat a =>
        have : (0 : Int) ≤ Int.ofNat a * x := Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg x)
        omega
      | negSucc a =>
        have e : Int.negSucc a * (x : Int) = -(((a + 1) * x : Nat) : Int) := by rw [Int.negSucc_eq, Int.neg_mul]; rfl
        have k : (a + 1) * x ≤ B * (a + 1) := by rw [Nat.mul_comm B]; exact Nat.mul_le_mul_left _ hx
        rw [e]
        show -((B * (a + 1) : Nat) : Int) ≤ _
        omega
    show -((B * ((-c).toNat + pull cs) : Nat) : Int) ≤ c * x + dot cs y
    rw [Nat.mul_add]
    omega

/-- **"Far" is a fact with `reach`**: no solution has all its numbers up to `B`. "Near" says nothing. -/
theorem reach_far {B : Nat} {gs : List Con} (h : Feature.reach.near B gs = false) {y : List Nat} (hy : ∀ x ∈ y, x ≤ B) : ¬ Sol gs y := by
  intro hs
  have near : Feature.reach.near B gs = true := List.all_eq_true.mpr fun c hc => by
    have h1 : dot c.cs y + c.k ≤ 0 := of_decide_eq_true (hs c hc)
    have h2 := dot_low (cs := c.cs) hy
    show decide (c.k.toNat ≤ B * pull c.cs) = true
    exact decide_eq_true (by omega)
  rw [h] at near
  cases near

/-! ## The program -/

/-- **One budget** for the look and both searches. -/
structure Budget where
  /-- In numbers tried. -/
  total : Nat := 30000
  /-- What a simplex step costs. In step M40 one step of `dive` took as long as 15 numbers. -/
  rate : Nat := 15
  splits : Nat := 20
  /-- What a look at the rows costs. -/
  look : Nat := 2
  deriving Inhabited

def Budget.cost (b : Budget) (w : Effort) : Nat := w.tried + b.rate * w.steps

/-- Which search goes first, and how much it may do. The other one gets what is left. -/
inductive Plan where
  /-- At most this many numbers in the boxes, then `dive`. -/
  | boxes (tried : Nat)
  /-- At most this many simplex steps of `dive`, then the boxes. -/
  | dive (steps : Nat)
  deriving DecidableEq, Repr

inductive Origin where
  | boxes
  | dive
  deriving DecidableEq, Repr

/-- What a run did. There are numbers exactly where there is an origin (`follow_origin`). -/
structure Run where
  proposal : Proposal
  origin : Option Origin
  first : Effort
  second : Effort
  deriving DecidableEq, Repr

def Run.effort (r : Run) : Effort :=
  ⟨r.first.splits + r.second.splits, r.first.steps + r.second.steps, r.first.tried + r.second.tried⟩

/-- Two searches in turn. The second one is given the first one's work. -/
def pair (p : Proposal × Effort) (o o' : Origin) (q : Effort → Proposal × Effort) : Run :=
  match p with
  | (.numbers y, w) => ⟨.numbers y, some o, w, {}⟩
  | (r, w) =>
    let (s, v) := q w
    ⟨r.orElse s, match s with | .numbers _ => some o' | _ => none, w, v⟩

/-- **A plan**, with `left` of the budget. -/
def follow (b : Budget) (sides : List Nat) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) : Run :=
  match plan with
  | .boxes tried => pair (M40Point.boxes sides (min tried left) n gs) .boxes .dive fun w => M40Point.dive b.splits ((left - w.tried) / b.rate) n gs
  | .dive steps => pair (M40Point.dive b.splits (min steps (left / b.rate)) n gs) .dive .boxes fun w => M40Point.boxes sides (left - b.rate * w.steps) n gs

/-- What decides between two plans. -/
structure Policy where
  feature : Feature
  bound : Nat
  near : Plan
  far : Plan
  deriving DecidableEq, Repr

def Policy.plan (p : Policy) (gs : List Con) : Plan := if p.feature.near p.bound gs then p.near else p.far

/-- **The program**: a look at the rows, which is paid for, and then the plan. -/
def choose (b : Budget) (sides : List Nat) (p : Policy) (n : Nat) (gs : List Con) : Run := follow b sides (b.total - b.look) (p.plan gs) n gs

/-- As searches of step M40. -/
def fixed (b : Budget) (sides : List Nat) (plan : Plan) : Proposer := fun n gs => let r := follow b sides b.total plan n gs; (r.proposal, r.effort)
def proposer (b : Budget) (sides : List Nat) (p : Policy) : Proposer := fun n gs => let r := choose b sides p n gs; (r.proposal, r.effort)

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

theorem dive_work (splits pivots n : Nat) (gs : List Con) : (dive splits pivots n gs).2.steps ≤ pivots ∧ (dive splits pivots n gs).2.tried = 0 :=
  ⟨Nat.sub_le _ _, rfl⟩

theorem boxes_work (sides : List Nat) (work n : Nat) (gs : List Con) :
    (boxes sides work n gs).2.tried ≤ work ∧ (boxes sides work n gs).2.steps = 0 :=
  ⟨boxes_le _ _ _ _, by unfold boxes; split <;> rfl⟩

theorem pair_cost {b : Budget} {p : Proposal × Effort} {o o' : Origin} {q : Effort → Proposal × Effort} {left : Nat} (h : b.cost p.2 ≤ left)
    (h' : b.cost p.2 + b.cost (q p.2).2 ≤ left) : b.cost (pair p o o' q).effort ≤ left := by
  obtain ⟨r, w⟩ := p
  have add (u v : Effort) : b.cost ⟨u.splits + v.splits, u.steps + v.steps, u.tried + v.tried⟩ = b.cost u + b.cost v := by
    unfold Budget.cost; dsimp only; rw [Nat.mul_add]; omega
  cases r with
  | numbers y => exact Nat.le_trans (Nat.le_of_eq (add w {})) h
  | ended | spent => exact Nat.le_trans (Nat.le_of_eq (add w (q w).2)) h'

/-- **A plan stays within what it is given**, a first search in vain included. -/
theorem follow_cost (b : Budget) (sides : List Nat) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) :
    b.cost (follow b sides left plan n gs).effort ≤ left := by
  cases plan with
  | boxes tried =>
    have ⟨h1, h2⟩ := boxes_work sides (min tried left) n gs
    have h1 := Nat.le_trans h1 (Nat.min_le_right ..)
    have hc : b.cost (boxes sides (min tried left) n gs).2 = (boxes sides (min tried left) n gs).2.tried := by unfold Budget.cost; rw [h2]; rfl
    refine pair_cost (hc ▸ h1) ?_
    rw [hc]
    have ⟨h3, h4⟩ := dive_work b.splits ((left - (boxes sides (min tried left) n gs).2.tried) / b.rate) n gs
    have h5 := Nat.mul_le_mul_left b.rate h3
    have h6 := Nat.mul_div_le (left - (boxes sides (min tried left) n gs).2.tried) b.rate
    show _ + (_ + b.rate * _) ≤ _
    rw [h4]
    omega
  | dive steps =>
    have ⟨h1, h2⟩ := dive_work b.splits (min steps (left / b.rate)) n gs
    have h1 := Nat.le_trans (Nat.mul_le_mul_left b.rate (Nat.le_trans h1 (Nat.min_le_right ..))) (Nat.mul_div_le left b.rate)
    have hc : b.cost (dive b.splits (min steps (left / b.rate)) n gs).2 = b.rate * (dive b.splits (min steps (left / b.rate)) n gs).2.steps := by
      unfold Budget.cost; rw [h2, Nat.zero_add]
    refine pair_cost (hc ▸ h1) ?_
    rw [hc]
    generalize hm : left - b.rate * (dive b.splits (min steps (left / b.rate)) n gs).2.steps = more
    have ⟨h3, h4⟩ := boxes_work sides more n gs
    have hc' : b.cost (boxes sides more n gs).2 = (boxes sides more n gs).2.tried := by unfold Budget.cost; rw [h4]; rfl
    show _ + b.cost (boxes sides more n gs).2 ≤ _
    rw [hc']
    omega

/-- **One budget for everything**, the look included. -/
theorem choose_cost (b : Budget) (sides : List Nat) (p : Policy) (n : Nat) (gs : List Con) (h : b.look ≤ b.total) :
    b.look + b.cost (choose b sides p n gs).effort ≤ b.total := by
  have := follow_cost b sides (b.total - b.look) (p.plan gs) n gs
  unfold choose
  omega

/-- **The origin is told exactly where there are numbers.** -/
theorem follow_origin (b : Budget) (sides : List Nat) (left : Nat) (plan : Plan) (n : Nat) (gs : List Con) :
    (follow b sides left plan n gs).origin.isSome = match (follow b sides left plan n gs).proposal with | .numbers _ => true | _ => false := by
  have h (p : Proposal × Effort) (o o' : Origin) (q : Effort → Proposal × Effort) :
      (pair p o o' q).origin.isSome = match (pair p o o' q).proposal with | .numbers _ => true | _ => false := by
    obtain ⟨r, w⟩ := p
    unfold pair
    cases r with
    | numbers y => rfl
    | ended | spent => dsimp only; generalize (q w).1 = s; cases s <;> rfl
  cases plan <;> exact h ..

/-- **A scaled request is treated alike** by the last two features: it gets the same plan. -/
theorem plan_scaled {p : Policy} (hf : p.feature ≠ .constant) (m : Con → Nat) (hm : ∀ c, 0 < m c) (gs : List Con) :
    p.plan (gs.map fun c => times (m c) c) = p.plan gs := by
  unfold Policy.plan
  rw [near_scaled hf m hm]

/-! ## On the original term -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {b : Budget} {sides : List Nat} {p : Policy}

/-- **What was found is a result of the original term**, whatever the policy. -/
theorem choose_sound (h : (recoverAny (proposer b sides p) ρ e).isFound = true) : ∃ v, Total v ∧ Derives ρ e v := recoverAny_sound h

theorem choose_value (h : (recoverValue (proposer b sides p) ρ e v).isFound = true) : Derives ρ e v := recoverValue_sound h

/-- **A request without a result is never answered.** -/
theorem choose_excl (h : Cleap.Bridge.AbsRules.Excl ρ e) : (recoverAny (proposer b sides p) ρ e).isFound = false := recoverAny_of_excl h

end Request

end Cleap.Bridge.M62Choose
