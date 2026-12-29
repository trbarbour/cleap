import Cleap.Bridge.NegFindChange

/-!
# Cleap.Bridge.M172Fixed: how a second input has to change once a first one is changed by hand (step M172, an experiment)

doc/TASK-LEAN-AFTER-1314.md M172; doc/reports/REPORT-M172.md. Six of step M167's desks have no plan for any number of any single input. There the user names one change, input `j` to `b`, and asks how input `i` has to change then.
**The second question is step M167's, about the request with the first change made**, so nothing is proved anew about ranges and plans. What is new is what the answer says about today's request, and what it doesn't.

* `Given`: the first change. `Given.Means`: step M167's statement under the condition that input `j` is `b`. The two inputs are different.
* `given?`, `given_ok`: the answer, computed on the numbers of the request.
* `both_put`, `Given.Means.pair`: the order of the changes doesn't matter, and an exact answer is **one pair with a result**.
* `reentered`: it is the answer that the request gets when it is written again with `b` in it.
* `Nearest`, `nearest_ok`: which of the two directions is nearer, or that both are as near. **Only for input `i`, with `b` as it is.** Another first change can need less of the second. How a unit of one input compares with a unit of the other
  isn't Claude's or Lean's to say.

No rule, table or command uses this.
-/

namespace Cleap.Bridge.M172Fixed

open Cleap.Source (Ctx Tm Val Env Total Derives)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair
open Cleap.Bridge.NegFind.Change (putN answerN? numbers reads_put answerN_eq numbers_eq)

/-! ## Two changes -/

/-- Changes of two different inputs can be made in any order. -/
theorem both_put : ∀ {Γ : Ctx} (ρ : Env Γ) {i j : Nat} (m b : Nat), i ≠ j → put (put ρ j b) i m = put (put ρ i m) j b
  | [], .nil, _, _, _, _, _ => rfl
  | _ :: _, .cons _ _, 0, 0, _, _, h => absurd rfl h
  | a :: _, .cons _ _, 0, _ + 1, _, _, _ => by cases a <;> rfl
  | a :: _, .cons _ _, _ + 1, 0, _, _, _ => by cases a <;> rfl
  | a :: _, .cons _ ρ, i + 1, j + 1, m, b, h => by cases a <;> exact congrArg (Env.cons _) (both_put ρ m b fun e => h (congrArg (· + 1) e))

/-- The other inputs' numbers are the same after the first change. -/
theorem input_other : ∀ {Γ : Ctx} (ρ : Env Γ) {i j : Nat} (b : Nat), i ≠ j → (inputs (put ρ j b)).getD i 0 = (inputs ρ).getD i 0
  | [], .nil, _, _, _, _ => rfl
  | _ :: _, .cons _ _, 0, 0, _, h => absurd rfl h
  | a :: _, .cons _ _, 0, _ + 1, _, _ => by cases a <;> rfl
  | a :: _, .cons _ _, _ + 1, 0, _, _ => by cases a <;> rfl
  | a :: _, .cons _ ρ, i + 1, j + 1, b, h => by cases a <;> exact input_other ρ b fun e => h (congrArg (· + 1) e)

/-- The first change, chosen by the user: input `j` is `b`. -/
structure Given where
  j : Nat
  b : Nat
  deriving DecidableEq, Repr

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {f : M167Repair.Found} {a : Answer} {g : Given}

/-- **What the answer says**: step M167's statement about input `i`, where input `j` is `b` and all others are as today. -/
def Given.Means (g : Given) (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (a : Answer) : Prop := i ≠ g.j ∧ isNumber Γ g.j = true ∧ a.Means (put ρ g.j g.b) e i side

inductive Withheld where
  /-- The same input twice, or the first isn't a number. -/
  | first
  | second (w : M167Repair.Withheld)
  deriving DecidableEq, Repr

/-- **The answer.** -/
def given? (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i : Nat) (side : Side) (f : M167Repair.Found) : Except Withheld Answer :=
  if i ≠ g.j ∧ isNumber Γ g.j = true then (answerN? (putN ns g.j g.b) e i side f).mapError .second else .error .first

theorem given_ok (h : Reads ρ ns) (ha : given? ns e g i side f = .ok a) : g.Means ρ e i side a := by
  unfold given? at ha
  split at ha
  · rename_i hg
    cases hr : answerN? (putN ns g.j g.b) e i side f with
    | error => rw [hr] at ha; cases ha
    | ok a' =>
      rw [hr] at ha; cases ha
      exact ⟨hg.1, hg.2, answer_ok ((answerN_eq (reads_put h g.j g.b)).symm.trans hr)⟩
  · cases ha

/-- The same from the reading of the request that the plain reply has too. -/
theorem given_reading {input : NegTable.Inp Γ} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (ha : given? ns e g i side f = .ok a) : g.Means (NegTable.Inp.env input) e i side a :=
  given_ok h.inputs ha

/-- **An exact answer is a pair with a result**: today's request with both changes. -/
theorem Given.Means.pair {n : Nat} (h : g.Means ρ e i side (.exactly n)) : ∃ v, Total v ∧ Derives (put (put ρ i n) g.j g.b) e v := by
  obtain ⟨h1, _, h⟩ := h
  rw [← both_put ρ n g.b h1]
  exact h.2.1.2

/-- **Nothing nearer has a result while input `j` is `b`**, seen from today's number of input `i`. It says nothing about another number of input `j`. -/
theorem Given.Means.none_nearer {n m : Nat} (h : g.Means ρ e i side (.exactly n)) (hm : Far side ((inputs ρ).getD i 0) m) (hf : ¬ Far side n m) :
    ¬ ∃ v, Total v ∧ Derives (put (put ρ g.j g.b) i m) e v := fun hv => by
  obtain ⟨h1, _, h⟩ := h
  exact hf (h.2.2 m ⟨by rw [input_other ρ g.b h1]; exact hm, hv⟩)

/-- **Writing the request again with `b` in it gives the same answer**: for any environment with these numbers. -/
theorem reentered {ρ' : Env Γ} (h : Reads ρ' (putN ns g.j g.b)) (hg : i ≠ g.j ∧ isNumber Γ g.j = true) :
    given? ns e g i side f = (answer? ρ' e i side f).mapError .second := by
  unfold given?
  rw [ite_eq_left hg, answerN_eq h]

/-! ## Which direction is nearer -/

/-- The nearest numbers of input `i` with a result, in both directions, as far as they are known. -/
inductive Nearest where
  | up (n : Nat)
  | down (n : Nat)
  /-- Two numbers, equally far. -/
  | tie (up down : Nat)
  /-- No number has a result. -/
  | none
  /-- One direction or both are open. -/
  | open_
  deriving DecidableEq, Repr

/-- From the answers for the two directions and today's number `t`. -/
def nearest (t : Nat) : Answer → Answer → Nearest
  | .exactly n, .exactly m => if n - t < t - m then .up n else if t - m < n - t then .down m else .tie n m
  | .exactly n, .never => .up n
  | .never, .exactly m => .down m
  | .never, .never => .none
  | _, _ => .open_

/-- How far apart two numbers are. -/
def apart (n m : Nat) : Nat := (n - m) + (m - n)

/-- There is a result at the number `m` of input `i`, with input `j` at `b`. -/
def Given.At (g : Given) (ρ : Env Γ) (e : Tm Γ .nat) (i m : Nat) : Prop := ∃ v, Total v ∧ Derives (put (put ρ g.j g.b) i m) e v

/-- **What it says**, about numbers of input `i` only, from today's `t`. -/
def Nearest.Means (g : Given) (ρ : Env Γ) (e : Tm Γ .nat) (i t : Nat) : Nearest → Prop
  | .up n | .down n => g.At ρ e i n ∧ ∀ m, g.At ρ e i m → apart m t ≤ apart n t → m = n
  | .tie n m => n ≠ m ∧ apart n t = apart m t ∧ g.At ρ e i n ∧ g.At ρ e i m ∧ ∀ k, g.At ρ e i k → apart n t ≤ apart k t
  | .none => ∀ m, ¬ g.At ρ e i m
  | .open_ => True

theorem nearest_ok {up down : Answer} (hu : g.Means ρ e i .atLeast up) (hd : g.Means ρ e i .atMost down) :
    (nearest ((inputs ρ).getD i 0) up down).Means g ρ e i ((inputs ρ).getD i 0) := by
  have ht := input_other ρ g.b hu.1
  have hu := hu.2.2
  have hd := hd.2.2
  have side (m : Nat) (h : g.At ρ e i m) : Works (put ρ g.j g.b) e i .atLeast m ∧ (inputs ρ).getD i 0 ≤ m ∨ Works (put ρ g.j g.b) e i .atMost m ∧ m ≤ (inputs ρ).getD i 0 := by
    rcases Nat.le_total ((inputs ρ).getD i 0) m with hm | hm
    · exact .inl ⟨⟨by show _ ≤ m; rw [ht]; exact hm, h⟩, hm⟩
    · exact .inr ⟨⟨by show m ≤ _; rw [ht]; exact hm, h⟩, hm⟩
  generalize (inputs ρ).getD i 0 = t at *
  cases up with
  | exactly n =>
    obtain ⟨hn, ⟨hn1, hn2⟩, hn3⟩ := hu
    have hn1 : t ≤ n := by rw [← ht]; exact hn1
    rw [ht] at hn
    have hn3 : ∀ m, Works (put ρ g.j g.b) e i .atLeast m → n ≤ m := hn3
    cases down with
    | exactly m =>
      obtain ⟨hm, ⟨hm1, hm2⟩, hm3⟩ := hd
      have hm1 : m ≤ t := by rw [← ht]; exact hm1
      rw [ht] at hm
      have hm3 : ∀ k, Works (put ρ g.j g.b) e i .atMost k → k ≤ m := hm3
      rw [show nearest t (.exactly n) (.exactly m) = if n - t < t - m then .up n else if t - m < n - t then .down m else .tie n m from rfl]
      split
      · refine ⟨hn2, fun k hk hf => ?_⟩
        unfold apart at hf
        rcases side k hk with ⟨h, _⟩ | ⟨h, _⟩
        · have := hn3 k h; omega
        · have := hm3 k h; omega
      · split
        · refine ⟨hm2, fun k hk hf => ?_⟩
          unfold apart at hf
          rcases side k hk with ⟨h, _⟩ | ⟨h, _⟩
          · have := hn3 k h; omega
          · have := hm3 k h; omega
        · refine ⟨by omega, by unfold apart; omega, hn2, hm2, fun k hk => ?_⟩
          unfold apart
          rcases side k hk with ⟨h, _⟩ | ⟨h, _⟩
          · have := hn3 k h; omega
          · have := hm3 k h; omega
    | never =>
      refine ⟨hn2, fun k hk hf => ?_⟩
      unfold apart at hf
      rcases side k hk with ⟨h, _⟩ | ⟨h, _⟩
      · have := hn3 k h; omega
      · exact (hd k h).elim
    | atLeast => trivial
  | never =>
    cases down with
    | exactly m =>
      obtain ⟨hm, ⟨hm1, hm2⟩, hm3⟩ := hd
      have hm1 : m ≤ t := by rw [← ht]; exact hm1
      have hm3 : ∀ k, Works (put ρ g.j g.b) e i .atMost k → k ≤ m := hm3
      refine ⟨hm2, fun k hk hf => ?_⟩
      unfold apart at hf
      rcases side k hk with ⟨h, _⟩ | ⟨h, _⟩
      · exact (hu k h).elim
      · have := hm3 k h; omega
    | never => exact fun k hk => (side k hk).elim (fun h => hu k h.1) fun h => hd k h.1
    | atLeast => trivial
  | atLeast => trivial

end Cleap.Bridge.M172Fixed
