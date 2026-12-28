import Cleap.Bridge.M148Short
import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M157Reached: when the amount is enough, by a computed check (step M157, an experiment)

doc/TASK-LEAN-AFTER-1201.md M157; doc/reports/REPORT-M157.md. Step M148 proves a lower bound: every change of one input that gives a result is at least so large. **Here a plan at exactly that number is the evidence that
it is enough.** Then the amount is the smallest one (`least_ok`).

* `put`: the environment with one number changed.
* `reached?`: one evaluation that computes to `true` for a plan, given as private numbers with the outermost first. `reached_ok`: then `Reached` holds.
* `least_ok`: both parts as one statement about changes of this input alone, `Least`.
* `always_ok`: where the evidence has no input in it, there is no result at all, for any inputs.
* `amount?`: **the one answer for an input**, from the search's own derivation and, if there is one, a plan: the smallest change, a lower bound, or that no number of this input does it. `amount_ok` says what each one means.
  In every other case there is no amount but the reason, a `Withheld`.

`#logic_neg_find` uses only `put` (step M167A). No rule or table reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M157Reached

open Cleap.Bridge.M50Numbers (read reads_read numberAt?)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M148Short

/-- `ρ` with the number `n` for input `i`. An input that isn't a number stays as it is. -/
def put : {Γ : Ctx} → Env Γ → Nat → Nat → Env Γ
  | _, .nil, _, _ => .nil
  | .nat :: _, .cons _ ρ, 0, n => .cons (.ofNat n) ρ
  | _ :: _, .cons v ρ, 0, _ => .cons v ρ
  | _, .cons v ρ, i + 1, n => .cons v (put ρ i n)

/-- The input that the shortfall asks for: exactly its bound. -/
def target {Γ : Ctx} (ρ : Env Γ) (s : Shortfall) : Env Γ := put ρ s.bound.input s.bound.number.toNat

/-- **Whether `us` is a plan at the bound.** The assumed bounds are looked at again there, and so is the distance. -/
def reached? {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (as : List Bound) (s : Shortfall) (us : List Nat) : Bool :=
  as.all (fun b => decide (b.Holds (inputs (target ρ s)))) && decide (s.bound.moved (inputs ρ) (inputs (target ρ s)) = s.amount) &&
    (numberAt? us (read (target ρ s)) e).isSome

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {as : List Bound} {s : Shortfall} {us : List Nat}

/-- What the check says: a result at the bound, with the assumed bounds and the distance. -/
theorem target_ok (h : reached? ρ e as s us = true) : (∀ b ∈ as, b.Holds (inputs (target ρ s))) ∧
    s.bound.moved (inputs ρ) (inputs (target ρ s)) = s.amount ∧ ∃ v, Total v ∧ Derives (target ρ s) e v := by
  unfold reached? at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨fun b hb => of_decide_eq_true (List.all_eq_true.mp h.1.1 b hb), of_decide_eq_true h.1.2, M50Numbers.anyResult (reads_read _) h.2⟩

/-- **The amount is enough.** -/
theorem reached_ok (h : reached? ρ e as s us = true) : Reached ρ e as s :=
  let ⟨ha, hm, v, hv, hd⟩ := target_ok h
  ⟨_, v, hv, hd, ha, hm⟩

/-- **The smallest change of one input.** With the others as they are the bound itself has a result, and every number with a result is at the bound or beyond. -/
structure Least (ρ : Env Γ) (e : Tm Γ .nat) (s : Shortfall) : Prop where
  none : AbsRules.Excl ρ e
  positive : 0 < s.amount
  /-- A result at exactly this distance. -/
  enough : s.bound.moved (inputs ρ) (inputs (target ρ s)) = s.amount ∧ ∃ v, Total v ∧ Derives (target ρ s) e v
  least : ∀ {n : Nat} {v : Val .nat}, Total v → Derives (put ρ s.bound.input n) e v → (s.amount : Int) ≤ s.bound.moved (inputs ρ) (inputs (put ρ s.bound.input n))

/-- Changing one input leaves the others. -/
theorem inputs_put : ∀ {Γ : Ctx} (ρ : Env Γ) (i n j : Nat), j ≠ i → (inputs (put ρ i n)).getD j 0 = (inputs ρ).getD j 0
  | [], .nil, _, _, _, _ => rfl
  | a :: _, .cons _ _, 0, _, j, h => by
    cases j with
    | zero => exact absurd rfl h
    | succ j => cases a <;> rfl
  | a :: _, .cons _ ρ, i + 1, n, j, h => by
    cases j with
    | zero => cases a <;> rfl
    | succ j => cases a <;> exact inputs_put ρ i n j fun e => h (congrArg (· + 1) e)

/-- A bound on another input holds after the change if it held before. -/
theorem holds_put {b : Bound} {i n : Nat} (h : b.input ≠ i) (hb : b.Holds (inputs ρ)) : b.Holds (inputs (put ρ i n)) := by
  unfold Bound.Holds at hb ⊢
  rwa [inputs_put ρ i n b.input h]

/-- **Both parts together.** No assumed bound is about the input itself, which is one more thing that is computed. -/
theorem least_ok {i : Nat} {D : Derivation} (h : explain? ρ e i D = .ok (as, s)) (ho : as.all (fun b => b.input != s.bound.input) = true)
    (hr : reached? ρ e as s us = true) : Least ρ e s :=
  have needs := explain_ok h
  { none := needs.none
    positive := needs.positive
    enough := (target_ok hr).2
    least := fun hv hd => needs.least hv hd fun b hb => holds_put (bne_iff_ne.mp (List.all_eq_true.mp ho b hb)) (needs.today b hb) }

/-! ## No input is responsible -/

/-- Whether the inequality about all inputs has no input in it and is false. -/
def always (r : Cleap.Bridge.M23Round.Row) : Bool := (nonzero r.1 0).isEmpty && decide (0 < r.2)

/-- **Then there is no result whatever the inputs are**, so there is no amount to give. -/
theorem always_ok {D : Derivation} {r : Cleap.Bridge.M23Round.Row} (h : weighted? ρ e D = .ok r) (hr : always r = true) {ρ' : Env Γ} : AbsRules.Excl ρ' e := fun v hv hd => by
  unfold always at hr
  rw [Bool.and_eq_true] at hr
  have := weighted_holds h hv hd
  rw [dot_nonzero r.1 (inputs ρ') 0, List.isEmpty_iff.mp hr.1] at this
  have hk : 0 < r.2 := of_decide_eq_true hr.2
  have h0 : over (inputs ρ') 0 [] = 0 := rfl
  omega

/-! ## The answer for one input -/

inductive Amount where
  /-- The smallest change of this input alone. -/
  | exactly (s : Shortfall)
  /-- At least so much, as long as the assumed bounds hold. Whether it is enough isn't said. -/
  | atLeast (as : List Bound) (s : Shortfall)
  /-- As long as the assumed bounds hold, no number of this input is small enough. -/
  | never (as : List Bound) (b : Bound)
  deriving DecidableEq, Repr

/-- A bound that no number keeps to. -/
def Bound.empty (b : Bound) : Bool := match b.side with
  | .atLeast => false
  | .atMost => decide (b.number < 0)

theorem Bound.empty_ok {b : Bound} (h : Bound.empty b = true) (xs : List Nat) : ¬ b.Holds xs := by
  obtain ⟨i, side, k⟩ := b
  cases side with
  | atLeast => cases h
  | atMost =>
    have hk : k < 0 := of_decide_eq_true h
    intro hb
    have hb : ((xs.getD i 0 : Nat) : Int) ≤ k := hb
    omega

/-- **The answer for input `i`**, from evidence `D` about today's numbers and a plan `us`, if there is one. Everything is checked here. A wrong plan costs only the word "exactly". -/
def amount? {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (D : Derivation) (us : Option (List Nat)) : Except Withheld Amount := match explain? ρ e i D with
  | .error w => .error w
  | .ok (as, s) =>
    if Bound.empty s.bound then .ok (.never as s.bound)
    else if us.any (reached? ρ e as s) && as.all (fun b => b.input != s.bound.input) then .ok (.exactly s)
    else .ok (.atLeast as s)

/-- **What the answer means.** -/
def Amount.Means {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) : Amount → Prop
  | .exactly s => Least ρ e s
  | .atLeast as s => Needs ρ e as s
  | .never as _ => ∀ {ρ' : Env Γ} {v : Val .nat}, Total v → (∀ b ∈ as, b.Holds (inputs ρ')) → ¬ Derives ρ' e v

theorem amount_ok {i : Nat} {D : Derivation} {us : Option (List Nat)} {a : Amount} (h : amount? ρ e i D us = .ok a) : a.Means ρ e := by
  unfold amount? at h
  split at h
  · cases h
  · rename_i as s hs
    split at h
    · rename_i he
      cases h
      exact fun hv ha hd => Bound.empty_ok he _ ((explain_ok hs).bound hv hd ha)
    · split at h
      · rename_i hr
        cases h
        rw [Bool.and_eq_true] at hr
        cases us with
        | none => cases hr.1
        | some us => exact least_ok hs hr.2 hr.1
      · cases h
        exact explain_ok hs

end Cleap.Bridge.M157Reached
