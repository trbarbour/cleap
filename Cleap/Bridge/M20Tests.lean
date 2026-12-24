import Cleap.Bridge.M13Client
import Cleap.Bridge.M14Find
import Cleap.Bridge.M15Client
import Cleap.Bridge.M18Reply
import Cleap.Bridge.M20Client
import Cleap.Bridge.M20Linear

/-!
# Cleap.Bridge.M20Tests: requested sums, and what isn't read (step M20)

doc/TASK-LEAN-PARALLEL-478.md M20.3; doc/reports/REPORT-M20.md.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (valueCons Con)
open Cleap.Bridge.AbsCases (firstOk Proposer)
open Cleap.Bridge.M13Client
open Cleap.Bridge.M15Client
open Cleap.Bridge.M20Client
open Cleap.Bridge.M20Linear

namespace Cleap.Bridge.M20Tests

/-- The requested number as a value. -/
abbrev num (n : Nat) : Val .nat := .ofNat n

/-- Step M14's elimination on the rows of a request. What it proposes is checked. -/
def search {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (n : Nat) : Option (List Int) :=
  match linearSystem ρ e (num n) with
  | .ok s => firstOk (linearOk ρ e (num n)) (M14Find.thenSum (M14Find.elimSharp ⟨500, 500, 10 ^ 9⟩) s.1 (M13Sum.rowsAt s.2 (List.replicate s.1 0)))
  | .error _ => none

/-- The coefficients and the constant, or the reason. -/
def reads {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) : List Int × Int ⊕ Unread := match result ρ 0 e with
  | .ok p => .inl p
  | .error r => .inr r

theorem ok_of_toOption {α : Type} {r : Except Unread α} {a : α} (h : r.toOption = some a) : r = .ok a := by
  cases r <;> cases h; rfl

/-! ## `a + b` -/

/-- **The rows of `pinnedSum` at 1.** The unknowns are in the order `w`, `v`, `u`, `b`, `a`. The first two rows are the guards, then `a + b ≤ 1`
and `a + b ≥ 1`. The library's reader has none of the last two. -/
theorem sum_rows :
    (linearSystem .nil pinnedSum.negQuery.body (num 1) |>.toOption) = some (5, [⟨1, [-1, 1, 1, 1, 1], 0⟩, ⟨2, [1, -1, -1, 1, 1], -1⟩,
      ⟨0, [0, 0, 0, 1, 1], -1⟩, ⟨0, [0, 0, 0, -1, -1], 1⟩]) ∧
    valueCons .nil pinnedSum.negQuery.body (num 1) = [] := by decide +kernel

/-- **`pinnedSum` doesn't give 1**, and elimination finds the sum: each guard once, and "at least 1" twice. -/
theorem sum_one : ¬ Derives (.nil : Env []) pinnedSum.negQuery.body (num 1) :=
  linearOk_excl (ls := [1, 1, 0, 2]) (by decide +kernel) (Total.ofNat 1)

theorem sum_found : search .nil pinnedSum.negQuery.body 1 = some [1, 1, 0, 2] := by decide +kernel

/-- **It gives 0**, by the numbers that satisfy the rows. So no sum is accepted there. -/
theorem sum_zero : Derives (.nil : Env []) pinnedSum.negQuery.body (num 0) ∧ ∀ ls, linearOk .nil pinnedSum.negQuery.body (num 0) ls = false := by
  have h : noSum .nil pinnedSum.negQuery.body (num 0) = true := by decide +kernel
  refine ⟨?_, noSum_exact h⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (show (linearSystem .nil pinnedSum.negQuery.body (num 0)).toOption.isSome = true by decide +kernel)
  exact (noSum_result (ok_of_toOption hs) trivial h).2

/-- **So the certificate of 1 is about 1 only**: refused at 0. It checks again at 2, and is a proof there too. -/
theorem changed_request :
    [0, 1, 2, 3].map (fun n => linearOk .nil pinnedSum.negQuery.body (num n) [1, 1, 0, 2]) = [false, true, true, true] := by decide +kernel

/-- **What the check refuses**: the two rows of the equation exchanged; a negative multiplier, for a guard and for the equation; one too few and one
too many. -/
theorem malformed :
    [[1, 1, 2, 0], [-1, 1, 0, 2], [1, 1, -2, 0], [1, 1, 0], [1, 1, 0, 2, 0], []].map
      (linearOk .nil pinnedSum.negQuery.body (num 1)) = List.replicate 6 false := by decide +kernel

/-! ## `a + a` -/

/-- **An unknown that is used twice has the coefficient 2.** The unknowns are `w`, `u`, `a`. -/
theorem twice_rows : reads .nil twice.negQuery.body = .inl ([0, 0, 2], 0) := by decide +kernel

/-- 3 and 4 fall to one sum, with "at least" once. 0 and 2 are results. -/
theorem twice_sums :
    [3, 4].map (search .nil twice.negQuery.body) = [some [2, 2, 0, 1], some [2, 2, 0, 1]] ∧
    [0, 2].map (fun n => noSum .nil twice.negQuery.body (num n)) = [true, true] := by decide +kernel

/-- **1 is not a result, since it is odd, and no sum can say so**: with `a = 1/2` every row holds. -/
theorem twice_odd :
    ¬ Derives (.nil : Env []) twice.negQuery.body (num 1) ∧ (∀ ls, linearOk .nil twice.negQuery.body (num 1) ls = false) ∧
      impossible? .nil twice.negQuery.body (num 1) = some (.step 0 2) ∧ noSum .nil twice.negQuery.body (num 1) = false := by
  have hi : impossible? .nil twice.negQuery.body (num 1) = some (.step 0 2) := by decide +kernel
  refine ⟨impossible?_excl hi (Total.ofNat 1), fun ls => ?_, hi, by decide +kernel⟩
  have hs := ok_of_toOption (show (linearSystem .nil twice.negQuery.body (num 1)).toOption =
      some (3, [⟨1, [-1, 1, 1], 0⟩, ⟨2, [1, -1, 0], -1⟩, ⟨0, [0, 0, 2], -1⟩, ⟨0, [0, 0, -2], 1⟩]) by decide +kernel)
  unfold linearOk; rw [hs]
  exact M13Sum.no_sum_of_fraction (y := [1, 0, 1]) (d := 2) (by decide) (by decide) rfl ls

/-! ## Three numbers, a constant, and a public input -/

/-- **An inner sum is a `let` in the source term**, and is read through it. 0 is excluded by the guard and "at most 0". -/
theorem three_sum :
    reads .nil three.negQuery.body = .inl ([1, 1, 1], 0) ∧
    LeastPoint.equation (SumFibre.numIx .nil) 0 three.negQuery.body = none ∧
    search .nil three.negQuery.body 0 = some [1, 1, 0] ∧ noSum .nil three.negQuery.body (num 1) = true := by decide +kernel

theorem three_zero : ¬ Derives (.nil : Env []) three.negQuery.body (num 0) :=
  linearOk_excl (ls := [1, 1, 0]) (by decide +kernel) (Total.ofNat 0)

/-- `a ≤ 3`, and the result 2. -/
def constant : Tm [] .nat := .let_ .free (.guard (.atom .le [(1, .here)] (-3)) (.succ (.succ .nzero)))

/-- **A constant is read, and an equation without unknowns can be wrong by itself.** That is a statement about the value, unlike `Unread`. -/
theorem constant_result :
    reads .nil constant = .inl ([0], 2) ∧ [1, 2, 3].map (search .nil constant) = [some [0, 1, 0], none, some [0, 0, 1]] ∧
    [1, 2, 3].map (fun n => impossible? .nil constant (num n)) = [some (.below 2), none, some (.step 2 0)] ∧
    noSum .nil constant (num 2) = true := by decide +kernel

/-- **A public input is a number of the environment.** At `k = 2` the results are 2 to 5, and at `k = 4` the certificate of 6 is refused. -/
theorem public_input :
    let e := shifted.negQuery.body
    reads (Inp.env (shifted.input 2)) e = .inl ([1], 2) ∧ reads (Inp.env (shifted.input 4)) e = .inl ([1], 4) ∧
    [1, 5, 6].map (search (Inp.env (shifted.input 2)) e) = [some [0, 1, 0], none, some [1, 0, 1]] ∧
    linearOk (Inp.env (shifted.input 4)) e (num 6) [1, 0, 1] = false ∧ noSum (Inp.env (shifted.input 4)) e (num 6) = true := by decide +kernel

/-- **An input that isn't a number is a reason, and not the number 0.** -/
theorem undefined_input :
    reads (.cons .bot .nil : Env [.nat]) (.let_ .free (.recNat (.var .here) (.var (.there .here)) (.succ (.var .here)))) = .inr (.input 0) ∧
    reads (.cons .bot .nil : Env [.nat]) (.let_ .free (.var .here)) = .inl ([1], 0) := by decide +kernel

/-! ## What isn't read -/

section Unsupported

abbrev plus {Γ : Ctx} (x y : Tm Γ .nat) : Tm Γ .nat := Cleap.Source.Tm.add x y

/-- `a · a`, by recursion on the first factor. -/
def square : Tm [] .nat := .let_ .free (.recNat (.var .here) .nzero (plus (.var .here) (.var (.there (.there .here)))))

/-- `a` or `a + 1`. -/
def either : Tm [] .nat := .let_ .free (.choice (.var .here) (.succ (.var .here)))

/-- `a`'s predecessor, and 0 for 0. -/
def lower : Tm [] .nat := .let_ .free (.caseNat (.var .here) .nzero (.var .here))

/-- `a ≤ 1`, and then an unknown that is bound behind the guard. -/
def late : Tm [] .nat := .let_ .free (.guard (.atom .le [(1, .here)] (-1)) (.let_ .free (plus (.var .here) (.var (.there .here)))))

/-- `let s := a + b`, a guard, and `s`. The guard isn't among the leading ones, and neither reader passes it. -/
def named : Tm [] .nat := .let_ .free (.let_ .free (.let_ (plus (.var (.there .here)) (.var .here))
  (.guard (.atom .le [(1, .here)] (-1)) (.var .here))))

/-- **Each form that isn't in the grammar has its reason**, also inside a sum. -/
theorem unsupported :
    [square, either, lower, late, named, .let_ .free (plus (.var .here) .free), .failed, .fst (.pair .nzero .nzero)].map (reads .nil) =
      [.inr .recursion, .inr .choice, .inr .test, .inr .unknown, .inr .guard, .inr .unknown, .inr .failed, .inr .projection] := by decide +kernel

/-- **No value and no list of multipliers has a certificate there**: a reason isn't a refutation. `either` gives 0. -/
theorem unsupported_none (v : Val .nat) (ls : List Int) : linearOk .nil either v ls = false ∧ impossible? .nil either v = none :=
  ⟨by cases h : v.num? <;> (unfold linearOk linearSystem rows?; rw [h]; rfl), rfl⟩

theorem either_zero : Derives .nil either (num 0) :=
  Derives.let_iff.mpr ⟨num 0, .free, .choiceL (Derives.var_iff.mpr (Cleap.Source.Le.refl _))⟩

/-- **An unread part that the result doesn't use does no harm**, as in the source language. -/
theorem unused : reads .nil (.let_ .free (.let_ (.choice .nzero .failed : Tm [.nat] .nat) (.succ (.var (.there .here))))) = .inl ([1], 1) := by
  decide +kernel

/-- `let x := x + x` as often as asked, and the last name. -/
def doubled : Nat → {Γ : Ctx} → Tm (.nat :: Γ) .nat
  | 0, _ => .var .here
  | n + 1, _ => .let_ (plus (.var .here) (.var .here)) (doubled n)

/-- **A shared name is read once**, though its form is looked up at every use: 24 doublings give a coefficient of 2 ^ 24 without 2 ^ 24 steps. -/
theorem shared_names : reads .nil (.let_ .free (doubled 24) : Tm [] .nat) = .inl ([2 ^ 24], 0) := by decide +kernel

end Unsupported

/-! ## The old equations, and claims that change -/

/-- **`pinned` is as before**: the same rows, and step M15's certificate. -/
theorem old_control :
    (rows? .nil pinned.negQuery.body (num 1)).toOption = some (valueCons .nil pinned.negQuery.body (num 1)) ∧
    (valueCons .nil pinned.negQuery.body (num 1)).length = 2 ∧
    linearOk .nil pinned.negQuery.body (num 1) [1, 1, 0, 2] = true ∧ noSum .nil pinned.negQuery.body (num 0) = true := by decide +kernel

/-- **"The equation isn't read" stops being a proof of a miss.** Step M18's `noSums` holds of `pinnedSum` at 1 for that reason, and the table says
"no rule applies" today. With these rows there is a certificate, so that condition has to ask this reader. -/
theorem unread_no_more :
    M18Reply.noSums .nil pinnedSum.negQuery.body (num 1) = true ∧
    ruleStatusAt ValRule.libXVChecker pinnedSum.negTable .nil pinnedSum.negQuery.body (num 1) false false = .noRule ∧
    noSum .nil pinnedSum.negQuery.body (num 1) = false ∧ linearOk .nil pinnedSum.negQuery.body (num 1) [1, 1, 0, 2] = true := by decide +kernel

/-- The three new clients have the same reply today, each at a value that a sum excludes. -/
theorem open_today :
    ruleStatusAt ValRule.libXVChecker twice.negTable .nil twice.negQuery.body (num 3) false false = .noRule ∧
    ruleStatusAt ValRule.libXVChecker three.negTable .nil three.negQuery.body (num 0) false false = .noRule ∧
    ruleStatusAt ValRule.libXVChecker shifted.negTable (Inp.env (shifted.input 2)) shifted.negQuery.body (num 6) false false = .noRule := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M20Linear.read_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M20Linear.read_iff
/-- info: 'Cleap.Bridge.M20Linear.read_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.read_value
/-- info: 'Cleap.Bridge.M20Linear.rows?_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.rows?_iff
/-- info: 'Cleap.Bridge.M20Linear.request_sol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.request_sol
/-- info: 'Cleap.Bridge.M20Linear.request_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.request_iff
/-- info: 'Cleap.Bridge.M20Linear.linearOk_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.linearOk_excl
/-- info: 'Cleap.Bridge.M20Linear.noSum_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.noSum_exact
/-- info: 'Cleap.Bridge.M20Linear.impossible?_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.impossible?_excl
/-- info: 'Cleap.Bridge.M20Linear.rows?_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.rows?_old
/-- info: 'Cleap.Bridge.M20Linear.linearOk_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M20Linear.linearOk_old

end Cleap.Bridge.M20Tests
