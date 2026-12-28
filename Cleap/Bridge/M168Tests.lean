import Cleap.Bridge.M168Split
import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M168Tests: a value between two results, and evidence with one split (step M168)

doc/TASK-LEAN-AFTER-1258.md M168; doc/reports/REPORT-M168.md. The kernel computes every answer here. Guards, rows and unknowns are counted from 0.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M108Support (Support)
open Cleap.Bridge.M158Value (Scope between_none)
open Cleap.Bridge.M168Split

namespace Cleap.Bridge.M168Tests

/-! ## Twice a number

The result is `w`, the outer unknown (1). The inner one (0) is `a`. -/

/-- `w = 2a`. -/
def twice : Tm [.nat, .nat] .bit := .atom .eq [(1, .there .here), (-2, .here)] 0
/-- `a ≤ k`. -/
def cap (k : Nat) : Tm [.nat, .nat] .bit := .atom .le [(1, .here)] (-k)
/-- `3 ≤ 2a` and `2a ≤ 3`. -/
def over3 : Tm [.nat, .nat] .bit := .atom .le [(-2, .here)] 3
def under3 : Tm [.nat, .nat] .bit := .atom .le [(2, .here)] (-3)
def query (gs : List (Tm [.nat, .nat] .bit)) : Tm [] .nat := .let_ (a := .nat) .free (.let_ (a := .nat) .free (gs.foldr .guard (.var (.there .here))))

/-- A result of a query, from its two numbers. -/
theorem result {gs : List (Tm [.nat, .nat] .bit)} {n : Nat} (us : List Nat) (h : M50Numbers.numberAt? us (M50Numbers.read .nil) (query gs) = some n) : Derives .nil (query gs) (.ofNat n) :=
  M50Numbers.valueResult (M50Numbers.reads_read .nil) h

/-- **1 is between the results 0 and 2.** With `a ≤ 0` the result is at most 0, and with `1 ≤ a` it is at least 2. The rows are `w ≤ 2a`, `2a ≤ w`, `w ≤ 1` and `1 ≤ w`, and the last number of each case is for its assumption. -/
def middle : Split := ⟨0, 0, ⟨[1, 0, 0, 1], 2⟩, ⟨[0, 1, 1, 0], 2⟩⟩

/-- **The cases exclude opposite sides, and together only the value.** -/
theorem one : explain .nil (query [twice]) (.ofNat 1) middle = .ok (.split ⟨⟨[0], true⟩, middle, (.from, .upTo), .only⟩) := rfl

/-- What that says: 1 isn't a result, with the shown guard alone and with any others beside it. -/
theorem one_out : ¬ Derives .nil (query [twice]) (.ofNat 1) := (explain_ok one).original (.ofNat 1) rfl rfl rfl

/-- **It isn't "no result"**: 0 and 2 are results. So no evidence for 1 says more than `only`, both cases use their assumption, and there is no evidence without a split. -/
theorem neighbours : Derives .nil (query [twice]) (.ofNat 0) ∧ Derives .nil (query [twice]) (.ofNat 2) := ⟨result [0, 0] rfl, result [2, 1] rfl⟩

theorem always_only {s : Split} (h : splitOk .nil (query [twice]) (.ofNat 1) s = true) (hn : s.Apart .nil (query [twice])) :
    s.joint .nil (query [twice]) = .only ∧ (shownBy .nil (query [twice]) (.ofNat 1) s).value = true ∧ s.below.assumed ≠ 0 ∧ s.above.assumed ≠ 0 :=
  have h := splitOk_iff.mp h
  have ⟨h0, h2⟩ := neighbours
  ⟨between_only h hn rfl rfl rfl (Nat.zero_le 1) (Nat.le_succ 1) (.ofNat 0) (.ofNat 2) h0 h2, value_kept h hn rfl (.ofNat 0) h0,
    between_uses h rfl rfl rfl (Nat.zero_le 1) (Nat.le_succ 1) (.ofNat 0) (.ofNat 2) h0 h2⟩

theorem no_sum (ls : List Int) : M15Sum.valueSumOk .nil (query [twice]) (.ofNat 1) ls = false :=
  between_none rfl rfl rfl (Nat.zero_le 1) (Nat.le_succ 1) (.ofNat 0) (.ofNat 2) neighbours.1 neighbours.2 ls

/-! ## Places -/

/-- **Guards that play no part go, and an equation takes two places.** Guard 2 is shown, not its equal 0, and the unused equation 0 leaves no zeros behind. With `a ≤ 9` in between the numbers stay right. -/
theorem places : explain .nil (query [twice, cap 9, twice]) (.ofNat 1) ⟨0, 0, ⟨[0, 0, 0, 1, 0, 0, 1], 2⟩, ⟨[0, 0, 0, 0, 1, 1, 0], 2⟩⟩ = .ok (.split ⟨⟨[2], true⟩, middle, (.from, .upTo), .only⟩) := rfl

/-- **Each case may have guards of its own.** Both are shown, and each list keeps a place for the other one's rows. -/
theorem union : explain .nil (query [twice, cap 9, twice]) (.ofNat 1) ⟨0, 0, ⟨[1, 0, 0, 0, 0, 0, 1], 2⟩, ⟨[0, 0, 0, 0, 1, 1, 0], 2⟩⟩ =
    .ok (.split ⟨⟨[0, 2], true⟩, ⟨0, 0, ⟨[1, 0, 0, 0, 0, 1], 2⟩, ⟨[0, 0, 0, 1, 1, 0], 2⟩⟩, (.from, .upTo), .only⟩) := rfl

/-- Any other guards may stand in the place of the first two. -/
theorem others (w : M108Support.Other) : ¬ Derives .nil (M108Support.others ⟨[2], true⟩ w (query [twice, cap 9, twice])) (.ofNat 1) := (explain_ok places).others w (.ofNat 1) rfl rfl rfl

/-- **Rows that undo each other** are taken out of each case: the two of the value, and the two of an equation. -/
theorem undone : explain .nil (query [twice]) (.ofNat 1) ⟨0, 0, ⟨[1, 0, 4, 5], 2⟩, ⟨[2, 3, 1, 0], 2⟩⟩ = .ok (.split ⟨⟨[0], true⟩, middle, (.from, .upTo), .only⟩) := rfl

/-! ## One side, or everything -/

/-- **One case excludes everything, the other one a side.** With `3 ≤ 2a`, at most 1 is no `a`, and from 2 on the result is at least 4. So all up to 3 are excluded, which is no more than the second case says. -/
theorem side : explain .nil (query [twice, over3]) (.ofNat 3) ⟨0, 1, ⟨[0, 0, 1, 0, 0], 2⟩, ⟨[0, 1, 0, 1, 0], 2⟩⟩ =
    .ok (.split ⟨⟨[0, 1], true⟩, ⟨0, 1, ⟨[0, 0, 1, 0, 0], 2⟩, ⟨[0, 1, 0, 1, 0], 2⟩⟩, (.every, .upTo), .upTo⟩) := rfl

theorem two_out : ¬ Derives .nil (query [twice, over3]) (.ofNat 2) := (explain_ok side).original (m := 3) (m' := 2) (.ofNat 2) rfl rfl (Nat.le_succ 2)

/-- 4 is a result, so the first case alone doesn't make it "no result". -/
theorem four : Derives .nil (query [twice, over3]) (.ofNat 4) := result [4, 2] rfl

/-- **The equation of the value isn't used in either case**: `2a = 3` has no solution. Then it goes, the equation of guard 1 goes too, and there is no result at all. -/
theorem nothing : explain .nil (query [over3, twice, under3]) (.ofNat 5) ⟨0, 1, ⟨[1, 0, 0, 0, 0, 0], 2⟩, ⟨[0, 0, 0, 1, 0, 0], 2⟩⟩ =
    .ok (.split ⟨⟨[0, 2], false⟩, ⟨0, 1, ⟨[1, 0], 2⟩, ⟨[0, 1], 2⟩⟩, (.every, .every), .every⟩) := rfl

theorem no_result : Excl .nil (query [over3, twice, under3]) := fun v' hv hd => by
  obtain ⟨m', rfl⟩ := hv.exists_ofNat
  exact (explain_ok nothing).original hv rfl (PairSound.num?_ofNat m') trivial hd

/-! ## An assumption that isn't used -/

/-- **Then the case holds for all numbers and no split is needed.** `w ≤ 2a` and `a ≤ 2` exclude all from 5 on. -/
theorem idle : explain .nil (query [twice, cap 2]) (.ofNat 5) ⟨0, 0, ⟨[1, 0, 2, 0, 1], 0⟩, ⟨[1, 0, 2, 0, 1], 0⟩⟩ = .ok (.plain [1, 0, 2, 0, 1] ⟨⟨[0, 1], true⟩, [1, 0, 2, 0, 1], .from⟩) ∧
    explain .nil (query [twice, cap 2]) (.ofNat 5) ⟨0, 0, ⟨[1, 0, 0, 0, 1], 2⟩, ⟨[1, 0, 2, 0, 1], 0⟩⟩ = .ok (.plain [1, 0, 2, 0, 1] ⟨⟨[0, 1], true⟩, [1, 0, 2, 0, 1], .from⟩) := ⟨rfl, rfl⟩

/-! ## What is refused -/

/-- **A missing case**: no multipliers for the numbers from 1 on, or those of the other case. The rest of the evidence is right. -/
theorem missing : explain .nil (query [twice]) (.ofNat 1) ⟨0, 0, ⟨[1, 0, 0, 1], 2⟩, ⟨[], 0⟩⟩ = .error (.above none) ∧
    explain .nil (query [twice]) (.ofNat 1) ⟨0, 0, ⟨[1, 0, 0, 1], 2⟩, ⟨[0, 0, 0, 0], 0⟩⟩ = .error (.above (some ([0, 0], 0))) ∧
    explain .nil (query [twice]) (.ofNat 1) ⟨0, 0, ⟨[1, 0, 0, 1], 2⟩, ⟨[1, 0, 0, 1], 2⟩⟩ = .error (.above (some ([-4, 0], 3))) ∧
    explain .nil (query [twice]) (.ofNat 1) ⟨0, 0, ⟨[0, 1, 1, 0], 2⟩, ⟨[0, 1, 1, 0], 2⟩⟩ = .error (.below (some ([4, 0], -1))) := ⟨rfl, rfl, rfl, rfl⟩

/-- **The results next to 1**, a split at another number, at an unknown that isn't there, and a negative multiplier. -/
theorem refused : explain .nil (query [twice]) (.ofNat 0) middle = .error (.below (some ([0, 0], 0))) ∧ explain .nil (query [twice]) (.ofNat 2) middle = .error (.above (some ([0, 0], 0))) ∧
    explain .nil (query [twice]) (.ofNat 1) { middle with k := 1 } = .error (.below (some ([0, 0], -1))) ∧ explain .nil (query [twice]) (.ofNat 1) { middle with unknown := 2 } = .error (.noUnknown 2) ∧
    explain .nil (query [twice]) (.ofNat 1) { middle with above := ⟨[-1, 0, 1, 0], 2⟩ } = .error (.above none) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A result is never excluded**, by any split. -/
theorem never {s : Split} : splitOk .nil (query [twice]) (.ofNat 2) s = false := Bool.eq_false_iff.mpr fun h =>
  have ⟨h, hn⟩ := split_settle (splitOk_iff.mp h)
  split_excl h hn (.ofNat 2) neighbours.2

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M168Split.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M168Split.explain_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_all
/-- info: 'Cleap.Bridge.M168Split.between_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms between_only
/-- info: 'Cleap.Bridge.M168Tests.always_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms always_only
/-- info: 'Cleap.Bridge.M168Tests.no_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_result
/-- info: 'Cleap.Bridge.M168Tests.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms never

end Cleap.Bridge.M168Tests
