import Cleap.Bridge.M15Client
import Cleap.Bridge.M15Sum
import Cleap.Bridge.M13Client

/-!
# Cleap.Bridge.M15Tests: one value excluded by a sum, and what must not be (step M15)

doc/TASK-LEAN-AFTER-451.md M15.1, M15.2. The 100,000 requests are measured outside the library, by `scripts/m15`
(`doc/reports/REPORT-M15.md`).
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum
open Cleap.Bridge.M15Client
open Cleap.Bridge.M13Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer supplied)
open Cleap.Source (Total Derives)

namespace Cleap.Bridge.M15Tests

/-- The sum for `pinned` at 1: both guards once, and "the result is at least 1" twice. -/
def twice : List Int := [1, 1, 0, 2]

/-! ## The request that the tables leave open (M15.1) -/

/-- **The rows, from the request itself**: the two guards, then the result at most 1 and at least 1. The unknowns are in the order `w`, `v`, `u`,
`a`. -/
theorem rows_one : valueSystem (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) =
    (4, [⟨1, [-1, 1, 1, 1], 0⟩, ⟨2, [1, -1, -1, 1], -1⟩, ⟨0, [0, 0, 0, 1], -1⟩, ⟨0, [0, 0, 0, -1], 1⟩]) := by decide +kernel

/-- **`pinned` doesn't give 1.** -/
theorem pinned_one : ¬ Derives (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) :=
  valueSumOk_excl (ls := twice) (by decide +kernel) (Total.ofNat 1)

/-- **It gives 0**: the member is the command's own reply. -/
theorem pinned_zero : Derives (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) :=
  Reaches.derives (us := [0, 0, 0, 0]) <| by
    have hm : ((Cleap.Bridge.LineMember.source pinned.negQuery.body pinned.input (.ofNat 0)).map (·.unknowns)) = some [0, 0, 0, 0] := by
      decide +kernel
    obtain ⟨m, -, hu⟩ := Option.map_eq_some_iff.mp hm
    exact hu ▸ m.reach

/-- **So the exclusion of 1 is no refutation of the guards**: `pinned` has a result, and a cache whose key is the guards could not hold it. -/
theorem pinned_has : ¬ Cleap.Bridge.AbsRules.Excl (Inp.env pinned.input) pinned.negQuery.body :=
  fun h => h _ (Total.ofNat 0) pinned_zero

/-- **At 0 no list of multipliers is accepted**, that of 1 among them. -/
theorem pinned_zero_none (ls : List Int) : valueSumOk (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) ls = false :=
  valueSumOk_of_derives (Total.ofNat 0) pinned_zero ls

/-- The library's search finds that too. -/
theorem pinned_zero_noSum : noSum (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) = true := by decide +kernel

/-! ## The certificate of 1 at other requests (M15.2) -/

/-- **Another value**: refused at 0, where the sum says `-1 ≤ 0`. At 2 and 3 it checks again, so it is a proof there too. -/
theorem other_values :
    [0, 1, 2, 3].map (fun n => why? (Inp.env pinned.input) pinned.negQuery.body (.ofNat n) twice) =
      [some (.holds (-1)), none, none, none] := by decide +kernel

/-- **A changed guard**: with `w + a ≤ u + v + 2` the value 1 is a result, and the multipliers say `0 ≤ 0`. At 2 they check. -/
theorem changed_guard :
    why? (Inp.env pinned2.input) pinned2.negQuery.body (.ofNat 1) twice = some (.holds 0) ∧
    why? (Inp.env pinned2.input) pinned2.negQuery.body (.ofNat 2) twice = none ∧
    noSum (Inp.env pinned2.input) pinned2.negQuery.body (.ofNat 1) = true := by decide +kernel

/-- **A changed environment**: the same body with the constant public. The multipliers exclude 1 for `k = 0` and `k = 1`, and nothing for
`k = 2`, where 1 is a result. -/
theorem changed_environment :
    [0, 1, 2].map (fun k => why? (Inp.env (pinnedBy.input k)) pinnedBy.negQuery.body (.ofNat 1) twice) =
      [none, none, some (.holds 0)] ∧
    noSum (Inp.env (pinnedBy.input 2)) pinnedBy.negQuery.body (.ofNat 1) = true := by decide +kernel

/-- **A certificate carried over is a proof where it checks, whoever made it**: that of `pinned` at 1, for another query, environment and
value. -/
theorem retried : (SumCert.retry ⟨twice, by decide +kernel⟩ (ρ := Inp.env pinned.input) (e := pinned.negQuery.body) (v := .ofNat 1)
    (Inp.env (pinnedBy.input 3)) pinnedBy.negQuery.body (.ofNat 2)).toBool = true := by decide +kernel

theorem pinnedBy_two : ¬ Derives (Inp.env (pinnedBy.input 3)) pinnedBy.negQuery.body (.ofNat 2) :=
  valueSumOk_excl (ls := twice) (by decide +kernel) (Total.ofNat 2)

/-! ## Malformed evidence (M15.2) -/

/-- **What the check refuses, with its reason**: a short list and a long one, as for the guards alone; a negative multiplier, for a guard and for
a row of the equation; two rows exchanged; a multiplier left out, changed, or none at all. -/
theorem malformed :
    [[1, 1], [1, 1, 0], [1, 1, 0, 2, 0], [], [-1, 1, 0, 2], [1, 1, -2, 0], [1, 1, 2, 0], [1, 0, 0, 2], [1, 1, 0, 3], [0, 0, 0, 0]].map
        (why? (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1)) =
      [some (.length 4 2), some (.length 4 3), some (.length 4 5), some (.length 4 0), some (.negative 0 (-1)), some (.negative 2 (-2)),
        some (.holds (-3)), some (.leftover 0 (-1)), some (.leftover 3 (-1)), some (.holds 0)] := by decide +kernel

/-- `x ≤ 5` and `x ≤ 3` with the result `x`, asked for 0. -/
def negEnv : Cleap.Source.Env [] := .nil
def negTerm : Cleap.Source.Tm [] .nat :=
  .let_ .free (.guard (.atom .le [(1, .here)] (-5)) (.guard (.atom .le [(1, .here)] (-3)) (.var .here)))

/-- **Why a negative multiplier is refused**: turning `x ≤ 5` round would "exclude" 0, which is a result. -/
theorem negative_unsound :
    why? negEnv negTerm (.ofNat 0) [-1, 1, 0, 0] = some (.negative 0 (-1)) ∧
    valueSystem negEnv negTerm (.ofNat 0) = (1, [⟨1, [1], -5⟩, ⟨2, [1], -3⟩, ⟨0, [1], 0⟩, ⟨0, [-1], 0⟩]) ∧
    noSum negEnv negTerm (.ofNat 0) = true ∧ (0 : Int) ≤ -1 * 1 + 1 * 1 ∧ (0 : Int) < -1 * (-5) + 1 * (-3) := by decide +kernel

/-! ## A request whose equation isn't read (M15.1) -/

/-- **The result `a + b` isn't read**, so the rows are the guards alone, and every list is refused for that reason: one that fits the two
guards, and one with two more. -/
theorem unread :
    (valueCons (Inp.env pinnedSum.input) pinnedSum.negQuery.body (.ofNat 1)).isEmpty = true ∧
    (valueSystem (Inp.env pinnedSum.input) pinnedSum.negQuery.body (.ofNat 1)).2.length = 2 ∧
    [[1, 1], twice].map (why? (Inp.env pinnedSum.input) pinnedSum.negQuery.body (.ofNat 1)) = [some .unread, some .unread] := by
  decide +kernel

/-- **What the refusal is for**: where the guards alone have a sum, the rows without an equation have it too, and it is about every value. `freeN`
says that already (the last reply below), so here it is refused. -/
theorem unread_guards :
    let s := valueSystem (Inp.env round3H.input) round3H.negQuery.body (.ofNat 5)
    sumOk s.2 (List.replicate s.1 0) [1, 1, 1] = true ∧
    why? (Inp.env round3H.input) round3H.negQuery.body (.ofNat 5) [1, 1, 1] = some .unread := by decide +kernel

/-! ## Beside the tables (M15.2) -/

/-- **The open request is closed**, by elimination or by a supplied list. Pairs find nothing, since three rows are needed. A supplied list that doesn't check leaves the
reply as it was, or the next proposer its turn. -/
theorem closed :
    let s := (pinned.reply (Request.value pinned.input (.ofNat 1)) runP).outcome.status
    let go Ps := (after Ps pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) s).multipliers?
    isOpen s = true ∧ go [pairProposer] = none ∧ go [supplied twice] = some twice ∧ go [supplied [1, 1, 2, 0]] = none ∧
      go [pairProposer, fmProposer] = some twice ∧ go [supplied [1, 1], fmProposer] = some twice := by
  decide +kernel

/-- **An answer stays**, with its tree or its member: `pinnedCap` at 5, where a sum exists as well, and `pinned` at 0. -/
theorem kept :
    let s := (pinnedCap.reply (Request.value pinnedCap.input (.ofNat 5)) runX).outcome.status
    let t := (pinned.reply (Request.value pinned.input (.ofNat 0)) runP).outcome.status
    why? (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 5) [1, 0, 0, 0, 1] = none ∧
    after [supplied [1, 0, 0, 0, 1]] pinnedCap.negTable (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 5) s = .kept s ∧
    after [supplied twice] pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) t = .kept t :=
  ⟨by decide +kernel, after_old (by decide +kernel), after_old (by decide +kernel)⟩

/-- **Without `valueClash` in the table nothing is tried**, though the list checks. -/
theorem off :
    let s := (pinnedOff.reply (Request.value pinnedOff.input (.ofNat 1)) runO).outcome.status
    isOpen s = true ∧ why? (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1) twice = none ∧
    after [supplied twice] pinnedOff.negTable (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1) s = .kept s :=
  ⟨by decide +kernel, by decide +kernel, after_off (by decide +kernel)⟩

/-- **A table that is exact can leave open what a sum refutes.** `chased` has no guard that is shared out, so the search of `valueClash`
counts as settled, and the reply is "no rule applies". That is right for its certificates of today and would be wrong with sums among them:
the decision of exactness has to change with the rule. -/
theorem chased_exact :
    (chased.reply (Request.value chased.input (.ofNat 1)) runCh).outcome.status = .noRule ∧
    valueTreeSettled (Inp.env chased.input) chased.negQuery.body (.ofNat 1) = true ∧
    noSum (Inp.env chased.input) chased.negQuery.body (.ofNat 1) = false ∧
    (find? (Inp.env chased.input) chased.negQuery.body (.ofNat 1) [pairProposer, fmProposer]).map (·.multipliers) = some [1, 1, 0, 1] := by
  decide +kernel

/-- **The library's search refutes that request already**, by a cycle among the guards and the equation. `valueTree?` gives it away: a tree
of a single leaf is left to other rules, and none of them reads the equation in a cycle. The sum is that cycle added up. -/
theorem chased_cycle :
    let s := valueSystem (Inp.env chased.input) chased.negQuery.body (.ofNat 1)
    (searchFrom s.1 s.2 matches .refuted [.cycle ..]) = true ∧
    valueTree? (Inp.env chased.input) chased.negQuery.body (.ofNat 1) = none := by decide +kernel

/-! ## The replies of the tables, unchanged -/

/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinned.reply (Request.value pinned.input (.ofNat 1)) runP
/--
info: has a result: 1, with a = 1, u = 0, v = 0 and w = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinned2.reply (Request.value pinned2.input (.ofNat 1)) run2
/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinnedBy.reply (Request.value (pinnedBy.input 1) (.ofNat 1)) runK
/--
info: has a result: 1, with a = 1, u = 0, v = 0 and w = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinnedBy.reply (Request.value (pinnedBy.input 2) (.ofNat 1)) runK
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(guard 1, private numbers at least 5, 0, 0, 0); witnessed at the canonical valuation of the input)
reason: the value fixes one private unknown, and with it guard 1 fails at a = 5, u = 0, v = 0 and w = 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinnedCap.reply (Request.value pinnedCap.input (.ofNat 5)) runX
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinnedOff.reply (Request.value pinnedOff.input (.ofNat 1)) runO
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show pinnedSum.reply (Request.value pinnedSum.input (.ofNat 1)) runS
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show chased.reply (Request.value chased.input (.ofNat 1)) runCh
/--
info: certified: no result at this input, by the rule freeN (tree free4(multipliers [1, 1, 1]); witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show round3H.reply (Request.value round3H.input (.ofNat 5)) run3H

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M15Sum.valueSumOk_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.valueSumOk_excl
/--
info: 'Cleap.Bridge.M15Sum.why?_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.why?_none
/--
info: 'Cleap.Bridge.M15Sum.valueCons_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.valueCons_rows
/--
info: 'Cleap.Bridge.M15Sum.noSum_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.noSum_exact
/--
info: 'Cleap.Bridge.M15Sum.after_old' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.after_old
/--
info: 'Cleap.Bridge.M15Sum.after_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M15Sum.after_kept

end Cleap.Bridge.M15Tests
