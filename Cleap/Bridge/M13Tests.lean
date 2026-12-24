import Cleap.Bridge.M13Client
import Cleap.Bridge.M13Sum
import Cleap.Bridge.M12Client
import Cleap.Bridge.M11Client

/-!
# Cleap.Bridge.M13Tests: what the tables answer, and a sum inside one case (step M13)

doc/TASK-M13.md, the table of controls. The sets of generated systems are measured outside the library, by `scripts/m13`
(`doc/reports/REPORT-M13.md`).
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M13Client
open Cleap.Bridge.AbsCases (pairProposer fmProposer refutesN rowsOf)

namespace Cleap.Bridge.M13Tests

/-! ## The systems

The unknowns are in the order `a`, `b`, … . -/

/-- `1 ≤ a + b`, `a ≤ c`, `a + c ≤ 1`, `b ≤ d`, `b + d ≤ 1`. -/
def gsC : List Con :=
  [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [1, 0, -1, 0], 0⟩, ⟨3, [1, 0, 1, 0], -1⟩, ⟨4, [0, 1, 0, -1], 0⟩, ⟨5, [0, 1, 0, 1], -1⟩]

/-- `1 ≤ a + b`, `u + v + a ≤ w`, `w + a ≤ u + v + 1`, and the last two with `b`. -/
def gsH : List Con :=
  [⟨1, [-1, -1, 0, 0, 0], 1⟩, ⟨2, [1, 0, 1, 1, -1], 0⟩, ⟨3, [1, 0, -1, -1, 1], -1⟩, ⟨4, [0, 1, 1, 1, -1], 0⟩,
    ⟨5, [0, 1, -1, -1, 1], -1⟩]

/-- `a + b + 9 ≤ c`, `c + 9 ≤ d`, `d ≤ a + b`. -/
def gsR : List Con := [⟨1, [1, 1, -1, 0], 9⟩, ⟨2, [0, 0, 1, -1], 9⟩, ⟨3, [-1, -1, 0, 1], 0⟩]

/-- The two cases of the first guard: `b` at least one, then `a` at least one, each refuted by the two guards about it. -/
def tree : List Node := [.step (.split 0 false), .sum .start [0, 0, 0, 1, 1], .sum .start [0, 1, 1, 0, 0]]

/-! ## Root contradiction -/

/-- **A sum of three guards that pairs miss**: the check accepts it, that of `freeN` through the hint of `round3H` below. -/
theorem root_three :
    sumOk gsR [0, 0, 0, 0] [1, 1, 1] = true ∧
    sumAt? pairProposer gsR [0, 0, 0, 0] .start = none ∧
    sumAt? fmProposer gsR [0, 0, 0, 0] .start = some (.sum .start [1, 1, 1]) ∧
    (searchFrom 4 gsR matches .undecided ..) = true := by
  decide +kernel

/-! ## The branch prototype -/

/-- **No sum of the guards alone refutes these two**: one half for each unknown of the first, and for `a`, `b` and `w` of the
second, satisfies every guard. -/
theorem root_none (ls : List Int) :
    sumOk gsC [0, 0, 0, 0] ls = false ∧ sumOk gsH [0, 0, 0, 0, 0] ls = false :=
  ⟨no_sum_of_fraction (y := [1, 1, 1, 1]) (d := 2) (by decide) (by decide) rfl ls,
    no_sum_of_fraction (y := [1, 1, 0, 0, 1]) (d := 2) (by decide) (by decide) rfl ls⟩

/-- **The tree with a sum in each case refutes both.** -/
theorem branch_ok : refutesSum 4 gsC tree = true ∧ refutesSum 5 gsH tree = true := by decide +kernel

/-- **What the library's search does without it**: raising refutes each case of the first; the second is left open. -/
theorem branch_old :
    searchFrom 4 gsC = .refuted [.split 0 false, .climb, .climb] ∧
    searchFrom 5 gsH = .undecided .spent 101 := by
  decide +kernel

/-- **The finder**: with the proposer of pairs, where a sum is looked for before a case is shared out. Looking only at the cases
that are left open isn't enough: the budget is gone before there is one. -/
theorem branch_found :
    searchAfter pairProposer true points 5 gsH = .refuted tree ∧
    searchAfter pairProposer false points 5 gsH = .undecided .spent 101 := by
  decide +kernel

/-- **From the tree to the query**: `halves` has no result at all. -/
theorem halves_none : Cleap.Bridge.AbsRules.Excl (Inp.env halves.input) halves.negQuery.body := by
  have h : (let s := system (Cleap.Bridge.SumFibre.numIx (Inp.env halves.input)) 0 halves.negQuery.body
      (match searchAfter pairProposer true points s.1 s.2 with
        | .refuted ss => refutesSum s.1 s.2 ss
        | _ => false)) = true := by decide +kernel
  dsimp only at h
  split at h
  · exact sumTree_excl h
  · cases h

/-! ## Branch isolation -/

/-- **Without the last guard the case of `b` has a solution**, `(0, 1, 0, 1)`. The multipliers of the case of `a` prove nothing there,
nor at the root; the tree is refused, and so is one with that leaf in both cases. -/
theorem isolation :
    let gs := gsC.take 4
    let left : Node := .sum .start [0, 1, 1, 0]
    (∀ c ∈ gs, c.holds [0, 1, 0, 1] = true) ∧
    left.next gs [1, 0, 0, 0] = some [] ∧
    left.next gs [0, 1, 0, 0] = none ∧ left.next gs [0, 0, 0, 0] = none ∧
    refutesSum 4 gs [.step (.split 0 false), left, left] = false ∧
    refutesSum 4 gs [.step (.split 0 false), left] = false ∧ refutesSum 4 gs [left] = false ∧
    (searchFrom 4 gs matches .found _) = true := by
  decide +kernel

/-- With all five guards the two leaves can't be exchanged either. -/
theorem isolation_swapped :
    refutesSum 4 gsC [.step (.split 0 false), .sum .start [0, 1, 1, 0, 0], .sum .start [0, 0, 0, 1, 1]] = false := by
  decide +kernel

/-! ## Malformed evidence -/

/-- `2a + 1 ≤ b`, `2b ≤ c`, `c ≤ a + 1`: where `a` is at least one, the sum has the multipliers one, one, one. -/
def gsM : List Con := [⟨1, [2, -1, 0], 1⟩, ⟨2, [0, 2, -1], 0⟩, ⟨3, [-1, 0, 1], -1⟩]

/-- **What the check refuses**, at the point `(1, 0, 0)`: another essential multiplier, two rows exchanged with the multipliers left as
they were, a short list, a long one, a negative multiplier, and a constraint over fewer unknowns. -/
theorem malformed :
    let p := [1, 0, 0]
    sumOk gsM p [1, 1, 1] = true ∧
    sumOk gsM p [1, 1, 3] = false ∧ sumOk gsM p [0, 1, 1] = false ∧
    sumOk gsC [1, 0, 0, 0] [0, 1, 1, 0, 0] = true ∧
    sumOk (gsC.set 1 (gsC.getD 3 ⟨0, [], 0⟩) |>.set 3 (gsC.getD 1 ⟨0, [], 0⟩)) [1, 0, 0, 0] [0, 1, 1, 0, 0] = false ∧
    sumOk gsM p [1, 1] = false ∧ sumOk gsM p [1, 1, 1, 0] = false ∧
    sumOk [⟨1, [1], -5⟩, ⟨2, [0], 0⟩] [0] [-1, 0] = false ∧
    sumOk (⟨4, [0, 0], 0⟩ :: gsM) p [1, 1, 1, 1] = false := by
  decide +kernel

/-- The same negative multiplier would refute a system that has solutions, if it were allowed: `a ≤ 5` taken the other way round is
`5 ≤ a`, with `a ≤ 3` a contradiction. -/
theorem malformed_negative :
    let gs : List Con := [⟨1, [1], -5⟩, ⟨2, [1], -3⟩]
    (∀ c ∈ gs, c.holds [0] = true) ∧ sumOk gs [0] [-1, 1] = false ∧
    (let A := (-1) * 1 + 1 * 1; let K := (-1) * (-5) + 1 * (-3); decide ((0 : Int) ≤ A) && decide ((0 : Int) < K)) = true := by
  decide +kernel

/-- **A foreign bound can't be written down.** A certificate has a list of multipliers and says which of two points to read, and the
check computes both. Where the sum would hold at a point further up, it is refused at the case's own. -/
theorem malformed_bound :
    sumOk gsC [1, 0, 0, 0] [0, 1, 1, 0, 0] = true ∧
    (∀ b, (Node.sum b [0, 1, 1, 0, 0]).next (gsC.take 4) [0, 1, 0, 0] = none) := by
  refine ⟨by decide +kernel, fun b => ?_⟩
  cases b <;> decide +kernel

/-! ## Search stability

`searchAfter_old` says it for every system: an answer that there was is kept, with its numbers or its tree. -/

/-- **On systems of earlier steps**: with caps that leave one share, with weights, and with a requested value beside the guards. -/
theorem stable :
    let capped : List Con := [⟨1, [-1, -1, -1], 120⟩, ⟨2, [1, 0, 0], -40⟩, ⟨3, [0, 1, 0], -40⟩, ⟨4, [0, 0, 1], -40⟩]
    let weighted : List Con := [⟨1, [-3, -2, -2], 282⟩, ⟨2, [1, 0, 0], -41⟩, ⟨3, [0, 1, 0], -40⟩, ⟨4, [0, 0, 1], -40⟩]
    let value := valueSystem (Inp.env (M11Client.three.input 100 40)) M11Client.three.negQuery.body (.ofNat 80)
    [(3, capped), (3, weighted), value, (4, gsC)].map (fun s => searchAfter fmProposer true points s.1 s.2) =
      [(3, capped), (3, weighted), value, (4, gsC)].map (fun s => .ofShared (searchFrom s.1 s.2)) := by
  decide +kernel

/-- **A search that is cut says nothing**: with no budget the outcome is the library's own, with one point too few it is undecided,
and what is cut is counted. -/
theorem cut :
    searchAfter pairProposer true 0 5 gsH = .undecided .spent 101 ∧
    searchSum pairProposer true gsH 1 [[0, 0, 0, 0, 0]] = .undecided .spent 2 ∧
    searchSum pairProposer true gsH 2 [[0, 0, 0, 0, 0]] = .undecided .spent 1 ∧
    searchSum pairProposer true gsH 3 [[0, 0, 0, 0, 0]] = .refuted tree := by
  decide +kernel

/-- **A requested value** (`valueSumTree_excl`): the guards of `pinned` have solutions, and with the equation of the value 1 beside them
one sum refutes them. The tables leave that value open: `valueClash` reads the equation and knows no sum, `freeN` the reverse. -/
theorem value_excluded : ¬ Cleap.Source.Derives (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) :=
  valueSumTree_excl (ss := [.sum .start [1, 1, 0, 2]]) (by decide +kernel) (Cleap.Source.Total.ofNat 1)

/-! ## The replies of the tables -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash, freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show round3.replyAny (Request.any round3.input) run3
/--
info: certified: no result at this input, by the rule freeN (tree free4(multipliers [1, 1, 1]); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show round3H.replyAny (Request.any round3H.input) run3H
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 3 nodes, 2 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 1 at a = 0, b = 0, c = 0 and d = 0, shared between two private unknowns in 2 ways, each refuted:
    guard 3 fails at a = 1, b = 0, c = 1 and d = 0 and above
    guard 5 fails at a = 0, b = 1, c = 0 and d = 1 and above
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show control.replyAny (Request.any control.input) runC
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash, freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (101 cases left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show halves.replyAny (Request.any halves.input) runH
/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinned.reply (Request.value pinned.input (.ofNat 1)) runP
/--
info: has a result: 0, with a = 0, u = 0, v = 0 and w = 0 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show pinned.reply (Request.value pinned.input (.ofNat 0)) runP

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M13Sum.nodesOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M13Sum.nodesOk_sound
/--
info: 'Cleap.Bridge.M13Sum.sumTree_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M13Sum.sumTree_excl
/--
info: 'Cleap.Bridge.M13Sum.valueSumTree_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M13Sum.valueSumTree_excl
/--
info: 'Cleap.Bridge.M13Sum.searchAfter_refuted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M13Sum.searchAfter_refuted
/--
info: 'Cleap.Bridge.M13Sum.searchAfter_old' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M13Sum.searchAfter_old
/--
info: 'Cleap.Bridge.M13Sum.no_sum_of_fraction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M13Sum.no_sum_of_fraction

end Cleap.Bridge.M13Tests
