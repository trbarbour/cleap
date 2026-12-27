import Cleap.Bridge.M10Client
import Cleap.Bridge.M9Client

/-!
# Cleap.Bridge.M10Tests: edges weakened by known bounds, and the trial (step M10)

doc/TASK-M10.md T1 to T6. The clients are the queries of `M10Client` and `M9Client`; the theorems are in `M10Edges` and
`M9Cases`.

* **T1, T3.** The table of the brief, on vectors and through the public commands.
* **T2, T6.** What the checker gives an edge for, and with which weight.
* **T4, T5.** With any budgets a refutation is the search's own, and an open search is never a "no".
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff (Edge Origin cycleOk lowered loweredOf cycleOf?)
open Cleap.Bridge.M9Client
open Cleap.Bridge.M10Client
open Cleap.Bridge.ValRule (ValCert)

namespace Cleap.Bridge.M10Tests

/-! ## T1 and T3: the table of the brief, on vectors -/

/-- `k ≤ a + b` with `a ≤ g` and `b ≤ h`. -/
def share2 (k g h : Int) : List Con := [⟨1, [-1, -1], k⟩, ⟨2, [1, 0], -g⟩, ⟨3, [0, 1], -h⟩]

/-- `1 ≤ a + b`, `c + a ≤ d`, `d + b ≤ c`. -/
def chasing : List Con := [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [1, 0, 1, -1], 0⟩, ⟨3, [0, 1, -1, 1], 0⟩]

/-- `c + a + 1 ≤ d`, `d ≤ c`. -/
def growing : List Con := [⟨1, [1, 1, -1], 1⟩, ⟨2, [0, -1, 1], 0⟩]

theorem t1_edges :
    searchFrom 4 chasing = .refuted [.split 0 false, .cycle 4 [10, 13], .cycle 3 [13, 10]] ∧
    searchFrom 3 growing = .refuted [.cycle 3 [9, 0]] := by
  decide +kernel

theorem t1_trial :
    searchFrom 2 [⟨1, [-1, -1], 64⟩] = .found [0, 64] ∧ searchFrom 2 [⟨1, [-1, -1], 100⟩] = .found [0, 100] ∧
    searchFrom 2 (share2 100 10 1000) = .found [0, 100] ∧ searchFrom 2 (share2 100 1000 10) = .found [100, 0] ∧
    searchFrom 2 (share2 100 60 60) = .found [40, 60] := by
  decide +kernel

/-- **T3**: eleven witnesses between two ways that are tried; one witness, `(50, 50)`, beside one that is tried; and no
witness. The trial of this step leaves each undecided for the number of ways, and nothing is refuted. The first two are
found by the shares within the bounds (step M12). -/
theorem t3 :
    searchWith points trials 2 (share2 1000 505 505) = .undecided (.tooWide 1 1000 1000 1001 [0, 0]) 1 ∧
    searchWith points trials 2 (share2 100 50 50) = .undecided (.tooWide 1 100 100 101 [0, 0]) 1 ∧
    searchFrom 2 (share2 1000 505 505) = .found [495, 505] ∧ searchFrom 2 (share2 100 50 50) = .found [50, 50] ∧
    searchFrom 2 (share2 100 10 10) = .undecided (.tooWide 1 100 100 101 [0, 0]) 1 ∧
    Sol (share2 100 50 50) [50, 50] := by
  unfold Sol; decide +kernel

/-- **D4**: at most 64 ways, each once, each one of the ways there are, with both ends. -/
theorem t1_tries :
    [0, 1, 64, 65, 66, 85, 86, 101, 1001, 100000].all (fun n =>
      let l := tries n
      l.length == min n wide && l.eraseDups.length == l.length && l.all (· < n) &&
        (n == 0 || l.contains 0 && l.contains (n - 1))) = true := by
  decide +kernel

/-- A coefficient that gives fewer ways is the one used: `1000 ≤ 2a + 9b` is shared out by `b`. -/
theorem t1_fewer :
    (Con.tries ⟨1, [-2, -9], 1000⟩ [0, 0]).take 3 = [[500, 0], [0, 112], [406, 21]] := by
  decide +kernel

/-- **D6**: the trial and the cases that are still open take turns. The first guard leaves two cases; in each the second
has too many ways. The answer is in the second case, by the last way. It is found at the fifth turn, long before the ways of
the first case are through. -/
theorem t1_turns :
    let gs : List Con := [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [0, 0, -1, -1], 100⟩, ⟨3, [0, 100, 1, 0], -100⟩, ⟨4, [0, 0, 0, 1], 0⟩]
    searchWith points 4 4 gs = .undecided (.tooWide 2 100 100 101 [0, 1, 0, 0]) 2 ∧
    searchWith points 5 4 gs = .found [1, 0, 100, 0] := by
  decide +kernel

/-! ## T2 and T6: the edges that the checker gives -/

/-- **T2, a guard with two negative coefficients and one with `-2`** have no edge. One that is a difference has its own
only. -/
theorem t2_none :
    loweredOf [1, 2, 3, 4] ⟨1, [1, 0, -1, -1], 5⟩ = [] ∧ loweredOf [1, 2, 3] ⟨1, [1, 1, -2], 5⟩ = [] ∧
    loweredOf [1, 2] ⟨1, [1, -1], 5⟩ = [] := by
  decide +kernel

/-- **T2, an unknown with coefficient zero** is at no end: `c + a + 1 ≤ d` for `a`, `z`, `c`, `d`, with `z` at 7. -/
theorem t2_zero :
    (loweredOf [0, 7, 0, 0] ⟨1, [1, 0, 1, -1], 1⟩).map (fun e => (e.dst, e.src, e.w)) = [(4, 0, 1), (4, 1, 1), (4, 3, 1)] := by
  decide +kernel

/-- `1 ≤ a + b`, `c + a ≤ d`, `c + b ≤ d`, `d ≤ c`: each case closes its cycle by a guard of its own. -/
def sides : List Con := [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [1, 0, 1, -1], 0⟩, ⟨3, [0, 1, 1, -1], 0⟩, ⟨4, [0, 0, -1, 1], 0⟩]

/-- **T2, the bounds of a sibling**: each case's cycle checks in that case, not in the other, and not before the split. The
tree with the two exchanged is refused, and so is the one that uses one of them twice. -/
theorem t2_sibling :
    let byA := Step.cycle 4 [11, 0]
    let byB := Step.cycle 4 [14, 0]
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0]].map (fun x => (byA.next sides x, byB.next sides x)) =
      [(some [], none), (none, some []), (none, none)] ∧
    refutes 4 sides [.split 0 false, byB, byA] = true ∧ refutes 4 sides [.split 0 false, byA, byB] = false ∧
    refutes 4 sides [.split 0 false, byB, byB] = false := by
  decide +kernel

/-- `a + c ≤ d`, `d ≤ c`, `d ≤ a`, solved by zeros. With `c ≥ 1` the first and the last contradict each other; but that
bound rests on the first guard. -/
def circular : List Con := [⟨1, [1, 1, -1], 0⟩, ⟨2, [0, -1, 1], 0⟩, ⟨3, [-1, 0, 1], 0⟩]

/-- **T2, a bound that rests on the edge itself**: the walk that would check with `c ≥ 1` doesn't, since a certificate
can't say so, and the edge has the weight of the bounds that the case began with. -/
theorem t2_circular :
    let walk := (List.range 14).flatMap fun i => (List.range 14).map fun j => [i, j]
    walk.any (cycleOk (edgesAt circular [0, 1, 0]) 3) = true ∧ walk.all (!cycleOk (edgesAt circular [0, 0, 0]) 3 ·) = true ∧
    searchFrom 3 circular = .found [0, 0, 0] := by
  decide +kernel

/-- **T6**: `3a + b ≤ c` where `a ≥ 2`. From `b` the edge has all that `a` gives, 6; from `a` it has the 4 that the other
two of its three terms give; and `c` is at least 6. -/
theorem t6 :
    (loweredOf [2, 0, 0] ⟨1, [3, 1, -1], 0⟩).map (fun e => (e.dst, e.src, e.w)) = [(3, 0, 6), (3, 1, 4), (3, 2, 6)] := by
  decide +kernel

/-! ## T4 and T5: the trial never says "no" -/

/-- `5 ≤ a + b` with both at most 1. -/
def five : List Con := share2 5 1 1

/-- **T4**: what is refuted without the trial is refuted with it, by the same tree, whatever the trial's budget; with too
few points for the tree it is open, whatever the trial's budget. -/
theorem t4 :
    [0, 1, 200].map (searchWith points · 2 five) = List.replicate 3 (.refuted (.split 0 false :: List.replicate 6 .climb)) ∧
    [0, 1, 200].map (searchWith 7 · 2 five) = List.replicate 3 (.refuted (.split 0 false :: List.replicate 6 .climb)) ∧
    [0, 1, 200].map (searchWith 6 · 2 five) = List.replicate 3 (.undecided .spent 1) := by
  decide +kernel

/-- **T5, whichever budget runs out**: what is said to be refuted has no solution. -/
theorem t5_sound {k t n : Nat} {gs : List Con} {ss : List Step} (h : searchWith k t n gs = .refuted ss)
    (hn : ∀ c ∈ gs, c.cs.length = n) {y : List Nat} (hl : y.length = n) : ¬ Sol gs y := fun hy =>
  casesOk_sound (fun c hc => (hn c hc).trans hl.symm) hy (search_refuted (searchWith_refuted.mp h)) _ (.head _)
    (hl ▸ LE.zeros y)

/-- **T5, an open search** gives no tree, and doesn't count as exact. Every caller asks `settled` before it says that no
certificate exists. -/
theorem t5_open {n : Nat} {gs : List Con} {w : Open} {l : Nat} (h : searchFrom n gs = .undecided w l)
    (hs : shares gs = true) : refute? n gs = none ∧ settled n gs = false := by
  unfold refute? settled
  rw [h, hs, ite_eq_left rfl]
  refine ⟨?_, rfl⟩
  split
  · rename_i hq; cases h.symm.trans (searchLast_refuted.mpr hq)
  · rfl

/-- What a reply about any result, and one about a value, says of the rules: whether it is a "no". -/
def isNo {C R V : Type} : AnyStatus C R V → Bool
  | .absent _ => true
  | _ => false

/-- **T5, through the callers**: at the two inputs that stay open no rule has a certificate, the library's search doesn't
count as exact for the rule `guardsClash`, and the reply is no "no". -/
theorem t5_callers :
    [part.input 1000 499 499, part.input 100 10 10].all (fun i =>
      let ρ := Inp.env i
      let e := part.negQuery.body
      (tree? ρ e).isNone && !treeSettled ρ e && !Cleap.Bridge.ValRule.ValRoot.absExact ρ e .guardsClash &&
        (Cleap.Bridge.ValRule.guardsCert? ρ e).isNone &&
        !isNo (part.replyAny (Request.any i) runP).outcome.status) = true := by
  decide +kernel

/-! ## The replies as they are shown -/

/--
info: has a result: 64, with a = 64 and b = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 64 100 100)) runP
/--
info: has a result: 100, with a = 0 and b = 100 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 100 10 200)) runP
/--
info: has a result: 100, with a = 100 and b = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 100 200 10)) runP
/--
info: has a result: 100, with a = 60 and b = 40 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 100 60 60)) runP
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: guard 1 lacks 1000 at a = 0 and b = 0; to share that between two private unknowns, the one tried first is raised by 0 to 1000, which is 1001 ways, and at most 64 are tried (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 1000 499 499)) runP
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: guard 1 lacks 100 at a = 0 and b = 0; to share that between two private unknowns, the one tried first is raised by 0 to 100, which is 101 ways, and at most 64 are tried (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 100 10 10)) runP
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: d ≥ c + 1 (guard 1 and the lower bounds), c ≥ d (guard 2); together d ≥ d + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show grow.replyAny (Request.any grow.input) runG
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: d ≥ c + 1 (guard 2 and the lower bounds after 4 rounds), c ≥ d (guard 3); together d ≥ d + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show later.replyAny (Request.any (later.input 1)) runL
/--
info: has a result: 60, with a = 60, b = 60 and c = 40 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show under.reply (Request.value (under.input 100 200) (.ofNat 60)) runU
/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show under.reply (Request.value (under.input 100 200) (.ofNat 49)) runU

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Diff.low?_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.low?_spec
/--
info: 'Cleap.Bridge.Diff.lowered_hold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.lowered_hold
/--
info: 'Cleap.Bridge.Diff.cycleCheck_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.cycleCheck_excl
/--
info: 'Cleap.Bridge.LeastPoint.casesOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.casesOk_sound
/--
info: 'Cleap.Bridge.LeastPoint.trial_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.trial_found
/--
info: 'Cleap.Bridge.LeastPoint.searchWith_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchWith_found
/--
info: 'Cleap.Bridge.LeastPoint.searchWith_refuted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchWith_refuted
/--
info: 'Cleap.Bridge.LeastPoint.settled_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.settled_exact
/--
info: 'Cleap.Bridge.ValRule.ValRoot.find_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValRoot.find_exact
/--
info: 'Cleap.Bridge.ValRule.ValRoot.abs_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValRoot.abs_exact

end Cleap.Bridge.M10Tests
