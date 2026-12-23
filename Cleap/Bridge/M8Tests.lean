import Cleap.Bridge.M8Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M7Tests

/-!
# Cleap.Bridge.M8Tests: "no result" through choices, differences, and a shared push (step M8)

doc/TASK-M8.md T1 to T6. The clients are the queries of `M8Client` and `M7Client`; the theorems are in
`ValRule`, `M8Diff` and `M8Split`.

* **T1, T2.** "No result" by one certificate for each side; mutant certificates, which are refused.
* **T3, T4.** Differences: a cycle in the words of the guards; no cycle of weight zero; chains and tails.
* **T5.** Mutants of the cycle's check, each of which accepts a certificate for a system with a solution.
* **T6.** A guard that pushes up two unknowns.
-/

open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.Alts
open Cleap.Bridge.LineMember
open Cleap.Bridge.Diff
open Cleap.Bridge.AnyWitness (outcomeWhy)
open Cleap.Bridge.M8Client
open Cleap.Bridge.M7Tests (Said said SaidAny ask)
open Cleap.Bridge.ValRule (ValCert LineCert guardsCert? linesGuards? linesOk)

namespace Cleap.Bridge.M8Tests

/-- What a reply about any result says, with the numbers that give it. -/
def saidAny {C R : Type} : AnyStatus C R (Val .nat) → SaidAny
  | .hasResult v (.generated (.sharedNumbers us)) => .has v.num? us
  | st => M7Tests.saidAny Val.num? st

/-! ## T1: "no result" for a query with choices -/

/-- **T1**: at `p = 3`, `q = 2` neither side has a result; at `p = 2`, `q = 3` the left has 2. One choice read
twice has none, at any input tried, though the mixed line would. A side whose result can't be read is refuted by
its guards alone. -/
theorem t1 :
    saidAny (sides.replyAny (Request.any (sides.input 3 2)) runD).outcome.status = .none ∧
    saidAny (sides.replyAny (Request.any (sides.input 2 3)) runD).outcome.status = .has (some 2) [2, 0] ∧
    (List.range 4).map (fun lo => saidAny (readTwice.replyAny (Request.any (readTwice.input lo)) runR).outcome.status) =
      List.replicate 4 .none ∧
    saidAny (unreadSide.replyAny (Request.any (unreadSide.input 3 2)) runU).outcome.status = .none ∧
    saidAny (sidesBare.replyAny (Request.any (sidesBare.input 3 2)) runN).outcome.status = .open_ := by
  decide +kernel

/-- The mixed line of `readTwice` that no path has: `a ≤ lo` with `lo + 1 ≤ a + 1` has the solution `a = lo`. -/
theorem t1_mixed : ∃ a : Nat, a ≤ 4 ∧ 4 + 1 ≤ a + 1 := ⟨4, by decide⟩

/-- The certificate: a clash on the left, a cycle on the right. -/
theorem t1_cert :
    linesGuards? (Inp.env (sides.input 3 2)) (lines sides.negQuery.body) =
      some [.guardsClash 2 [3, 0], .guardsCycle 1 [0, 1]] := by
  decide +kernel

/-- What it proves, in full (H1). -/
theorem t1_excl : ∀ v, Total v → ¬ Derives (Inp.env (sides.input 3 2)) sides.negQuery.body v :=
  ValRule.ValCert.noResult (v := .bot) (c := .alternatives [.guardsClash 2 [3, 0], .guardsCycle 1 [0, 1]]) rfl
    (by decide +kernel)

/-! ## T2: mutant certificates -/

/-- **T2**: a side left out, one too many, the two exchanged, or one given for both; and at `p = 2`, `q = 3`,
where the left side can be met, the same certificate and a cycle claimed for the left. All refused. -/
theorem t2 :
    let l : LineCert := .guardsClash 2 [3, 0]
    let r : LineCert := .guardsCycle 1 [0, 1]
    let ok (p q : Nat) (cs : List LineCert) :=
      (ValCert.alternatives cs).decide (Inp.env (sides.input p q)) sides.negQuery.body .bot
    ok 3 2 [l, r] = true ∧ [[], [l], [r], [l, r, r], [r, l], [l, l], [r, r]].map (ok 3 2) = List.replicate 7 false ∧
      [[l, r], [r, r], [.guardsClash 2 [2, 0], r]].map (ok 2 3) = List.replicate 3 false := by
  decide +kernel

/-- A certificate about one value never says "no result", though it checks at that value (D2). -/
theorem t2_scope :
    (ValCert.alternatives [.valueClash 2 [3, 0], .guardsCycle 1 [0, 1]]).scope = .valueExcluded ∧
    (ValCert.alternatives [.guardsClash 2 [3, 0], .guardsCycle 1 [0, 1]]).scope = .noResult := by
  decide

/-- **D2**: no certificate for all the sides exists where one has a result. -/
theorem t2_none (cs : List LineCert) (h : (ValCert.alternatives cs).scope = .noResult) :
    (ValCert.alternatives cs).decide (Inp.env (sides.input 2 3)) sides.negQuery.body .bot = false := by
  cases hd : (ValCert.alternatives cs).decide (Inp.env (sides.input 2 3)) sides.negQuery.body .bot with
  | false => rfl
  | true =>
    have hm : (source sides.negQuery.body (sides.input 2 3) (.ofNat 2)).isSome = true := by decide +kernel
    obtain ⟨m, -⟩ := Option.isSome_iff_exists.mp hm
    exact absurd m.reach.derives (ValRule.ValCert.noResult h hd _ (Total.ofNat 2))

/-! ## T3, T4: differences -/

/-- **T3**: `a ≤ b`, `b + 1 ≤ a` has no result, at each lower bound tried; `2a = 2b + 1` is no difference, so it
stays open. -/
theorem t3 :
    (List.range 4).map (fun lo => saidAny (M7Client.climb.replyAny (Request.any (M7Client.climb.input lo)) M7Client.runL).outcome.status) =
      List.replicate 4 .none ∧
    saidAny (M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) M7Client.runP).outcome.status = .open_ ∧
    outcomeWhy (M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) M7Client.runP).outcome = some .climbing := by
  decide +kernel

/-- **T4**: a cycle of weight zero has a result; a chain given in the wrong order has one up to its upper bound,
and beyond it none; a cycle with a tail has none. -/
theorem t4 :
    saidAny (level.replyAny (Request.any (level.input 2)) runL).outcome.status = .has (some 4) [2, 2] ∧
    saidAny (chain.replyAny (Request.any (chain.input 3 5)) runC).outcome.status = .has (some 3) [3, 3, 3, 3] ∧
    saidAny (chain.replyAny (Request.any (chain.input 5 3)) runC).outcome.status = .none ∧
    saidAny (tail.replyAny (Request.any tail.input) runT).outcome.status = .none := by
  decide +kernel

/-- The edges on the walk that the finder gives. -/
def found (g : List Edge) (n : Nat) : Option (List Edge) := (cycleOf? g n).map fun p => walkEdges g p.2

/-- **T4, the finder by itself**: a broken upper bound is a cycle through zero, all along the chain; the cycle
with a tail is found without the tail; a cycle of weight zero is none. -/
theorem t4_find :
    (found (guardEdges (Inp.env (chain.input 5 3)) chain.negQuery.body) 4).map (fun es => es.map (·.origin)) =
      some ([5, 1, 2, 3, 4].map .guard) ∧
    (found (guardEdges (Inp.env tail.input) tail.negQuery.body) 4).map (fun es => es.map (·.origin)) = some [.guard 3, .guard 4] ∧
    found (guardEdges (Inp.env (level.input 2)) level.negQuery.body) 2 = none := by
  decide +kernel

/-- A chain of zero weights in the wrong order needs a round for each vertex, and no more: where the brief's
example is still after four rounds, so is this. -/
theorem t4_rounds :
    let g : List Edge := [⟨.guard 1, 4, 3, 0⟩, ⟨.guard 2, 3, 2, 0⟩, ⟨.guard 3, 2, 1, 0⟩, ⟨.guard 4, 1, 0, 7⟩]
    (List.range 6).map (fun k => (broken? g (state g 4 k)).isSome) = [true, true, true, true, false, false] := by
  decide +kernel

/-! ## T5: the check of a cycle, and its mutants -/

/-- `a ≥ b`, `b ≥ a + 1`, `b ≥ 3`: the walk 0, 1 closes at `a` with weight one. -/
def sys : List Edge := [⟨.guard 1, 1, 2, 0⟩, ⟨.guard 2, 2, 1, 1⟩, ⟨.guard 3, 2, 0, 3⟩]

/-- `a ≥ b`, `b ≥ a`, `b ≥ 3`: solved by three and three. -/
def solved : List Edge := [⟨.guard 1, 1, 2, 0⟩, ⟨.guard 2, 2, 1, 0⟩, ⟨.guard 3, 2, 0, 3⟩]

theorem solved_has : ∀ e ∈ solved, e.holds fun x => if x = 0 then 0 else 3 := by
  intro e he
  simp only [solved, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp only [Edge.holds] <;> decide

/-- **T5**: the check refuses ends that don't join, a walk that doesn't close, a weight of zero, no edge at all, a
number that is no edge, and the walk of another system. -/
theorem t5 :
    cycleOk sys 1 [0, 1] = true ∧ cycleOk sys 2 [1, 0] = true ∧
    [(1, [0, 0]), (1, [1, 0]), (1, [0]), (1, [0, 2]), (1, []), (1, [0, 1, 7]), (0, [0, 1])].map
      (fun p => cycleOk sys p.1 p.2) = List.replicate 7 false ∧
    cycleOk solved 1 [0, 1] = false := by
  decide +kernel

/-- Mutant: the ends needn't join. -/
def okLoose (g : List Edge) (is : List Nat) : Bool := decide (0 < (walkEdges g is).foldl (fun s e => s + e.w) 0)

/-- Mutant: a weight of zero is enough. -/
def okZero (g : List Edge) (b : Nat) (is : List Nat) : Bool :=
  match walk? g b is with
  | some (a, w) => decide (a = b ∧ 0 ≤ w)
  | none => false

/-- **Each mutant accepts a certificate for a system with a solution**; so does the check itself, where the edges
come with the certificate and not from the guards. -/
theorem t5_mutants :
    okLoose solved [2] = true ∧ okZero solved 1 [0, 1] = true ∧
    [(1, [0, 1]), (1, [2]), (2, [2]), (2, [1, 0])].map (fun p => cycleOk solved p.1 p.2) = List.replicate 4 false := by
  decide +kernel

/-- A mutant's certificate about a query: the walk of `climb` is refused at `level`, whose guards can be met, and
a walk is of its own query's edges only. -/
theorem t5_other :
    (guardsCert? (Inp.env (M7Client.climb.input 0)) M7Client.climb.negQuery.body = some (.guardsCycle 1 [1, 2])) ∧
    (ValCert.guardsCycle 1 [1, 2]).decide (Inp.env (M7Client.climb.input 0)) M7Client.climb.negQuery.body .bot = true ∧
    (ValCert.guardsCycle 1 [1, 2]).decide (Inp.env (level.input 0)) level.negQuery.body .bot = false := by
  decide +kernel

/-! ## T6: a guard that pushes up two unknowns -/

/-- **T6**: `2 ≤ a + b` with both at most 1 has (1, 1), which raising one unknown by all that is lacking misses;
`5 ≤ a + b` alone has (5, 0); two such guards need a share each. Where every share fails there is no
result (since step M9, by a tree of cases). Where there are too many ways, and where three are pushed up, the reply is
open: neither is a refutation. -/
theorem t6 :
    saidAny (shared.replyAny (Request.any (shared.input 2 1)) runS).outcome.status = .has (some 2) [1, 1] ∧
    saidAny (M7Client.together.replyAny (Request.any (M7Client.together.input 5)) M7Client.runG).outcome.status = .has (some 5) [5, 0] ∧
    saidAny (sharedTwice.replyAny (Request.any (sharedTwice.input 3 2)) runS2).outcome.status =
      .has (some 3) [2, 2, 1] ∧
    saidAny (shared.replyAny (Request.any (shared.input 5 1)) runS).outcome.status = .none ∧
    outcomeWhy (shared.replyAny (Request.any (shared.input 100 90)) runS).outcome = 
      some (.shared (.tooWide 1 100 100 101 [0, 0]) 1) ∧
    outcomeWhy (threeUp.replyAny (Request.any (threeUp.input 1)) run3).outcome =
      some (.shared (.pushesMore 1 [0, 0, 0]) 1) := by
  decide +kernel

/-- **Every small input of `shared` is right**: a result exactly where `k ≤ 2h`, and it satisfies the guards; else
"no result" (since step M9). -/
theorem t6_all : ∀ k < 6, ∀ h < 4,
    (match saidAny (shared.replyAny (Request.any (shared.input k h)) runS).outcome.status with
      | .has (some v) [a, b] => decide (v = a + b ∧ k ≤ a + b ∧ a ≤ h ∧ b ≤ h)
      | .none => decide (2 * h < k)
      | _ => false) = true := by
  decide +kernel

/-! ## H2, H4 at a client -/

/-- Every guard of `chain` is a difference, at every input; so its search always ends with a cycle or a solution. -/
example (lo hi : Nat) :
    let s := LeastPoint.system (SumFibre.numIx (Inp.env (chain.input lo hi))) 0 chain.negQuery.body
    (∃ p, cycleOf? (edges s.1 s.2) s.1 = some p) ∨ LeastPoint.Sol s.2 (point (edges s.1 s.2) s.1) :=
  system_decides LeastPoint.system_length (List.all_eq_true.mp rfl)

/-! ## The replies as they are shown -/

/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 2, private numbers at least 3, 0), guardsClash(cycle of 2 differences)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 2 fails at private numbers 3, 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since the guards contradict one another: b ≥ a (guard 1), a ≥ b + 1 (guard 2); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sides.replyAny (Request.any (sides.input 3 2)) runD
/--
info: has a result: 2, with a = 2 and b = 0 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sides.replyAny (Request.any (sides.input 2 3)) runD
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 1, 0), valueClash(guard 1, private numbers at least 2, 1)); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 1 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 1 fails at a = 2 and b = 1 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sides.reply (Request.value (sides.input 3 2) (.ofNat 1)) runD
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sidesBare.replyAny (Request.any (sidesBare.input 3 2)) runN
/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 1, private numbers at least 5), guardsClash(guard 1, private numbers at least 4)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 1 fails at private numbers 5 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 1 fails at private numbers 4 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show readTwice.replyAny (Request.any (readTwice.input 4)) runR
/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 2, private numbers at least 3, 0), guardsClash(guard 2, private numbers at least 0, 3)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 2 fails at private numbers 3, 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 2 fails at private numbers 0, 3 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show unreadSide.replyAny (Request.any (unreadSide.input 3 2)) runU
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 2), a ≥ b + 1 (guard 3); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M7Client.climb.replyAny (Request.any (M7Client.climb.input 0)) M7Client.runL
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); witnessed at the canonical valuation of the input)
reason: the guards contradict one another: b ≥ a (guard 2), a ≥ b + 1 (guard 3); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M7Client.climb.reply (Request.value (M7Client.climb.input 0) (.ofNat 3)) M7Client.runL
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: still climbing after 200 steps towards numbers that satisfy the guards
beside the table: the rule parity, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M7Client.parity.replyAny (Request.any (M7Client.parity.input 0)) M7Client.runP
/--
info: has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show level.replyAny (Request.any (level.input 2)) runL
/--
info: has a result: 3, with a = 3, b = 3, c = 3 and d = 3 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show chain.replyAny (Request.any (chain.input 3 5)) runC
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 1, private numbers at least 5, 5, 5, 5); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show chain.replyAny (Request.any (chain.input 5 3)) runC
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: b ≥ a (guard 3), a ≥ b + 1 (guard 4); together b ≥ b + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show tail.replyAny (Request.any (tail.input)) runT
/--
info: has a result: 2, with a = 1 and b = 1 (a witness generated by raising the private unknowns until the guards hold, trying in turn the ways to share between two of them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shared.replyAny (Request.any (shared.input 2 1)) runS
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 7 nodes, 6 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 5 at a = 0 and b = 0, shared between two private unknowns in 6 ways, each refuted:
    guard 2 fails at a = 5 and b = 0 and above
    guard 2 fails at a = 4 and b = 1 and above
    guard 2 fails at a = 3 and b = 2 and above
    guard 2 fails at a = 2 and b = 3 and above
    guard 3 fails at a = 1 and b = 4 and above
    guard 3 fails at a = 0 and b = 5 and above
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shared.replyAny (Request.any (shared.input 5 1)) runS
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: guard 1 lacks 100 at a = 0 and b = 0; to share that between two private unknowns, the one tried first is raised by 0 to 100, which is 101 ways, and at most 64 are tried (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show shared.replyAny (Request.any (shared.input 100 90)) runS
/--
info: has a result: 3, with a = 2, b = 2 and c = 1 (a witness generated by raising the private unknowns until the guards hold, trying in turn the ways to share between two of them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sharedTwice.replyAny (Request.any (sharedTwice.input 3 2)) runS2
/--
info: has a result: 5, with a = 5 and b = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn the ways to share between two of them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M7Client.together.replyAny (Request.any (M7Client.together.input 5)) M7Client.runG
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at a = 0, b = 0 and c = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show threeUp.replyAny (Request.any (threeUp.input 1)) run3

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Diff.edge?_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms edge?_iff
/--
info: 'Cleap.Bridge.Diff.edges_hold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms edges_hold
/--
info: 'Cleap.Bridge.Diff.sol_of_edges' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sol_of_edges
/--
info: 'Cleap.Bridge.Diff.cycle_refutes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cycle_refutes
/--
info: 'Cleap.Bridge.Diff.cycleCheck_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cycleCheck_excl
/--
info: 'Cleap.Bridge.Diff.state_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms state_le
/--
info: 'Cleap.Bridge.Diff.diff_decides' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms diff_decides
/--
info: 'Cleap.Bridge.Diff.cycleOf?_isSome' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms cycleOf?_isSome
/--
info: 'Cleap.Bridge.Diff.system_decides' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms system_decides
/--
info: 'Cleap.Bridge.LeastPoint.share_cover' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.share_cover
/--
info: 'Cleap.Bridge.LeastPoint.search_found' does not depend on any axioms
-/
#guard_msgs in
#print axioms LeastPoint.search_found
/--
info: 'Cleap.Bridge.ValRule.ValCert.noResult' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValCert.noResult
/--
info: 'Cleap.Bridge.ValRule.ValRoot.abs_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValRoot.abs_sound
/--
info: 'Cleap.Bridge.ValRule.ValRoot.abs_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValRoot.abs_exact
/--
info: 'Cleap.Bridge.ValRule.libXVChecker_absent_inl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.libXVChecker_absent_inl

end Cleap.Bridge.M8Tests
