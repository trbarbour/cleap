import Cleap.Bridge.M9Client
import Cleap.Bridge.M11Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M8Client

/-!
# Cleap.Bridge.M9Tests: the splitter corrected, and "no result" by cases (step M9)

doc/TASK-M9.md T1 to T7. The clients are the queries of `M9Client`, `M7Client` and `M8Client`; the theorems are in
`M9Cases`, `M8Diff` and `ValRule`.

* **T1.** The search on systems as vectors, so that no other rule hides what it does.
* **T2.** Mutant trees, each refused; and why only the whole tree counts.
* **T3, T4, T5.** Through the public commands: a tree, a witness instead, and a search that ran out.
* **T6.** A requested value: its equation excludes that value and nothing else.
* **T7.** A rule that the table leaves out is named where it answers.
-/

open Cleap.Source (Val Total Derives Tm Env Ctx Ty)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AnyWitness (outcomeWhy outcomeAnyLeftOut leftOut? leftOut?_spec Why)
open Cleap.Bridge.M9Client
open Cleap.Bridge.ValRule (ValCert LineCert guardsCert?)

namespace Cleap.Bridge.M9Tests

/-- What a reply about a value says: a result with the private numbers that give it, no result, or nothing. -/
inductive Said where
  | is (unknowns : List Nat)
  | not
  | open_
  deriving DecidableEq, Repr

def said {C R : Type} : Status C R → Said
  | .hasResult _ us => .is us
  | .certified .. | .excluded | .excludedUnknown _ => .not
  | _ => .open_

/-- What a reply about any result says: a result with the numbers that give it, none, or nothing. -/
inductive SaidAny where
  | has (value : Option Nat) (unknowns : List Nat)
  | none
  | open_
  deriving DecidableEq, Repr

def saidAny {C R : Type} : AnyStatus C R (Val .nat) → SaidAny
  | .hasResult v (.generated (.sharedNumbers us)) | .hasResult v (.generated (.leastNumbers us)) => .has v.num? us
  | .hasResult v _ => .has v.num? []
  | .absent _ => .none
  | _ => .open_

/-- A request for a number. -/
def ask {Γ : Ctx} {body : Tm Γ .nat} (i : Inp Γ) (v : Nat) : Request body :=
  Request.make i (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v))

/-! ## T1: the search, on vectors (M9.1) -/

/-- `k ≤ i·a + j·b`. -/
def atLeast (k i j : Int) : List Con := [⟨1, [-i, -j], k⟩]

/-- The search alone, without the trial of step M10. -/
def alone (n : Nat) (gs : List Con) : Shared := search gs points [List.replicate n 0]

/-- **T1, the limit is on the number of ways**: 63 lacking in units has 64 ways, and an answer; 64 has 65, one more than
is tried. The three numbers are apart: at `130 ≤ 2a + 2b` the guard lacks 130, the first unknown is raised by at most
65, and that is 66 ways. -/
theorem t1_ways :
    searchFrom 2 (atLeast 63 1 1) = .found [0, 63] ∧
    alone 2 (atLeast 64 1 1) = .undecided (.tooWide 1 64 64 65 [0, 0]) 1 ∧
    alone 2 (atLeast 130 2 2) = .undecided (.tooWide 1 130 65 66 [0, 0]) 1 := by
  decide +kernel

/-- **T1, the place of a coefficient doesn't matter**: where the first unknown has too many ways and the second few
enough, the second is shared out. -/
theorem t1_order :
    searchFrom 2 (atLeast 130 2 3) = .found [0, 44] ∧ searchFrom 2 (atLeast 130 3 2) = .found [0, 65] ∧
    order? 130 2 3 = some true ∧ order? 130 3 2 = some false ∧ order? 130 2 2 = none := by
  decide +kernel

/-- The review's system: `1 ≤ a + b` and `100 ≤ c + 100a`, for `c`, `a`, `b`. By `a` there are two ways to share 100. -/
def review : List Con := [⟨1, [0, -1, -1], 1⟩, ⟨2, [-1, -100, 0], 100⟩]

/-- **A pending case still counts** (D3): `1 ≤ a + b`, `100 ≤ c + e` and `100a ≤ e`, for `c`, `e`, `a`, `b`. In the first
case `a = 0`, `c` and `e` have 101 ways; in the second `a = 1` pushes `e` up to 100. -/
def pending : List Con := [⟨1, [0, 0, -1, -1], 1⟩, ⟨2, [-1, -1, 0, 0], 100⟩, ⟨3, [0, -1, 100, 0], 0⟩]

theorem t1_pending :
    searchFrom 3 review = .found [0, 1, 1] ∧ searchFrom 4 pending = .found [0, 100, 1, 0] ∧
    search pending 1 [[0, 0, 0, 1]] = .undecided (.tooWide 2 100 100 101 [0, 0, 0, 1]) 1 := by
  decide +kernel

/-- Where the other case has no answer either, the first reason is kept and both are counted. -/
theorem t1_left :
    alone 4 [⟨1, [0, 0, -1, -1], 1⟩, ⟨2, [-1, -1, 0, 0], 100⟩] =
      .undecided (.tooWide 2 100 100 101 [0, 0, 0, 1]) 2 := by
  decide +kernel

/-! ## T2: mutant trees -/

/-- `5 ≤ a + b` with both at most 1. -/
def five : List Con := [⟨1, [-1, -1], 5⟩, ⟨2, [1, 0], -1⟩, ⟨3, [0, 1], -1⟩]

/-- `2 ≤ a + b` with both at most 1: solved by one and one. -/
def two : List Con := [⟨1, [-1, -1], 2⟩, ⟨2, [1, 0], -1⟩, ⟨3, [0, 1], -1⟩]

/-- `2 ≤ a + b`, `2 ≤ c + d`, `a + c ≤ 1`, `b + d ≤ 1`: in the middle case of the first guard the second is shared out. -/
def inner : List Con := [⟨1, [-1, -1, 0, 0], 2⟩, ⟨2, [0, 0, -1, -1], 2⟩, ⟨3, [1, 0, 1, 0], -1⟩, ⟨4, [0, 1, 0, 1], -1⟩]

/-- **T2**: the finder's tree checks. A case left out, one too many, or two exchanged, a guard that isn't there, one that
pushes up a single unknown, a split without its cases, and a leaf in place of the tree are refused. -/
theorem t2 :
    let c := Step.climb
    let s := Step.split
    refute? 2 five = some (s 0 false :: List.replicate 6 c) ∧
    refute? 4 inner = some [s 0 false, c, s 1 false, c, c, c, c] ∧
    refutes 2 five (s 0 true :: List.replicate 6 c) = true ∧
    [s 0 false :: List.replicate 5 c, s 0 false :: List.replicate 7 c, s 3 false :: List.replicate 6 c,
      s 1 false :: List.replicate 6 c, [s 0 false], [c], []].map (refutes 2 five) = List.replicate 7 false ∧
    [[s 0 false, s 1 false, c, c, c, c, c], [s 0 false, c, c, s 1 false, c, c, c],
      [s 0 false, c, c, c]].map (refutes 4 inner) = List.replicate 3 false := by
  decide +kernel

/-- **A leaf that doesn't clash**: at `2 ≤ a + b` the middle case is the solution. The tree without it has two leaves that
do clash, and is refused for the case it leaves out. -/
theorem t2_middle :
    let c := Step.climb
    refutes 2 two (.split 0 false :: [c, c, c]) = false ∧ refutes 2 two (.split 0 false :: [c, c]) = false ∧
    Step.climb.next two [0, 2] = some [] ∧ Step.climb.next two [2, 0] = some [] ∧
    Step.climb.next two [1, 1] = none ∧ searchFrom 2 two = .found [1, 1] := by
  decide +kernel

/-- **A cycle at a leaf**: in the case `(0, 5)` the bound `b ≥ 5` and guard 3, `b ≤ 1`, close a walk through zero with weight
4. It checks there and not at the root; with an edge that isn't there, with a walk that doesn't close, and in the case
`(5, 0)`, whose bound for `b` is zero, it is refused. The bounds are the check's, so a certificate can't give its own. -/
theorem t2_cycle :
    edgesAt five [0, 5] = [⟨.guard 2, 0, 1, -1⟩, ⟨.guard 3, 0, 2, -1⟩, ⟨.natural, 1, 0, 0⟩, ⟨.natural, 2, 0, 0⟩,
      ⟨.bound, 1, 0, 0⟩, ⟨.bound, 2, 0, 5⟩] ∧
    (Step.cycle 0 [1, 5]).next five [0, 5] = some [] ∧
    [Step.cycle 0 [1, 6], .cycle 0 [1], .cycle 0 [5, 1], .cycle 0 [0, 4]].map (·.next five [0, 5]) = List.replicate 4 none ∧
    (Step.cycle 0 [1, 5]).next five [5, 0] = none ∧ (Step.cycle 0 [1, 5]).next five [0, 0] = none ∧
    refutes 2 five (.split 0 false :: .cycle 0 [1, 5] :: List.replicate 5 .climb) = true ∧
    refutes 2 five (.split 0 false :: List.replicate 5 .climb ++ [.cycle 0 [1, 5]]) = false := by
  decide +kernel

/-- **Only the whole tree refutes, whatever it is** (D5): a system with a solution has no tree, of any size. -/
theorem t2_none (ss : List Step) : refutes 2 two ss = false := by
  cases h : refutes 2 two ss with
  | false => rfl
  | true =>
    have hs : Sol two [1, 1] := search_found (k := points) (xs := [[0, 0]]) (by decide +kernel)
    exact absurd hs (refutes_sound h rfl (by decide))

/-- Mutant: the check of a node that takes any number of cases. -/
def looseOk (gs : List Con) : List Step → List (List Nat) → Bool
  | s :: ss, x :: xs => match s.next gs x with
    | some ys => looseOk gs ss (ys ++ xs)
    | none => looseOk gs ss xs
  | _, _ => true

/-- It accepts a tree for the system that has a solution. -/
theorem t2_mutant : looseOk two (.split 0 false :: [.climb, .climb]) [[0, 0]] = true := by decide +kernel

/-! ## T3, T4, T5: through the public commands -/

/-- **T3, T4**: `5 ≤ a + b` with both at most 1 has no result, and with `b ≤ 4` it has one, with no tree. Two guards shared
out, one in the other's cases. A result that is odd where every solution is even. -/
theorem t3 :
    saidAny (part.replyAny (Request.any (part.input 5 1 1)) runP).outcome.status = .none ∧
    saidAny (part.replyAny (Request.any (part.input 5 1 4)) runP).outcome.status = .has (some 5) [1, 4] ∧
    guardsCert? (Inp.env (part.input 5 1 4)) part.negQuery.body = none ∧
    saidAny (nested.replyAny (Request.any (nested.input 2 1)) runN).outcome.status = .none ∧
    saidAny (nested.replyAny (Request.any (nested.input 2 2)) runN).outcome.status = .has (some 2) [2, 0, 0, 2] ∧
    saidAny (evens.replyAny (Request.any (evens.input 1)) runE).outcome.status = .none := by
  decide +kernel

/-- **T3, every small input**: a result exactly where `k ≤ g + h`, else none. Nothing is left open. -/
theorem t3_all : ∀ k < 6, ∀ g < 3, ∀ h < 3,
    (match saidAny (part.replyAny (Request.any (part.input k g h)) runP).outcome.status with
      | .has (some v) [a, b] => decide (v = a + b ∧ k ≤ a + b ∧ a ≤ g ∧ b ≤ h)
      | .none => decide (g + h < k)
      | _ => false) = true := by
  decide +kernel

/-- What the certificate proves, in full (acceptance 2). -/
theorem t3_excl : ∀ v, Total v → ¬ Derives (Inp.env (part.input 5 1 1)) part.negQuery.body v :=
  ValRule.ValCert.noResult (v := .bot) (c := .guardsTree (.split 0 false :: List.replicate 6 .climb)) rfl
    (by decide +kernel)

/-- **T5**: no result, but the search runs out, leaves a case still climbing (`c + c + a ≤ d + d` gives no
difference), or has too many ways: open each time, and the reply doesn't claim that its search was exact. -/
theorem t5 :
    outcomeWhy (nested.replyAny (Request.any (nested.input 13 12)) runN).outcome = some (.shared .spent 13) ∧
    searchFrom 4 [⟨1, [-1, -1, 0, 0], 1⟩, ⟨2, [1, 0, 2, -2], 0⟩, ⟨3, [0, 1, -2, 2], 0⟩] =
      .undecided (.climbing [0, 1, 0, 0]) 2 ∧
    outcomeWhy (part.replyAny (Request.any (part.input 64 1 1)) runP).outcome =
      some (.shared (.tooWide 1 64 64 65 [0, 0]) 1) ∧
    treeSettled (Inp.env (nested.input 13 12)) nested.negQuery.body = false ∧
    treeSettled (Inp.env (nested.input 2 1)) nested.negQuery.body = true := by
  decide +kernel

/-! ## T6: a requested value (M9.3) -/

/-- **T6**: a program that returns `a` under `a ≤ 1`. 2 is excluded, 0 and 1 are results. -/
theorem t6 :
    (List.range 4).map (fun v => said (upTo.reply (ask upTo.input v) runO).outcome.status) = [.is [0], .is [1], .not, .not] ∧
    saidAny (upTo.replyAny (Request.any upTo.input) runO).outcome.status ≠ .none := by
  decide +kernel

/-- **T6, with a guard shared out under the value**: `5 ≤ b + c`, both at most the result. Exactly the values below 3 are
excluded, and there is a result. -/
theorem t6_tree :
    (List.range 5).map (fun v => said (under.reply (ask (under.input 5 9) v) runU).outcome.status) =
      [.not, .not, .not, .is [3, 3, 2], .is [4, 4, 1]] ∧
    saidAny (under.replyAny (Request.any (under.input 5 9)) runU).outcome.status = .has (some 5) [5, 5, 0] := by
  decide +kernel

/-- **T6, on one side of a choice**: 2 is excluded where the other side gives 7, and not where it gives 2. -/
theorem t6_choice :
    said (underOr.reply (ask (underOr.input 5 7) 2) runA).outcome.status = .not ∧
    said (underOr.reply (ask (underOr.input 5 2) 2) runA).outcome.status ≠ .not ∧
    said (underOr.reply (ask (underOr.input 5 7) 3) runA).outcome.status ≠ .not := by
  decide +kernel

/-- **A tree with the value's equation is about that value, by its type** (D8), alone or for one side of a choice; as a tree
of the guards alone the same nodes are refused, and so are they for a value that is a result. -/
theorem t6_scope (ss : List Step) :
    (ValCert.valueTree ss).scope = .valueExcluded ∧ (ValCert.guardsTree ss).scope = .noResult ∧
    (ValCert.alternatives [.valueTree ss, .guardsClash 1 []]).scope = .valueExcluded :=
  ⟨rfl, rfl, rfl⟩

theorem t6_mutants :
    let ss : List Step := .split 0 false :: List.replicate 6 .climb
    let ok (v : Nat) (c : ValCert) := c.decide (Inp.env (under.input 5 9)) under.negQuery.body (.ofNat v)
    ok 2 (.valueTree ss) = true ∧ ok 3 (.valueTree ss) = false ∧ ok 2 (.guardsTree ss) = false ∧
    (ValCert.valueTree ss).decide (Inp.env (part.input 5 1 1)) part.negQuery.body (.ofNat 5) = false := by
  decide +kernel

/-! ## T7: a rule left out (M9.4) -/

open Cleap.Bridge.AbsCases (RootX) in
/-- **T7**: `2a + 1 = 2b + 2c` with a table that lacks `parity`: undecided, and the rule is named. With it in the table there is
nothing to name; nor where neither rule answers, nor above the budget. -/
theorem t7 :
    let e := M11Client.odd.negQuery.body
    let ρ := Inp.env M11Client.odd.input
    outcomeAnyLeftOut (M11Client.odd.replyAny (Request.any M11Client.odd.input) M11Client.runO).outcome =
      some .parity ∧
    leftOut? [] ρ e = some .parity ∧ leftOut? [.inl .parity] ρ e = none ∧
    outcomeAnyLeftOut (M8Client.threeUp.replyAny (Request.any (M8Client.threeUp.input 1)) M8Client.run3).outcome = none := by
  decide +kernel

/-! ## The replies as they are shown -/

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
#logic_neg_show part.replyAny (Request.any (part.input 5 1 1)) runP
/--
info: has a result: 5, with a = 1 and b = 4 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show part.replyAny (Request.any (part.input 5 1 4)) runP
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: no result: each way to share out what a guard lacks is refuted (tree of 7 nodes, 6 cases refuted); the rule guardsClash, which certifies this, is not in the table
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show partBare.replyAny (Request.any (partBare.input 5 1 1)) runB
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 7 nodes, 5 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 2 at a = 0, b = 0, c = 0 and d = 0, shared between two private unknowns in 3 ways, each refuted:
    guard 3 fails at a = 2, b = 0, c = 0 and d = 0 and above
    guard 2 lacks 2 at a = 1, b = 1, c = 0 and d = 0, shared between two private unknowns in 3 ways, each refuted:
      guard 3 fails at a = 1, b = 1, c = 2 and d = 0 and above
      guard 3 fails at a = 1, b = 1, c = 1 and d = 1 and above
      guard 4 fails at a = 1, b = 1, c = 0 and d = 2 and above
    guard 4 fails at a = 0, b = 2, c = 0 and d = 0 and above
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show nested.replyAny (Request.any (nested.input 2 1)) runN
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (13 cases left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show nested.replyAny (Request.any (nested.input 13 12)) runN
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 9 nodes, 8 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 13 at c = 0 and d = 0, shared between two private unknowns in 8 ways, each refuted:
    guard 1 fails at c = 7 and d = 0 and above
    guard 1 fails at c = 6 and d = 1 and above
    guard 1 fails at c = 5 and d = 2 and above
    guard 1 fails at c = 4 and d = 3 and above
    guard 1 fails at c = 3 and d = 4 and above
    guard 1 fails at c = 2 and d = 5 and above
    guard 1 fails at c = 1 and d = 6 and above
    guard 1 fails at c = 0 and d = 7 and above
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show evens.replyAny (Request.any (evens.input 6)) runE
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 3 nodes, 2 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 1 at a = 0, b = 0, c = 0 and d = 0, shared between two private unknowns in 2 ways, each refuted:
    from a = 1, b = 0, c = 0 and d = 0 on, the guards contradict one another: c ≥ d (guard 3 and the lower bounds), d ≥ c + 1 (guard 2 and the lower bounds); together c ≥ c + 1
    from a = 0, b = 1, c = 0 and d = 0 on, the guards contradict one another: d ≥ c (guard 2 and the lower bounds), c ≥ d + 1 (guard 3 and the lower bounds); together d ≥ d + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show chase.replyAny (Request.any chase.input) runC
/--
info: certified: this value is excluded, by the rule valueClash (tree valueClash(tree of 7 nodes, 6 cases refuted); witnessed at the canonical valuation of the input)
reason: with the value for the result, every case is refuted:
  guard 1 lacks 5 at a = 2, b = 0 and c = 0, shared between two private unknowns in 6 ways, each refuted:
    the value fails at a = 5, b = 5 and c = 0 and above
    the value fails at a = 4, b = 4 and c = 1 and above
    the value fails at a = 3, b = 3 and c = 2 and above
    the value fails at a = 3, b = 2 and c = 3 and above
    the value fails at a = 4, b = 1 and c = 4 and above
    the value fails at a = 5, b = 0 and c = 5 and above
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show under.reply (Request.value (under.input 5 9) (.ofNat 2)) runU
/--
info: has a result: 3, with a = 3, b = 3 and c = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show under.reply (Request.value (under.input 5 9) (.ofNat 3)) runU
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 2 of the private unknown fails guard 1: a ≤ 1 (2 ≤ 1) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show upTo.reply (Request.value upTo.input (.ofNat 2)) runO
/--
info: certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(tree of 7 nodes, 6 cases refuted), outsideImage); witnessed at the canonical valuation of the input)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): with the value's equation, each way to share out what a guard lacks is refuted (tree of 7 nodes, 6 cases refuted)
  alternative 2 (right): no preimage: the one result at this input is 7
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show underOr.reply (Request.value (underOr.input 5 7) (.ofNat 2)) runA
/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (101 cases left open)
beside the table: the rule parity, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show M11Client.odd.replyAny (Request.any M11Client.odd.input) M11Client.runO

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.LeastPoint.casesOk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.casesOk_sound
/--
info: 'Cleap.Bridge.LeastPoint.refutes_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.refutes_sound
/--
info: 'Cleap.Bridge.LeastPoint.search_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.search_found
/--
info: 'Cleap.Bridge.LeastPoint.search_refuted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.search_refuted
/--
info: 'Cleap.Bridge.LeastPoint.settled_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.settled_exact
/--
info: 'Cleap.Bridge.LeastPoint.treeCheck_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.treeCheck_excl
/--
info: 'Cleap.Bridge.LeastPoint.valueTreeCheck_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.valueTreeCheck_excl
/--
info: 'Cleap.Bridge.Diff.point_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.point_least
/--
info: 'Cleap.Bridge.ValRule.ValCert.excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValCert.excl
/--
info: 'Cleap.Bridge.ValRule.ValCert.noResult' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValRule.ValCert.noResult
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
/--
info: 'Cleap.Bridge.AnyWitness.leftOut?_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms AnyWitness.leftOut?_spec

end Cleap.Bridge.M9Tests
