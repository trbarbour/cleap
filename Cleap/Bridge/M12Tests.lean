import Cleap.Bridge.M12Client
import Cleap.Bridge.M11Client

/-!
# Cleap.Bridge.M12Tests: the points that are left take turns, and shares within the bounds (step M12)

doc/TASK-M12.md T1, T2, T4 to T6. The clients are `crowded` of `M12Client` and `three` of `M11Client`; the theorems are in
`M12Trial` and `M9Cases`. T3 compares 50,000 generated systems outside the library (`doc/reports/REPORT-M12.md`).
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M11Client
open Cleap.Bridge.M12Client

namespace Cleap.Bridge.M12Tests

/-- `k ≤ a + b + c` with each at most `h`. -/
def share3 (k h : Int) : List Con := [⟨1, [-1, -1, -1], k⟩, ⟨2, [1, 0, 0], -h⟩, ⟨3, [0, 1, 0], -h⟩, ⟨4, [0, 0, 1], -h⟩]

/-- What step M11 says. -/
def before (n : Nat) (gs : List Con) : Shared := searchMore points trials trials n gs

/-! ## T1: shares within the bounds -/

/-- **T1**: 100 from three unknowns of at most 40, which step M11 leaves open, and 120, where only one share is left. With
caps of 33 it stays undecided: there is no share, and that is no "no". -/
theorem t1 :
    before 3 (share3 100 40) = .undecided (.pushesMore 1 [0, 0, 0]) 1 ∧
    searchFrom 3 (share3 100 40) = .found [20, 40, 40] ∧ searchFrom 3 (share3 120 40) = .found [40, 40, 40] ∧
    searchFrom 3 (share3 100 33) = .undecided (.pushesMore 1 [0, 0, 0]) 1 ∧
    Con.within (share3 100 33) ⟨1, [-1, -1, -1], 100⟩ [0, 0, 0] = [] := by
  decide +kernel

/-- The bound of an unknown: the least that guards with no other unknown give, rounded down, and never below zero. A guard
that raises it gives none. -/
theorem t1_cap :
    let gs : List Con := [⟨1, [2, 0], -9⟩, ⟨2, [1, 0], -6⟩, ⟨3, [1, 1], -2⟩, ⟨4, [0, -1], 3⟩]
    cap? gs 0 = some 4 ∧ cap? gs 1 = none ∧ cap? [⟨1, [1], 3⟩] 0 = some 0 := by
  decide +kernel

/-- **O4, at the point where the pass stands**: two of `a` are spent, so it may be raised by one more. An unknown without a
bound may be raised by all that is lacked. -/
theorem t1_raises :
    let c : Con := ⟨1, [-1, -2], 12⟩
    c.raises [c, ⟨2, [1, 0], -3⟩] [2, 0] = [((0, 1), 1), ((1, 2), 5)] ∧
    Con.within [c, ⟨2, [1, 0], -3⟩] c [2, 0] = [[2, 5], [3, 5]] := by
  decide +kernel

/-- The numbers tried between two ends: each once, all of them where they are few, both ends always. -/
theorem t1_places :
    [(5, 3, 3), (5, 3, 7), (5, 3, 8), (5, 0, 100), (2, 0, 9), (1, 4, 9)].map (fun p => places p.1 p.2.1 p.2.2) =
      [[3], [3, 7, 4, 5, 6], [3, 8, 4, 5, 6], [0, 100, 25, 50, 75], [0, 9], [4]] := by
  decide +kernel

/-! ## T2: a first case that takes all the turns -/

/-- `1 ≤ a + b`, `h ≤ c + d`, `h ≤ e + f`, `e + f + b ≤ h`: the guards of `crowded`, whose first two unknowns the finder numbers
the other way round. -/
def crowd (h : Int) : List Con :=
  [⟨1, [-1, -1, 0, 0, 0, 0], 1⟩, ⟨2, [0, 0, -1, -1, 0, 0], h⟩, ⟨3, [0, 0, 0, 0, -1, -1], h⟩, ⟨4, [0, 1, 0, 0, 1, 1], -h⟩]

/-- **T2**: found where each point that is left takes its turn. Not before, and not by the other new pass. -/
theorem t2 :
    before 6 (crowd 30) = .undecided .spent 58 ∧
    searchLast points trials trials trials 0 6 (crowd 30) = .found [1, 0, 0, 30, 0, 30] ∧
    searchLast points trials trials 0 trials 6 (crowd 30) = .undecided .spent 58 := by
  decide +kernel

/-- **T2, the points**: the case with the answer is the last of those left, and the first of them alone uses up the turns. -/
theorem t2_left :
    let xs := (leftOpen (crowd 30) Con.both points [List.replicate 6 0]).2
    xs.length = 58 ∧ xs.getLast? = some [1, 0, 0, 0, 0, 0] ∧
    trial (crowd 30) Con.both trials [xs] = none ∧ (trialEach points trials 6 (crowd 30)).isSome = true := by
  decide +kernel

/-- Everything that a queue gives, first to last. -/
def drain {α : Type} : Nat → List α → List α → List α
  | 0, _, _ => []
  | k + 1, q, b => match pop q b with
    | none => []
    | some (l, q, b) => l :: drain k q b

/-- **The queue** gives its front, then what was added, in the order in which it was added. -/
theorem t2_queue :
    drain 9 [1, 2] [5, 4, 3] = [1, 2, 3, 4, 5] ∧ drain 9 [] [2, 1] = [1, 2] ∧ drain 9 ([] : List Nat) [] = [] := by
  decide +kernel

/-! ## T5: coefficients above one -/

/-- `k ≤ 3a + 2b + 2c`, with `a ≤ 41`, `b ≤ 40` and `c ≤ 40`: at most 283. -/
def weighted (k : Int) : List Con := [⟨1, [-3, -2, -2], k⟩, ⟨2, [1, 0, 0], -41⟩, ⟨3, [0, 1, 0], -40⟩, ⟨4, [0, 0, 1], -40⟩]

/-- **T5**: the last share makes up 282 with one to spare, within its cap. One more than all of it is undecided. -/
theorem t5 :
    before 3 (weighted 282) = .undecided (.pushesMore 1 [0, 0, 0]) 1 ∧
    searchFrom 3 (weighted 282) = .found [41, 40, 40] ∧
    searchFrom 3 (weighted 284) = .undecided (.pushesMore 1 [0, 0, 0]) 1 ∧
    gain (pushed 0 [-3, -2, -2]) [41, 40, 40] = 283 := by
  decide +kernel

/-- **T5, a cap in the way of the last share**: `5a + 4b` has to make up 9 with `b` at most 1. -/
theorem t5_last :
    boundedShares [((0, 5), 3), ((1, 4), 1)] wide 9 = [[1, 1], [2, 0]] ∧
    boundedShares [((0, 5), 1), ((1, 4), 1)] wide 10 = [] := by
  decide +kernel

/-! ## T6: the mutant -/

/-- The mutant: the window of step M11, and of its points those within the caps. -/
def filtered (gs : List Con) (c : Con) (y : List Nat) : List (List Nat) :=
  (c.many y).filter fun x => (List.range x.length).all fun i => ((cap? gs i).map (decide <| at0 x i ≤ ·)).getD true

/-- **T6**: it gives nothing at T1's input, where the shares within the bounds are not empty. -/
theorem t6 :
    let gs := share3 100 40
    let c : Con := ⟨1, [-1, -1, -1], 100⟩
    filtered gs c [0, 0, 0] = [] ∧ trial gs (filtered gs) trials [[[0, 0, 0]]] = none ∧
    (Con.within gs c [0, 0, 0]).head? = some [20, 40, 40] ∧
    trial gs (Con.within gs) trials [[[0, 0, 0]]] = some [20, 40, 40] := by
  decide +kernel

/-! ## O3: a pass gives numbers or nothing -/

/-- **For every budget and system**: what is said to be refuted has no solution, and the search alone refutes it. -/
theorem o3_sound {k t m e b n : Nat} {gs : List Con} {ss : List Step} (h : searchLast k t m e b n gs = .refuted ss)
    (hn : ∀ c ∈ gs, c.cs.length = n) {y : List Nat} (hl : y.length = n) : ¬ Sol gs y := fun hy =>
  casesOk_sound (fun c hc => (hn c hc).trans hl.symm) hy (search_refuted (searchLast_refuted.mp h)) _ (.head _)
    (hl ▸ LE.zeros y)

/-- What a reply about any result says of the rules: whether it is a "no". -/
def isNo {C R V : Type} : AnyStatus C R V → Bool
  | .absent _ => true
  | _ => false

/-- **O5, through the callers**: with caps of 33 no rule has a certificate, and the reply is no "no". -/
theorem o5_callers :
    let i := three.input 100 33
    let ρ := Inp.env i
    let e := three.negQuery.body
    ((tree? ρ e).isNone && (Cleap.Bridge.ValRule.guardsCert? ρ e).isNone &&
      !isNo (three.replyAny (Request.any i) runT).outcome.status) = true := by
  decide +kernel

/-! ## T4: a requested value

The first value is answered by the points that take turns, the second by the shares within the bounds. -/

/-- **T4, which pass**: step M11 has no numbers for either value, and each pass has them for its own. -/
theorem t4 :
    let s := valueSystem (Inp.env (crowded.input 30)) crowded.negQuery.body (.ofNat 1)
    let u := valueSystem (Inp.env (three.input 100 40)) three.negQuery.body (.ofNat 80)
    (before s.1 s.2 matches .undecided ..) = true ∧ (trialEach points trials s.1 s.2).isSome = true ∧
    trialWithin points trials s.1 s.2 = none ∧
    (before u.1 u.2 matches .undecided ..) = true ∧ trialEach points trials u.1 u.2 = none ∧
    (trialWithin points trials u.1 u.2).isSome = true := by
  decide +kernel

/--
info: has a result: 1, with a = 0, b = 1, c = 30, d = 0, e = 30 and f = 0 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show crowded.reply (Request.value (crowded.input 30) (.ofNat 1)) runC
/--
info: has a result: 80, with a = 40, b = 40 and c = 20 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.reply (Request.value (three.input 100 40) (.ofNat 80)) runT

/-! ## The replies as they are shown -/

/--
info: has a result: 1, with a = 0, b = 1, c = 30, d = 0, e = 30 and f = 0 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show crowded.replyAny (Request.any (crowded.input 30)) runC
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at a = 0, b = 0 and c = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.replyAny (Request.any (three.input 100 33)) runT

/-! ### M12.3: what a sum of guards refutes

The search leaves 1,801 cases of `gap` open. The reply names the rule that isn't in the table, and the table with that rule
answers. -/

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: guardsClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: undecided: the first 100 ways to raise the private unknowns gave no answer (1801 cases left open)
beside the table: the rule freeN, which is not in the table, finds no result at this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show gap.replyAny (Request.any gap.input) runG
/--
info: certified: no result at this input, by the rule freeN (tree free4(multipliers [1, 1]); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show gapSum.replyAny (Request.any gapSum.input) runS

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.LeastPoint.boundedShares_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.boundedShares_ok
/--
info: 'Cleap.Bridge.LeastPoint.boundedShares_ne_nil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.boundedShares_ne_nil
/--
info: 'Cleap.Bridge.LeastPoint.trialWithin_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.trialWithin_found
/--
info: 'Cleap.Bridge.LeastPoint.searchLast_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchLast_found
/--
info: 'Cleap.Bridge.LeastPoint.searchLast_refuted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchLast_refuted
/--
info: 'Cleap.Bridge.LeastPoint.searchLast_of_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchLast_of_found
/--
info: 'Cleap.Bridge.LeastPoint.settled_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.settled_exact

end Cleap.Bridge.M12Tests
