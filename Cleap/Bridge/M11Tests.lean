import Cleap.Bridge.M11Client
import Cleap.Bridge.M10Client

/-!
# Cleap.Bridge.M11Tests: divided guards, bounds after rounds, and the trial for three (step M11)

doc/TASK-M11.md T1 to T5. The clients are the queries of `M11Client`, and `later` of `M10Client`; the theorems are in
`M11Edges` and `M9Cases`.

* **T1, T2.** What a guard gives when it is divided, and what a wrong rounding would do.
* **T3, T4.** Three unknowns pushed up: an answer that needs all three; and no answer, which stays open.
* **T5.** Bounds after rounds: what the check gives, and three things that a certificate can't have.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff (Edge Origin cycleOk ceilDiv factor divided? divided?_holds rounds roundsDone extra edges lowered)
open Cleap.Bridge.M10Client
open Cleap.Bridge.M11Client

namespace Cleap.Bridge.M11Tests

/-! ## T1: division -/

/-- The least `m` with `g * m ≥ c`: negative numbers, exact multiples and zero. -/
theorem t1_ceil : [(5, 2), (-5, 2), (4, 2), (-4, 2), (0, 3), (1, 3), (-1, 3)].map (fun p => ceilDiv p.1 p.2) =
    [3, -2, 2, -2, 0, 1, 0] := by
  decide +kernel

/-- **T1**: a constant that is no multiple, a negative one, an exact multiple; a coefficient zero; coefficients of both
signs. A factor of one, no factor, and a guard without unknowns give nothing. -/
theorem t1_divided :
    [⟨1, [2, -2], 5⟩, ⟨1, [2, -2], -5⟩, ⟨1, [4, -6], 8⟩, ⟨1, [3, 0, -3], 1⟩, ⟨1, [-6, -9], 10⟩].map divided? =
      [some ⟨1, [1, -1], 3⟩, some ⟨1, [1, -1], -2⟩, some ⟨1, [2, -3], 4⟩, some ⟨1, [1, 0, -1], 1⟩,
        some ⟨1, [-2, -3], 4⟩] ∧
    [⟨1, [1, -2], 5⟩, ⟨1, [2, 3], -5⟩, ⟨1, [0, 0], 5⟩, ⟨1, [], 5⟩].map divided? = [none, none, none, none] := by
  decide +kernel

/-- `2a + k ≤ 2b` with `b ≤ a + 2`. -/
def doubledBy (k : Int) : List Con := [⟨1, [2, -2], k⟩, ⟨2, [-1, 1], -2⟩]

/-- **T1**: no result at 5, and an answer at 4. The guard as it is written is no difference. -/
theorem t1_system :
    searchFrom 2 (doubledBy 5) = .refuted [.cycle 1 [0, 5]] ∧ searchFrom 2 (doubledBy 4) = .found [0, 2] ∧
    (edgesFirst (doubledBy 5) [0, 0]).map (·.origin) = [.guard 2, .natural, .natural, .bound, .bound] ∧
    extra (doubledBy 5) [0, 0] = [⟨.divided 1 2, 2, 1, 3⟩] := by
  decide +kernel

/-! ## T2: rounding the wrong way

The brief expects that the wrong rounding would refute a system that has an answer. Down, it doesn't: the divided guard is
then weaker than the guard, so one direction of the theorem fails and refutations are lost. What does refute such a system
is one more than the quotient, also for an exact multiple. -/

/-- A guard divided by its factor, with another rounding. -/
def dividedBy (r : Int → Int → Int) (c : Con) : Con := ⟨c.guard, c.cs.map (· / (factor c.cs : Int)), r c.k (factor c.cs)⟩

def down (c g : Int) : Int := c / g
def past (c g : Int) : Int := c / g + 1

/-- The right one is the division that the check uses. -/
theorem t2_right : dividedBy ceilDiv ⟨1, [2, -2], 5⟩ = ⟨1, [1, -1], 3⟩ ∧ divided? ⟨1, [2, -2], 5⟩ = some ⟨1, [1, -1], 3⟩ := by
  decide +kernel

/-- **T2, the theorem fails** for either: at `(0, 2)` the first holds and the guard doesn't; at the same point the second
fails and the guard holds. -/
theorem t2_law :
    ((dividedBy down ⟨1, [2, -2], 5⟩).holds [0, 2] = true ∧ Con.holds ⟨1, [2, -2], 5⟩ [0, 2] = false) ∧
    ((dividedBy past ⟨1, [2, -2], 4⟩).holds [0, 2] = false ∧ Con.holds ⟨1, [2, -2], 4⟩ [0, 2] = true) := by
  decide +kernel

/-- What the finder makes of a system whose first guard was divided so. -/
def withFirst (r : Int → Int → Int) : List Con → Shared
  | c :: cs => searchFrom 2 (dividedBy r c :: cs)
  | [] => .refuted []

/-- **T2, on systems**: rounded down, a system without an answer is given one; past the quotient, one that has an answer is
refuted. -/
theorem t2_systems :
    withFirst ceilDiv (doubledBy 5) = .refuted [.cycle 1 [1, 0]] ∧ withFirst ceilDiv (doubledBy 4) = .found [0, 2] ∧
    withFirst down (doubledBy 5) = .found [0, 2] ∧ withFirst past (doubledBy 4) = .refuted [.cycle 1 [1, 0]] := by
  decide +kernel

/-! ## T3: three pushed up -/

/-- `k ≤ a + b + c` with each at most `h`. -/
def share3 (k h : Int) : List Con := [⟨1, [-1, -1, -1], k⟩, ⟨2, [1, 0, 0], -h⟩, ⟨3, [0, 1, 0], -h⟩, ⟨4, [0, 0, 1], -h⟩]

/-- **T3**: an answer that needs one unknown raised, two, and all three. The last isn't among the raises of one or two. -/
theorem t3 :
    searchFrom 3 (share3 1 1) = .found [1, 0, 0] ∧ searchFrom 3 (share3 2 1) = .found [1, 1, 0] ∧
    searchFrom 3 (share3 3 1) = .found [1, 1, 1] ∧
    (sparse 3 [0, 0, 0] (pushed 0 [-1, -1, -1])).contains [1, 1, 1] = false ∧
    (covers 3 [0, 0, 0] (pushed 0 [-1, -1, -1])).contains [1, 1, 1] = true := by
  decide +kernel

/-- The vectors by growing total: every one once. -/
theorem t3_vectors :
    let vs := (List.range 35).foldl (fun l _ => nextVector (l.headD []) :: l) [[0, 0, 0]]
    vs.length = 36 ∧ vs.eraseDups.length = 36 ∧ vs.reverse.take 10 =
      [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0], [1, 1, 0], [0, 2, 0], [1, 0, 1], [0, 1, 1], [0, 0, 2]] ∧
    vs.reverse.drop 35 = [[5, 0, 0]] ∧ vs.all (·.sum ≤ 5) = true := by
  decide +kernel

/-- The least raises for `7 ≤ 2a + 3b + c`: each is enough, and none can be one less. They come by growing total. -/
theorem t3_least :
    let ps := pushed 0 [-2, -3, -1]
    let l := covers 7 [0, 0, 0] ps
    l.take 4 = [[2, 1, 0], [1, 2, 0], [0, 3, 0], [0, 2, 1]] ∧ l.length = 11 ∧
    l.all (fun x => 7 ≤ gain ps x && (List.range 3).all fun i => at0 x i = 0 || gain ps x - ([2, 3, 1].getD i 0) < 7) = true := by
  decide +kernel

/-! ## T4: no answer stays open -/

/-- **T4**: four from three unknowns of at most one. No budget of the trial makes it a "no", and none of either trial. -/
theorem t4 :
    [(0, 0), (0, 200), (200, 0), (200, 1), (200, 200), (1000, 1000)].map (fun b => searchMore points b.1 b.2 3 (share3 4 1)) =
      List.replicate 6 (.undecided (.pushesMore 1 [0, 0, 0]) 1) := by
  decide +kernel

/-- **T4, for every budget and system**: what is said to be refuted has no solution, and the search alone refutes it. -/
theorem t4_sound {k t m n : Nat} {gs : List Con} {ss : List Step} (h : searchMore k t m n gs = .refuted ss)
    (hn : ∀ c ∈ gs, c.cs.length = n) {y : List Nat} (hl : y.length = n) : ¬ Sol gs y := fun hy =>
  casesOk_sound (fun c hc => (hn c hc).trans hl.symm) hy (search_refuted (searchMore_refuted.mp h)) _ (.head _)
    (hl ▸ LE.zeros y)

/-- What a reply about any result says of the rules: whether it is a "no". -/
def isNo {C R V : Type} : AnyStatus C R V → Bool
  | .absent _ => true
  | _ => false

/-- **T4, through the callers**: at the input without an answer no rule has a certificate, for any result or for a value, and
the reply is no "no". So a negation above it has nothing to rest on. -/
theorem t4_callers :
    let i := three.input 4 1
    let ρ := Inp.env i
    let e := three.negQuery.body
    ((tree? ρ e).isNone && (Cleap.Bridge.ValRule.guardsCert? ρ e).isNone && (valueTree? ρ e (.ofNat 1)).isNone &&
      !isNo (three.replyAny (Request.any i) runT).outcome.status) = true := by
  decide +kernel

/-! ## T5: bounds after rounds -/

/-- `1 ≤ a₁ ≤ a₂ ≤ … ≤ aₘ`, `c + aₘ ≤ d`, `d ≤ c`: the bound on `aₘ` comes with round `m`. -/
def chain (m : Nat) : List Con :=
  let v (f : Nat → Int) := (List.range (m + 2)).map f
  ⟨1, v fun i => if i = 0 then -1 else 0, 1⟩ ::
    ((List.range (m - 1)).map fun j => ⟨j + 2, v fun i => if i = j then 1 else if i = j + 1 then -1 else 0, 0⟩) ++
    [⟨m + 1, v fun i => if i = m + 1 then -1 else if m ≤ i + 1 then 1 else 0, 0⟩,
      ⟨m + 2, v fun i => if i = m then -1 else if i = m + 1 then 1 else 0, 0⟩]

/-- Every walk of at most two edges from a vertex, with places up to one beyond the last edge. -/
def walks (n : Nat) : List (List Nat) :=
  (List.range (n + 1)).flatMap fun i => [i] :: (List.range (n + 1)).map fun j => [i, j]

/-- **T5, one round more than the check does**: with four the cycle is found. With five the bound comes too late: the
system is left open, and no walk checks. With the bounds of five rounds one would, but every edge has those of four. -/
theorem t5_limit :
    rounds (chain 5) roundsDone (List.replicate 7 0) = [1, 1, 1, 1, 0, 0, 0] ∧
    searchFrom 6 (chain 4) = .refuted [.cycle 5 [4, 22]] ∧
    searchFrom 7 (chain 5) = .undecided (.climbing (List.replicate 7 0)) 1 ∧
    (let g := edgesAt (chain 5) (List.replicate 7 0);
      g.length = 26 ∧ (walks g.length).all (fun w => !cycleOk g 6 w && !cycleOk g 7 w) = true) ∧
    (let g := edgesAt (chain 5) (rounds (chain 5) 1 (List.replicate 7 0));
      (walks g.length).any (cycleOk g 6) = true) := by
  decide +kernel

/-- **T5, a round reads only the vector before**: one round raises `a₁` and nothing else, in whatever order the guards
come. -/
theorem t5_round :
    rounds (chain 4) 1 (List.replicate 6 0) = [1, 0, 0, 0, 0, 0] ∧
    rounds (chain 4).reverse 1 (List.replicate 6 0) = [1, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- `1 ≤ a + b`, `a ≤ p`, `b ≤ q`, `c + p ≤ d`, `c + q ≤ d`, `d ≤ c`: in each case the other bound follows after a round. -/
def sidesLater : List Con :=
  [⟨1, [-1, -1, 0, 0, 0, 0], 1⟩, ⟨2, [1, 0, -1, 0, 0, 0], 0⟩, ⟨3, [0, 1, 0, -1, 0, 0], 0⟩, ⟨4, [0, 0, 1, 0, 1, -1], 0⟩,
    ⟨5, [0, 0, 0, 1, 1, -1], 0⟩, ⟨6, [0, 0, 0, 0, -1, 1], 0⟩]

/-- **T5, a bound of a sibling**: each case's cycle checks in that case, not in the other, and not before the split. -/
theorem t5_sibling :
    let byB := Step.cycle 5 [2, 26]
    let byA := Step.cycle 5 [2, 23]
    searchFrom 6 sidesLater = .refuted [.split 0 false, byB, byA] ∧
    [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]].map (fun x => (byA.next sidesLater x, byB.next sidesLater x)) =
      [(some [], none), (none, some []), (none, none)] ∧
    refutes 6 sidesLater [.split 0 false, byA, byB] = false ∧ refutes 6 sidesLater [.split 0 false, byB, byB] = false := by
  decide +kernel

/-- `a + c ≤ d`, `d ≤ c`, `d ≤ a`, solved by zeros. `c ≥ 1` would refute it, and would follow from itself. -/
def circular : List Con := [⟨1, [1, 1, -1], 0⟩, ⟨2, [0, -1, 1], 0⟩, ⟨3, [-1, 0, 1], 0⟩]

/-- **T5, an increase that would support itself**: no round raises anything from zero, and no walk checks. From `c ≥ 1`,
which nothing gives, one would. -/
theorem t5_circular :
    rounds circular roundsDone [0, 0, 0] = [0, 0, 0] ∧
    (let g := edgesAt circular [0, 0, 0];
      (walks g.length).all (fun w => (List.range 4).all (!cycleOk g · w)) = true) ∧
    (let g := edgesAt circular [0, 1, 0];
      (walks g.length).any (cycleOk g 3) = true) ∧
    searchFrom 3 circular = .found [0, 0, 0] := by
  decide +kernel

/-! ## The replies as they are shown -/

/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: a + 2 ≥ b (guard 2), b ≥ a + 3 (guard 1 divided by 2); together a ≥ a + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show doubled.replyAny (Request.any (doubled.input 5)) runD
/--
info: has a result: 2, with a = 0 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show doubled.replyAny (Request.any (doubled.input 4)) runD
/--
info: has a result: 2, with a = 1, b = 1 and c = 1 (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.replyAny (Request.any (three.input 3 1)) runT
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at a = 0, b = 0 and c = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.replyAny (Request.any (three.input 4 1)) runT
/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: guard 1 pushes up three or more private unknowns, and fails at a = 0, b = 0 and c = 0 (1 case left open)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.replyAny (Request.any (three.input 100 40)) runT
/--
info: has a result: 2, with a = 1, b = 1 and c = 1 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show three.reply (Request.value (three.input 3 1) (.ofNat 2)) runT
/--
info: certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: d ≥ c + 1 (guard 2 and the lower bounds after 4 rounds), c ≥ d (guard 3); together d ≥ d + 1
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show later.replyAny (Request.any (later.input 1)) runL
/--
info: has a result: 0, with a = 0, c = 0 and d = 0 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show later.replyAny (Request.any (later.input 0)) runL

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.Diff.le_mul_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.le_mul_iff
/--
info: 'Cleap.Bridge.Diff.divided?_holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.divided?_holds
/--
info: 'Cleap.Bridge.Diff.rounds_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.rounds_le
/--
info: 'Cleap.Bridge.Diff.extra_hold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.extra_hold
/--
info: 'Cleap.Bridge.Diff.cycleIn?_isSome' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Diff.cycleIn?_isSome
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
info: 'Cleap.Bridge.LeastPoint.searchMore_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchMore_found
/--
info: 'Cleap.Bridge.LeastPoint.searchMore_refuted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchMore_refuted
/--
info: 'Cleap.Bridge.LeastPoint.searchMore_of_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms LeastPoint.searchMore_of_found
/--
info: 'Cleap.Bridge.LeastPoint.settled_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LeastPoint.settled_exact

end Cleap.Bridge.M11Tests
