import Cleap.Bridge.REP2Follows
import Cleap.Tests.GeneratedTrace

/-!
# Cleap.Tests.REP2Follows: the command `#logic_follows` (step REP2, tests T1 to T5)

doc/TASK-REP2.md; `Cleap/Bridge/REP2Follows.lean`. First the two statements as a client would write them, then
the same by the command, and what follows from them: values, places, counts, exact node budgets. Then the
requests that fail, each with the place where it stopped. Labels are in `Cleap/Tests/REP2Labels.lean`,
registration and rollback in `Cleap/Bridge/E5Fixtures/Follows.lean`.
-/

namespace Cleap.Tests.REP2Follows

open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace
open KicsLean (Answer DecisionMap Flags ID Normalize Program Supply Valuation searchAt)

/-! ## The statement, by hand

Every level, the root supply, the normalizer that instance resolution finds, and the outputs by name. -/

/-- What the command is to prove for `gShared` and `p4`. -/
def SharedClaim : Prop :=
  ∀ n : Nat, @Follows (Prod.L _root_.Bool.L _root_.Bool.L) inferInstance Bits (Own.outputs Bits)
    (gShared.L n Supply.root) p4 n
/-- And for `gTwo` and `p5`. -/
def TwoClaim : Prop :=
  ∀ n : Nat, @Follows (Prod.L _root_.Bool.L _root_.Bool.L) inferInstance Bits (Own.outputs Bits)
    (gTwo.L n Supply.root) p5 n

/-- The outputs of the statement mean the pairs of bits, under every valuation. -/
example (σ : Valuation) (v : Bool × Bool) :
    KicsLean.Semantics.sem σ ((Own.outputs Bits).lit v) = .value v := Outputs.sem_pair_bits σ v
example (a : Ty) (σ : Valuation) (v : Val a) : KicsLean.Semantics.sem σ ((Own.outputs a).lit v) = .value v :=
  Own.outputs_sem σ a v

/-! ## T1: the two clients of step REP1 -/

/--
info: #logic_follows Cleap.Tests.TraceCount.gShared: Cleap.Tests.TraceCount.gShared.follows: at every level, `Cleap.Tests.TraceCount.gShared` follows the supplied term
  p4
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
-/
#guard_msgs in
#logic_follows gShared against p4 as follows

set_option cleap.messages.long true in
/--
info: #logic_follows Cleap.Tests.TraceCount.gTwo: Cleap.Tests.TraceCount.gTwo.follows: at every level, `Cleap.Tests.TraceCount.gTwo` follows the supplied term
  p5
Its choices are labelled [1, 2]. The term and its labels are taken as given: that they are those of the written program is not checked
proved by computation, from `Cleap.Trace.follows_of_eq`
added: [Cleap.Tests.TraceCount.gTwo.follows]
-/
#guard_msgs in
#logic_follows gTwo against p5 as follows

/-- **They are the statements written by hand.** -/
example : SharedClaim := gShared.follows
example : TwoClaim := gTwo.follows

section Counts

variable {n budget : Nat}

/-- Diagonal and mixed values, from the command's theorems. -/
theorem shared_counts (h : (searchAt gShared.L n budget).flags.budgetCut = false) :
    let vs := valuesOf (Own.outputs Bits) (searchAt gShared.L n budget).answers
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 0 ∧
      vs.count (true, false) = 0 ∧ (searchAt gShared.L n budget).answers.length = 2 :=
  have hf := gShared.follows n
  ⟨count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl,
    count_generated (d := 1) hf h rfl, length_generated (d := 1) hf h rfl⟩

theorem two_counts (h : (searchAt gTwo.L n budget).flags.budgetCut = false) :
    let vs := valuesOf (Own.outputs Bits) (searchAt gTwo.L n budget).answers
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 1 ∧
      vs.count (true, false) = 1 ∧ (searchAt gTwo.L n budget).answers.length = 4 :=
  have hf := gTwo.follows n
  ⟨count_generated (d := 2) hf h rfl, count_generated (d := 2) hf h rfl, count_generated (d := 2) hf h rfl,
    count_generated (d := 2) hf h rfl, length_generated (d := 2) hf h rfl⟩

/-- Every answer is finished, at any budget; the places are the source's. -/
example : ∀ x ∈ (searchAt gTwo.L n budget).answers, ((Own.outputs Bits).read x.value).isSome = true :=
  generated_ground (gTwo.follows n)
example {v : Bool × Bool} {x : Answer Pairs} (hx : Derives (Own.outputs Bits) (gTwo.L n Supply.root) v x) :
    (events p5 (altsOf x.map)).map eventView = (x.map.map (decisionView (placeOf p5))).reverse :=
  generated_places (gTwo.follows n) hx

end Counts

/-- What a search says at a node budget: the number of answers, and its flags. -/
def atBudget (P : Program Pairs) (n budget : Nat) : Nat × Flags :=
  ((searchAt P n budget).answers.length, (searchAt P n budget).flags)

/-- **The exact budgets**, one node for each probe, at every level. The shared tree is a root and two leaves:
two nodes don't suffice and three do. -/
theorem shared_exact (n : Nat) : atBudget gShared.L n 2 = (1, { Flags.none with budgetCut := true }) ∧
    atBudget gShared.L n 3 = (2, Flags.none) :=
  (show (atBudget gShared.L n 2 = _ ∧ atBudget gShared.L n 3 = _) =
    (atBudget gShared.L 0 2 = _ ∧ atBudget gShared.L 0 3 = _) from rfl).mpr (by decide +kernel)

/-- The independent tree has two nodes more between them, and four leaves: six don't suffice, seven do. -/
theorem two_exact (n : Nat) : atBudget gTwo.L n 6 = (3, { Flags.none with budgetCut := true }) ∧
    atBudget gTwo.L n 7 = (4, Flags.none) :=
  (show (atBudget gTwo.L n 6 = _ ∧ atBudget gTwo.L n 7 = _) =
    (atBudget gTwo.L 0 6 = _ ∧ atBudget gTwo.L 0 7 = _) from rfl).mpr (by decide +kernel)

/-! ## T2: one site that runs twice, numbering, and capture -/

/-- The terms of `gNested` and `gParam`, as in `Cleap/Tests/TraceCount.lean`. -/
def nestedT : Tm [] Bit := .choice 2 (coin 1) (.lit true)
def paramT : Tm [] Bits :=
  .letS (coin 1) (.letN (.pair (.choice 2 (.var .here) (.lit true)) (.var .here)) (.call .here))

#guard_msgs (drop info) in
#logic_follows gBoth against twice as follows
#guard_msgs (drop info) in
#logic_follows gNested against nestedT as follows
#guard_msgs (drop info) in
#logic_follows gParam against paramT as follows

/-- Two runs at one site, two sites, and one decision. The first two have the same traces. -/
example : (events twice [false, true]).map Event.site = [1, 1] ∧ (events p5 [false, true]).map Event.site = [1, 2] ∧
    (events p4 [true]).map Event.site = [1] ∧ traces twice 2 = traces p5 2 := ⟨rfl, rfl, rfl, rfl⟩

/--
error: #logic_follows: refuted: `Cleap.Tests.TraceCount.gBoth` doesn't follow the supplied term
  p5
The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
The walk through the two values stopped here: in the first field, the generated program has the choice ID.prog [0, 0] with arities [0, 0], and the translation of the term has the choice ID.prog [0] with arities [0, 0]
-/
#guard_msgs in
#logic_follows gBoth against p5 as wrong
#guard_msgs (drop error) in
#logic_follows gTwo against twice as wrong

/-! ## T3: a choice between pairs -/

@[logic] def gDiagonal : Bool × Bool := (false, false) <|> (true, true)
def diagonalT : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))

/-- The example B of step REP3. The claim is about the whole pair, and about no projection of it. -/
@[logic] def gOutside : Bool × Bool := (false, false) <|> (true, false)
def outsideT : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit false))

#guard_msgs (drop info) in
#logic_follows gDiagonal against diagonalT as follows
#guard_msgs (drop info) in
#logic_follows gOutside against outsideT as follows

/-- **The correlation is kept**: neither mixed pair is there, though each field has both values. -/
theorem diagonal_counts {n budget : Nat} (h : (searchAt gDiagonal.L n budget).flags.budgetCut = false) :
    let vs := valuesOf (Own.outputs Bits) (searchAt gDiagonal.L n budget).answers
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 0 ∧
      vs.count (true, false) = 0 ∧ (searchAt gDiagonal.L n budget).answers.length = 2 :=
  have hf := gDiagonal.follows n
  ⟨count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl,
    count_generated (d := 1) hf h rfl, length_generated (d := 1) hf h rfl⟩
example : (searchAt gDiagonal.L 2 10).flags = Flags.none := by decide +kernel

/-- Whether a probe fails. -/
def fails {α : Type} : KicsLean.Probe α → Bool
  | .fail => true
  | _ => false

/-- A decision that picks no alternative fails on both sides. -/
example : let D : DecisionMap := [(.prog [0], .ctor 2 0)]
    fails (Normalize.probe D (gDiagonal.L 0 Supply.root)) = true ∧
      fails (Normalize.probe D (target diagonalT 0)) = true := by decide +kernel

/-! ### Deeper choices, and a shared value used twice at each step -/

@[logic] def gDeep : Bool := (false <|> (true <|> false)) <|> (true <|> true)
def deepT : Tm [] Bit :=
  .choice 1 (.choice 2 (.lit false) (.choice 3 (.lit true) (.lit false))) (.choice 4 (.lit true) (.lit true))

@[logic] def gChain : Bool := let x := (false <|> true); let y := (x <|> x); let z := (y <|> y); z
def chainT : Tm [] Bit :=
  .letS (coin 1) (.letS (.choice 2 (.var .here) (.var .here)) (.letS (.choice 3 (.var .here) (.var .here))
    (.var .here)))

#guard_msgs (drop info) in
#logic_follows gDeep against deepT as follows
#guard_msgs (drop info) in
#logic_follows gChain against chainT as follows

/-- `z` and `y` each pick one of two equal values, so each bit comes four times. -/
theorem chain_count {n budget : Nat} (h : (searchAt gChain.L n budget).flags.budgetCut = false) :
    (valuesOf (Own.outputs Bit) (searchAt gChain.L n budget).answers).count true = 4 :=
  count_generated (d := 3) (gChain.follows n) h rfl

/-! ## T4: errors that make up for each other, and a choice that nothing reads -/

@[logic] def gWhole : (Bool × Bool) × (Bool × Bool) :=
  ((false <|> false, false <|> false), let x := (false <|> false); (x, x))

set_option linter.unusedVariables false in
@[logic] def gUnused : Bool := let x := (false <|> true); false

#guard_msgs (drop info) in
#logic_follows gWhole against whole as follows
#guard_msgs (drop info) in
#logic_follows gUnused against p3 as follows

/-- **Step C6's mutant with eight results**: the traces are the same list, and the command refutes it, where the
wrong sharing begins. -/
example : traces whole 3 = traces wholeM 3 := rfl
/--
error: #logic_follows: refuted: `Cleap.Tests.REP2Follows.gWhole` doesn't follow the supplied term
  wholeM
The kernel computes, at level 2, that after 1 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
The walk through the two values stopped here: in the first field, then the second field, the generated program has the choice ID.prog [1] with arities [0, 0], and the translation of the term has the choice ID.prog [0] with arities [0, 0]
-/
#guard_msgs in
#logic_follows gWhole against wholeM as wrong

/-- The unused choice: one answer, no decision. -/
theorem unused_count {n budget : Nat} (h : (searchAt gUnused.L n budget).flags.budgetCut = false) :
    (valuesOf (Own.outputs Bit) (searchAt gUnused.L n budget).answers).count false = 1 :=
  count_generated (d := 0) (gUnused.follows n) h rfl
example : (searchAt gUnused.L 0 1).flags = Flags.none := by decide +kernel

/-- The program of step REP1 with its places exchanged, under the name that the command reads. -/
def exchanged.L : Nat → Supply → Pairs := exchangedGen
#guard_msgs (drop error) in
#logic_follows exchanged against p5 as wrong

/-! ## T5: what is refused -/

/-! ### A crossed reading of the bits -/

/-- A writer and a reader that both exchange the bits. The round trip holds. -/
def crossed : Outputs _root_.Bool.L Bit where
  lit v := Outputs.bit.lit (!v)
  read x := (Outputs.bit.read x).map (!·)
  read_lit
    | false => rfl
    | true => rfl

/-- `true <|> false`, the bits of `coin` exchanged. -/
def crossedT : Tm [] Bit := .choice 1 (.lit true) (.lit false)
@[logic] def gCoin : Bool := false <|> true

/-- **With it the generated coin follows the wrong term**, by a proof that is as good as any. -/
theorem crossed_follows (n : Nat) : Follows crossed (gCoin.L n Supply.root) crossedT n := fun _ D _ =>
  InStep.choice_bits (D := D) (.prog [0]) fun
    | 0 => .value ⟨true, rfl, rfl⟩
    | 1 => .value ⟨false, rfl, rfl⟩
    | _ + 2 => .fail

/-- **The semantic check refuses it**: what it writes for `false` means `true`. -/
theorem crossed_sem : ¬ ∀ (σ : Valuation) (v : Bool), KicsLean.Semantics.sem σ (crossed.lit v) = .value v :=
  fun h => nomatch h (fun _ => .app 0 []) false

-- The command always uses `Own.outputs`, for which the check is a theorem, so it refutes the request.
#guard_msgs (drop error) in
#logic_follows gCoin against crossedT as wrong
#guard_msgs (drop info) in
#logic_follows gCoin against (coin 1) as follows

/-! ### Another normalizer, a wrong sharing, a `match` -/

section Competing
attribute [local instance high] Client.blind

/--
error: #logic_follows: not supported: the normalizer in scope for
  Prod.L Bool.L Bool.L
isn't the owners':
  Prod.L.instNormalize
-/
#guard_msgs in
#logic_follows gTwo against p5 as blind

end Competing

/--
error: #logic_follows: refuted: `Cleap.Tests.TraceCount.gShared` doesn't follow the supplied term
  p5
The kernel computes, at level 2, that after 1 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
The walk through the two values stopped here: in the second field, the generated program has the choice ID.prog [0] with arities [0, 0], and the translation of the term has the choice ID.prog [1] with arities [0, 0]
-/
#guard_msgs in
#logic_follows gShared against p5 as wrong

/-- What the message names, as a proof. -/
example : ¬ Follows (Own.outputs Bits) (gShared.L 2 Supply.root) p5 2 :=
  not_follows (o := Own.outputs Bits) (t := gShared.L 2 Supply.root) 1 (by decide +kernel)

/-- `gFst` is a `match` on two runs of `pick`. Against the coin that it amounts to, the numbers of the
decisions differ; against one named run they agree, and the `match` stops the proof. -/
def runT : Tm [] Bit := .letN (coin 1) (.call .here)
/--
error: #logic_follows: not supported: at the top, the generated program has `Cleap.Tests.TraceCount.gFst.M1.L`, which the generator wrote for a `match`
This refutes nothing: at level 2 no difference was found within 6 decisions
-/
#guard_msgs in
#logic_follows gFst against runT as follows
#guard_msgs (drop error) in
#logic_follows gFst against (coin 1) as wrong

/--
error: #logic_follows: not supported: the term has a projection or an `if`:
  ((coin 1).pair (coin 2)).fst
These are left to step REP3
-/
#guard_msgs in
#logic_follows gFst against (.fst (.pair (coin 1) (coin 2))) as follows

/-! ### Other shapes, with no difference to be found

`(coin, false)` against the choice of pairs: the whole pairs ask the same, so nothing is refuted, and there is
no proof by this route. -/

@[logic] def gInside : Bool × Bool := (false <|> true, false)
/--
error: #logic_follows: no proof found: at the top, the generated program has a pair, and the translation of the term has the choice ID.prog [0] with arities [0, 0]
This refutes nothing: at level 2 no difference was found within 6 decisions
-/
#guard_msgs in
#logic_follows gInside against outsideT as follows

/-! ### Requests that aren't well formed -/

/-- error: #logic_follows: not supported: `Cleap.Tests.TraceCount.param` takes arguments; only a closed query is compared with a closed term -/
#guard_msgs in
#logic_follows param against p5 as wrong

/--
error: #logic_follows: not supported: `Cleap.Tests.TraceCount.gNested` has results of type
  Bool.L
and the term is of type
  Ty.bit.pair Ty.bit
-/
#guard_msgs in
#logic_follows gNested against p5 as wrong

/-- error: #logic_follows: `Cleap.Tests.TraceCount.gTwo.follows` already exists; the generator does not overwrite or reuse it -/
#guard_msgs in
#logic_follows gTwo against p5 as follows

/-- The word `against` stays free for clients. -/
example (against : Nat) : against = against := rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.TraceCount.gTwo.follows' does not depend on any axioms -/
#guard_msgs in #print axioms gTwo.follows
/-- info: 'Cleap.Tests.REP2Follows.diagonal_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diagonal_counts

end Cleap.Tests.REP2Follows
