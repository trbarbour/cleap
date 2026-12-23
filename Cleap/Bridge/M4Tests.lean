import Cleap.Bridge.M4Client
import Cleap.Bridge.M3Client
import Cleap.Bridge.M2Client
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M4Tests: the acceptance test with a result that varies with the public input (step M4)

doc/TASK-M4.md. The client is `Cleap/Bridge/M4Client.lean`; this module states H1 to H4 over it and
runs T1 to T8, the mutant, and the agreement of the three readers.

* **H1 to H4.** The readable graph (generated, with `lo ≤ v`), its form without subtraction (by
  hand), readable existence (generated `exists_iff`, `endpoint_mem`), coverage and soundness.
* **T1.** At `(2, 4)`: 1 excluded, no preimage (every result is at least 2); 2 excluded, its one
  preimage 0 fails the lower guard; 4 and 6 results (4 the generated witness); 7 excluded, its one
  preimage 5 fails the upper guard. The reasons are compared as data (`Reason`, `Reason.kind`).
* **T2.** At `lo = 0` the client's replies are M2's on a box of requests, and so are the graphs.
* **T3.** The singleton `(3, 3)`; the reversed `(4, 2)`: absence, certified by the joint
  contradiction.
* **T4.** The guards reordered: the same graph up to the generated equivalences, the same replies.
* **T5.** Budget zero: witness and exclusions unchanged, the cut shown.
* **T6.** X4: a client returning `lo` under the same guards: a value other than `lo` is excluded,
  the one result named.
* **T7.** X10: the larger of `y` and `lo`, not injective in `y`: today's reply, unsupported, with
  the reason by name (M4.4).
* **T8.** M2's and M3's replies are unchanged as data (their tests' status pins); only X1's wording
  and the reason lines are new in their text.
* **The mutant `Tm.addM`** (its step drops the successor): no reader reads it.
* **Agreement.** The value reader (`img?`), the witness (`resVal`, `pureRes`) and the graph
  (`Tm.det`, `dev`) read `y + lo` and none of them reads `y + y` as an offset.
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (reason outcomeReason Reason ReasonKind OutWhy AtomAt)
open Cleap.Bridge.M4Client

namespace Cleap.Bridge.M4Tests

/-! ## H1 to H4 -/

example : type_of% @plusLo.graph_iff = ∀ (lo hi v : Nat),
    selGraph plusLo.sel plusLo.body (Val.ofNat lo, Val.ofNat hi, ()) (Val.ofNat v) ↔
      lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi := rfl
example : type_of% @plusLo.exists_iff = ∀ (lo hi : Nat),
    (∃ v : Nat, selGraph plusLo.sel plusLo.body (Val.ofNat lo, Val.ofNat hi, ()) (Val.ofNat v)) ↔
      lo ≤ hi := rfl
example : type_of% @plusLo.endpoint_mem = ∀ (lo hi : Nat), lo ≤ hi →
    selGraph plusLo.sel plusLo.body (Val.ofNat lo, Val.ofNat hi, ()) (Val.ofNat (lo + lo)) := rfl

/-- **X8**: the image conjunct `lo ≤ v` is implied by the others here (`lo ≤ v - lo` forces it), so
the graph is the same with and without it; it is kept for the reason it gives. -/
theorem x8 (lo hi v : Nat) : (lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi) ↔ (lo ≤ v - lo ∧ v - lo ≤ hi) :=
  ⟨fun h => by and_intros <;> omega, fun h => by and_intros <;> omega⟩

/-- H2 and H3 restated at `(2, 4)`: the results are 4, 5, 6. -/
example (v : Nat) : selGraph plusLo.sel plusLo.body (.ofNat 2, .ofNat 4, ()) (.ofNat v) ↔
    4 ≤ v ∧ v ≤ 6 := (h2 2 4 v).trans ⟨fun h => by and_intros <;> omega, fun h => by and_intros <;> omega⟩

/-! ## T1: at `(2, 4)`, the replies and their reasons as data -/

def v24 (v : Nat) : Request plusLo.negQuery.body :=
  Request.make (plusLo.input 2 4) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v))

theorem t1_status :
    (plusLo.replyAny at24 full).outcome.status = .hasResult (.ofNat 4) .generated ∧
    (plusLo.reply (v24 1) full).outcome.status = .certified (.inr .outsideImage) .notAsked ∧
    (plusLo.reply (v24 2) full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (plusLo.reply (v24 4) full).outcome.status = .hasResult 4 [2] ∧
    (plusLo.reply (v24 6) full).outcome.status = .hasResult 6 [4] ∧
    (plusLo.reply (v24 7) full).outcome.status = .certified (.inr .valueGuard) .notAsked :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel⟩

/-- **T1, the reasons** (X2, X3): no preimage below 2; the one preimage 0 fails guard 1
(`lo ≤ y`, as `lo - y ≤ 0`); the one preimage 5 fails guard 2 (`y ≤ hi`). -/
theorem t1_reason :
    outcomeReason (plusLo.reply (v24 1) full).outcome = some (.noPreimage (.below 2)) ∧
    outcomeReason (plusLo.reply (v24 2) full).outcome =
      some (.preimageFails (Val.ofNat 0) 1 ⟨.le, [(1, some 2), (-1, some 0)], [2, 0], 0⟩) ∧
    outcomeReason (plusLo.reply (v24 7) full).outcome =
      some (.preimageFails (Val.ofNat 5) 2 ⟨.le, [(1, some 5), (-1, some 4)], [0, 1], 0⟩) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The kinds alone, as the brief asks (never the text). -/
theorem t1_kinds :
    (outcomeReason (plusLo.reply (v24 1) full).outcome).map Reason.kind = some .noPreimage ∧
    (outcomeReason (plusLo.reply (v24 2) full).outcome).map Reason.kind = some .preimageFails ∧
    (outcomeReason (plusLo.reply (v24 7) full).outcome).map Reason.guard? = some (some 2) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 4 and 6 are results, covered. -/
example := plusLo.coversAtRead 2 4 4 (by decide)
example := plusLo.coversAtRead 2 4 6 (by decide)

/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is at least 2
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show plusLo.reply (v24 1) full

/-! ## T2: at `lo = 0`, M2's client -/

/-- The graphs agree at `lo = 0`. -/
theorem t2_graph (hi v : Nat) :
    selGraph plusLo.sel plusLo.body (.ofNat 0, .ofNat hi, ()) (.ofNat v) ↔
      selGraph Cleap.Bridge.M2Client.between.sel Cleap.Bridge.M2Client.between.body (.ofNat 0, .ofNat hi, ()) (.ofNat v) :=
  (plusLo.graph_iff 0 hi v).trans (Iff.trans
    ⟨fun h => by and_intros <;> omega, fun h => by and_intros <;> omega⟩
    (Cleap.Bridge.M2Client.between.graph_iff 0 hi v).symm)

/-- **T2**: on the box `hi < 3`, `v < 5`, every value reply and every `any` reply is M2's. -/
theorem t2_replies : ∀ hi < 3, ∀ v < 5,
    (plusLo.reply (Request.make (plusLo.input 0 hi) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
      full).outcome.status =
    (Cleap.Bridge.M2Client.between.reply (Request.make (Cleap.Bridge.M2Client.between.input 0 hi) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
      Cleap.Bridge.M2Client.full).outcome.status ∧
    (plusLo.replyAny (Request.any (plusLo.input 0 hi)) full).outcome.status =
    (Cleap.Bridge.M2Client.between.replyAny (Request.any (Cleap.Bridge.M2Client.between.input 0 hi)) Cleap.Bridge.M2Client.full).outcome.status := by
  decide +kernel

/-! ## T3: the singleton `(3, 3)`; the reversed `(4, 2)` -/

example (v : Nat) : selGraph plusLo.sel plusLo.body (.ofNat 3, .ofNat 3, ()) (.ofNat v) ↔ v = 6 :=
  (plusLo.graph_iff 3 3 v).trans ⟨fun h => by omega, fun h => by and_intros <;> omega⟩
theorem t3 :
    (plusLo.replyAny (Request.any (plusLo.input 3 3)) full).outcome.status =
      .hasResult (.ofNat 6) .generated ∧
    (plusLo.reply (Request.make (plusLo.input 3 3) (.ofNat 2)) full).outcome.status =
      .certified (.inr .outsideImage) .notAsked ∧
    (plusLo.reply (Request.make (plusLo.input 3 3) (.ofNat 5)) full).outcome.status =
      .certified (.inr .valueGuard) .notAsked ∧
    (plusLo.reply (Request.make (plusLo.input 3 3) (.ofNat 7)) full).outcome.status =
      .certified (.inr .valueGuard) .notAsked ∧
    (plusLo.replyAny (Request.any (plusLo.input 4 2)) full).outcome.status =
      .absent (.inl (.letFree .guardJoint)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
example : ¬ ∃ v : Nat, selGraph plusLo.sel plusLo.body (.ofNat 4, .ofNat 2, ()) (.ofNat v) :=
  fun h => absurd ((plusLo.exists_iff 4 2).mp h) (by decide)

/-! ## T4: the guards reordered -/

@[logic] def plusLoR : N :=
  let lo : N := free; let hi : N := free; let y : N := free
  atom!(y ≤ hi) &> atom!(lo ≤ y) &> Cleap.Std.add y lo

/--
info: #logic_graph Cleap.Bridge.M4Tests.plusLoR: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
plusLoR.graph: the graph, relating each public input to the results it admits
plusLoR.graph_iff: at the input lo, hi, the number v is in the graph exactly when lo ≤ v ∧ v - lo ≤ hi ∧ lo ≤ v - lo (on numbers: the result is the private unknown plus the public lo, removed by the offset law, the shift law at a public lo; the lower bound lo ≤ v is part of the graph)
plusLoR.exists_iff: at the input lo, hi, a result exists exactly when lo ≤ hi (the selection law: the guards at the lower endpoint of the private unknown's interval); plusLoR.endpoint_mem: there the result lo + lo is one
-/
#guard_msgs in
#logic_graph plusLoR public lo hi
#guard_msgs (drop info) in
#logic_neg_table plusLoR rules [guardAtom, letFree, valueGuard, outsideImage]

def fullR : RunReport plusLoR.ctx plusLoR.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- **T4, the graph**: the same, up to the two generated equivalences. -/
theorem t4_graph (lo hi v : Nat) :
    selGraph plusLoR.sel plusLoR.body (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔
      selGraph plusLo.sel plusLo.body (.ofNat lo, .ofNat hi, ()) (.ofNat v) :=
  (plusLoR.graph_iff lo hi v).trans (Iff.trans
    ⟨fun h => by and_intros <;> omega, fun h => by and_intros <;> omega⟩ (plusLo.graph_iff lo hi v).symm)

/-- **T4, the replies**: the same statuses at `(2, 4)`; the failing guard's position follows the
order (the lower guard is now guard 2). -/
theorem t4_replies : ∀ v < 8,
    (plusLoR.reply (Request.make (plusLoR.input 2 4) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
      fullR).outcome.status = (plusLo.reply (v24 v) full).outcome.status := by
  decide +kernel
theorem t4_guard :
    (outcomeReason (plusLoR.reply (Request.make (plusLoR.input 2 4) (.ofNat 2)) fullR).outcome).map
      Reason.guard? = some (some 2) := by
  decide +kernel

/-! ## T5: budget zero -/

theorem t5 : (plusLo.replyAny at24 zero).outcome = (plusLo.replyAny at24 full).outcome ∧
    (plusLo.reply (v24 1) zero).outcome = (plusLo.reply (v24 1) full).outcome ∧
    (plusLo.reply (v24 2) zero).outcome = (plusLo.reply (v24 2) full).outcome ∧
    (plusLo.reply (v24 7) zero).outcome = (plusLo.reply (v24 7) full).outcome :=
  ⟨rfl, rfl, rfl, rfl⟩

/--
info: has a result: 4 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show plusLo.replyAny at24 zero
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 0 of the private unknown fails guard 1: lo ≤ y (2 ≤ 0) is false
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show plusLo.reply (v24 2) zero

/-! ## T6 (X4): a client returning `lo` -/

@[logic] def retLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> lo

#guard_msgs (drop info) in
#logic_graph retLo public lo hi
#guard_msgs (drop info) in
#logic_neg_table retLo rules [guardAtom, letFree, valueGuard, outsideImage]

def fullL : RunReport retLo.ctx retLo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

theorem t6 :
    (retLo.replyAny (Request.any (retLo.input 2 4)) fullL).outcome.status =
      .hasResult (.ofNat 2) .generated ∧
    (retLo.reply (Request.make (retLo.input 2 4) (.ofNat 3)) fullL).outcome.status =
      .certified (.inr .outsideImage) .notAsked ∧
    outcomeReason (retLo.reply (Request.make (retLo.input 2 4) (.ofNat 3)) fullL).outcome =
      some (.noPreimage (.only (Val.ofNat 2))) ∧
    (retLo.reply (Request.make (retLo.input 2 4) (.ofNat 2)) fullL).outcome.status = .hasResult 2 [2] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: the one result at this input is 2
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show retLo.reply (Request.make (retLo.input 2 4) (.ofNat 3)) fullL

/-! ## T7 (X10, M4.4): the larger of `y` and `lo` -/

/-- The larger of two numbers, by recursion. A query using it is refused by the source reading
today (the recursion rule wants the other parameter unchanged in the recursive call), so X10's
example is written by choice below. -/
@[logic] def maxN : N → N → N
  | .zero, y => y
  | .succ x, y => match y with
    | .zero => .succ x
    | .succ y' => .succ (maxN x y')

@[logic] def maxLoRec : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(y ≤ hi) &> maxN y lo

/--
error: source%: the recursive call must be on the predecessor, with the other parameters unchanged
  LogicSkel.Cleap.Bridge.M4Tests.maxN p #0
-/
#guard_msgs in
#logic_graph maxLoRec public lo hi

/-- **X10's example**: the larger of `y` and `lo`, by choice: `y` where `lo ≤ y`, `lo` where
`y ≤ lo`. At the value `lo` every `y ≤ lo` is a preimage: the result is not injective in `y`. -/
@[logic] def maxLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free
  atom!(y ≤ hi) &> ((atom!(lo ≤ y) &> y) <|> (atom!(y ≤ lo) &> lo))

/--
info: #logic_graph Cleap.Bridge.M4Tests.maxLo: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
maxLo.graph: the graph, relating each public input to the results it admits
maxLo.graph_iff: at the input lo, hi, the number v is in the graph exactly when ∃ y, y ≤ hi ∧ (lo ≤ y ∧ v = y ∨ y ≤ lo ∧ v = lo) (on numbers: nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph maxLo public lo hi
/--
info: #logic_neg_table Cleap.Bridge.M4Tests.maxLo: rules [guardAtom,
 letFree,
 valueGuard,
 outsideImage] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage,
 fibreCover,
 valueClash,
 guardsClash,
 alternatives]), enabled or not
checker: the extended library's search, directed by the enabled roots in table order (step A4); exact for the table at an input where every enabled root's search is (guardAtom, guardProjAtom, guardProj, fail, guardJoint, letFree, valueGuard, outsideImage, fibreCover; valueClash, guardsClash and alternatives where no guard is shared out between two unknowns or that search ended, step M9; freeN where every peeled body has at most two leading atoms, step A5); a reply names the enabled searches not exact at its input
read from the graph's record: the selection Cleap.Bridge.M4Tests.maxLo.pubs and the opened body Cleap.Bridge.M4Tests.maxLo.body (the query is built from them, NegQuery.ofNumSel: each public value on its root, the environment the positive side's)
witness: Cleap.Bridge.M4Tests.maxLo.witness?, the result of the first alternative whose guards have a least solution, at those private numbers (found by raising them from zero, then checked), passed to Cleap.Bridge.M4Tests.maxLo.replyAny after a supplied one; nothing found says nothing by itself, so Cleap.Bridge.M4Tests.maxLo.witness?_complete is not emitted
value rules: [valueGuard,
 outsideImage] read the result through the image of the private unknown (`let y := free; guards; R`, with R the unknown, a public variable, zero, a successor of such, or such plus a public variable, or a sum of numbers that reads the unknown; or, with no private unknown, R alone); the body of `Cleap.Bridge.M4Tests.maxLo` has another shape, so they certify no value here
claims: Cleap.Bridge.M4Tests.maxLo.negSound (negSound), Cleap.Bridge.M4Tests.maxLo.negCoversRules (coversRules), registered against Cleap.Bridge.M4Tests.maxLo.negSpec, about the run Cleap.Bridge.M4Tests.maxLo.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.M4Tests.maxLo.negChecker,
 Cleap.Bridge.M4Tests.maxLo.negQuery,
 Cleap.Bridge.M4Tests.maxLo.negTable,
 Cleap.Bridge.M4Tests.maxLo.negSpec,
 Cleap.Bridge.M4Tests.maxLo.negRules,
 Cleap.Bridge.M4Tests.maxLo.negRun,
 Cleap.Bridge.M4Tests.maxLo.negSound,
 Cleap.Bridge.M4Tests.maxLo.negCoversRules,
 Cleap.Bridge.M4Tests.maxLo.reply,
 Cleap.Bridge.M4Tests.maxLo.replyAny,
 Cleap.Bridge.M4Tests.maxLo.witness?,
 Cleap.Bridge.M4Tests.maxLo.input,
 Cleap.Bridge.M4Tests.maxLo.input_env]
-/
#guard_msgs in
#logic_neg_table maxLo rules [guardAtom, letFree, valueGuard, outsideImage]

def fullM : RunReport maxLo.ctx maxLo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- **T7, today's replies** at `(2, 4)`: 1 is not a result (below both branches) and 5 is not
(above `hi`), but no value rule reads a choice: no certificate, and no reason. -/
theorem t7 :
    (maxLo.reply (Request.make (maxLo.input 2 4) (.ofNat 1)) fullM).outcome.status = .noRule ∧
    outcomeReason (maxLo.reply (Request.make (maxLo.input 2 4) (.ofNat 1)) fullM).outcome = none := by
  decide +kernel

/-! ## The mutant `Tm.addM` and the agreement of the three readers -/

/-- `y + lo`, `y + y` and the mutant under one private binder over two public numbers. -/
abbrev Δ3 : Ctx := [.nat, .nat, .nat]
def addYLo : Tm Δ3 .nat := Tm.add (.var .here) (.var (.there .here))
def addYY : Tm Δ3 .nat := Tm.add (.var .here) (.var .here)
def addMYLo : Tm Δ3 .nat := Tm.addM (.var .here) (.var (.there .here))
def ρ2 : Env [.nat, .nat] := .cons (Val.ofNat 2) (.cons (Val.ofNat 4) .nil)

open Cleap.Bridge.ValRule (img? pubOf pre? Pre) in
/-- **The value reader**: reads `y + lo` (preimage 3 of 5, 1 outside) and, since step M7, `y + y`
(preimage 2 of 4, 5 outside), not the mutant. -/
theorem agree_value :
    pre? ρ2 addYLo (Val.ofNat 5) = some (.point (Val.ofNat 3)) ∧
    pre? ρ2 addYLo (Val.ofNat 1) = some .outside ∧
    pre? ρ2 addYY (Val.ofNat 4) = some (.point (Val.ofNat 2)) ∧
    pre? ρ2 addYY (Val.ofNat 5) = some .outside ∧
    pre? ρ2 addMYLo (Val.ofNat 5) = none := by
  decide +kernel

open Cleap.Bridge.WitnessLaw (pureRes isThere) in
/-- **The witness**: its applicability check accepts `y + lo`, refuses `y + y` and the mutant. -/
theorem agree_witness : pureRes isThere addYLo = true ∧ pureRes isThere addYY = false ∧
    pureRes isThere addMYLo = false := by
  decide

open Cleap.Bridge.GraphRead (Tm.det) in
/-- **The graph**: its fragment has addition (so `y + y` is read too, as an existential, never as
an offset: `offsetOf` needs a base free of `y`) and not the mutant. -/
theorem agree_graph : Tm.det addYLo = true ∧ Tm.det addYY = true ∧ Tm.det addMYLo = false := by
  decide

@[logic] def addM : N → N → N
  | .zero, y => y
  | .succ x, y => addM x y

@[logic] def mutLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> addM y lo

/--
info: #logic_graph Cleap.Bridge.M4Tests.mutLo: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
mutLo.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.M4Tests.mutLo.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a recursion other than addition (`recNat` whose step is not the successor of the recursive result)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph mutLo public lo hi

/-! ## Registration, rollback, client view -/

@[logic] def regPl : N :=
  let lo : N := free; let hi : N := free; let y : N := free
  atom!(lo ≤ y) &> atom!(y ≤ hi) &> Cleap.Std.add y lo

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 13 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regPl public lo hi

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regPl public lo hi

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regPl rules [guardAtom, letFree, valueGuard, outsideImage]

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regPl rules [guardAtom, letFree, valueGuard, outsideImage]

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M4Tests.t1_reason' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_reason
/--
info: 'Cleap.Bridge.M4Tests.t2_replies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t2_replies
/--
info: 'Cleap.Bridge.M4Tests.t4_graph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t4_graph
/--
info: 'Cleap.Bridge.M4Client.h3_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms h3_witness
/--
info: 'Cleap.Bridge.ValRule.img?_out' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.ValRule.img?_out
/--
info: 'Cleap.Bridge.ValRule.reason_noPreimage_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.ValRule.reason_noPreimage_iff
/--
info: 'Cleap.Bridge.GraphRead.derives_iff_dev' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.GraphRead.derives_iff_dev

end Cleap.Bridge.M4Tests
