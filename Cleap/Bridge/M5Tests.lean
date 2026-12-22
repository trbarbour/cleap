import Cleap.Bridge.M5Client
import Cleap.Bridge.E9Tests

/-!
# Cleap.Bridge.M5Tests: the acceptance test with a sum of two private numbers (step M5)

doc/TASK-M5.md. The client is `Cleap/Bridge/M5Client.lean`; this module states H1 to H4 over it and
runs T1 to T6.

* **H1 to H4.** The readable graph (generated); representation and reconstruction, instantiated; the
  cover exactly where the value is excluded; the witness at the two lower endpoints.
* **T1.** At `lo = 2`: 0 to 3 excluded by a cover, 4 and 5 results. For 3 the pieces are `{0, 1}`
  (first guard) and `{2, 3}` (second). The replies and the reasons are compared as data.
* **X4.** Three replies apart: a result that isn't read, no preimage, every preimage fails.
* **T2.** Altered certificates, each refused.
* **T3.** `v = 10⁶` at `lo = 10⁶`: a certificate of two pieces.
* **T4.** `lo = 0`; upper bounds added.
* **T6.** The endpoint theorem without its redundant conjuncts.
* **X7.** Agreement of the recognised sum with the four readers; the mutant `Tm.addM`.
* **X10.** The fibre of a maximum, stated by the same type.
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty linVal)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (reason outcomeReason Reason ReasonKind OutWhy AtomAt PieceAt ValCert)
open Cleap.Bridge.SumFibre
open Cleap.Bridge.M5Client

namespace Cleap.Bridge.M5Tests

/-! ## H1 -/

example : type_of% @sum2.graph_iff = ∀ (lo v : Nat),
    selGraph sum2.sel sum2.body (Val.ofNat lo, ()) (Val.ofNat v) ↔
      ∃ a b : Nat, lo ≤ a ∧ lo ≤ b ∧ v = a + b := rfl

/-! ## T1: at `lo = 2` -/

def v2 (v : Nat) : Request sum2.negQuery.body :=
  Request.make (sum2.input 2) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v))

/-- The two pieces of a value below `lo + lo` and not below `lo`: `0` to `lo - 1`, where the first
guard fails, and `v - lo + 1` to `v`, where the second does. -/
def pieces : List Piece :=
  [⟨⟨0, [], 0⟩, ⟨0, [(1, 0)], -1⟩, 1⟩, ⟨⟨1, [(-1, 0)], 1⟩, ⟨1, [], 0⟩, 2⟩]

/-- One piece, the whole fibre, where the first guard fails. -/
def whole : List Piece := [⟨⟨0, [], 0⟩, ⟨1, [], 0⟩, 1⟩]

theorem t1_status :
    (sum2.replyAny (Request.any (sum2.input 2)) full).outcome.status =
      .hasResult (.ofNat 4) .generated ∧
    (sum2.reply (v2 0) full).outcome.status = .certified (.inr (.fibreCover whole)) .notAsked ∧
    (sum2.reply (v2 1) full).outcome.status = .certified (.inr (.fibreCover whole)) .notAsked ∧
    (sum2.reply (v2 2) full).outcome.status = .certified (.inr (.fibreCover pieces)) .notAsked ∧
    (sum2.reply (v2 3) full).outcome.status = .certified (.inr (.fibreCover pieces)) .notAsked ∧
    (sum2.reply (v2 4) full).outcome.status = .noRule ∧
    (sum2.reply (v2 5) full).outcome.status = .noRule :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

/-- **T1, the reason at 3, as data**: `t` in `{0, 1}` with the first guard, `{2, 3}` with the second,
each guard with its operands in the source by position (`b` 0, `a` 1, `lo` 2). -/
theorem t1_reason :
    outcomeReason (sum2.reply (v2 3) full).outcome = some (.preimagesFail 0 3
      [⟨0, 1, [(0, 1), (3, 2)], ⟨0, [], 0⟩, ⟨0, [(1, 0)], -1⟩, 1,
          ⟨.le, [(1, some 2), (-1, none)], [2, 1], 0⟩⟩,
        ⟨2, 3, [(2, 3), (1, 0)], ⟨1, [(-1, 0)], 1⟩, ⟨1, [], 0⟩, 2,
          ⟨.le, [(1, some 2), (-1, none)], [2, 0], 0⟩⟩]) := by
  decide +kernel

/-- 4 and 5 are results, covered; 5 with the witness `(2, 3)`. -/
example := sum2.coversAtRead 2 4 ⟨2, 2, by decide⟩
example := sum2.coversAtRead 2 5 ⟨2, 3, by decide⟩

/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 1, guard 2); witnessed at the canonical valuation of the input)
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 3 to 2: guard 1, lo ≤ a, fails (a from 0 to lo - 1)
  a from 2 to 3 and b from 1 to 0: guard 2, lo ≤ b, fails (a from v - lo + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sum2.reply (v2 3) full

/-- **T1 at every budget**: the outcome doesn't read the run. -/
theorem t1_zero : (sum2.reply (v2 3) zero).outcome = (sum2.reply (v2 3) full).outcome := rfl

/-! ## H3 and H4 -/

/-- The input as an environment. -/
def ρ1 (lo : Nat) : Env [.nat] := .cons (.ofNat lo) .nil

/-- The body under the two binders: `lo ≤ a`, `lo ≤ b`, then `a + b` (`b` 0, `a` 1, `lo` 2). -/
def body2 : Tm (Two [.nat]) .nat :=
  .guard (.atom .le [(1, .there (.there .here)), (-1, .there .here)] 0)
    (.guard (.atom .le [(1, .there (.there .here)), (-1, .here)] 0)
      (Tm.add (.var (.there .here)) (.var .here)))

theorem body2_eq : sum2.negQuery.body = .let_ .free (.let_ .free body2) := rfl

/-- The line `t` from 0 to `v`, `(t, v - t)`. -/
def line2 : Fibre := sumFibre (restEnd (Γ := [.nat]) [] 0)

/-- The fibre at a value: `t` from 0 to `v`, `a = t`, `b = v - t`. -/
theorem fib2 (lo v : Nat) :
    fibre? (ρ1 lo) body2 (.ofNat v) = .line line2 := by
  have h : ¬ ((v : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg v)
  simp [line2, fibre?, body2, Tm.add, afterLead, sumView?, aff, linVal, PairSound.num?_ofNat, h]

/-- The guards along the fibre: `lo - t ≤ 0` and `t + lo - v ≤ 0`. -/
def gs2 : List (Option Along) := [some ⟨.le, -1, ⟨0, [(1, 0)], 0⟩⟩, some ⟨.le, 1, ⟨-1, [(1, 0)], 0⟩⟩]

theorem alongs2 (lo : Nat) : alongs line2 (ρ1 lo) body2 = gs2 := by
  have h : linVal (ρ1 lo) [(1, .here)] = some (1 * (lo : Int) + 0) := by
    simp only [linVal, ρ1, Env.get, PairSound.num?_ofNat]
  show [along line2 (ρ1 lo) _, along line2 (ρ1 lo) _] = gs2
  simp only [along, aff, h]
  rfl

/-- **H3 at the client**: a cover is found exactly when the value is below `lo + lo`. -/
theorem h3 (lo v : Nat) :
    (∃ ps, cover? (ρ1 lo) sum2.negQuery.body (.ofNat v) = some ps) ↔ v < lo + lo := by
  have key : (∃ ps, cover? (ρ1 lo) sum2.negQuery.body (.ofNat v) = some ps) ↔
      ¬ Derives (ρ1 lo) sum2.negQuery.body (.ofNat v) := by
    refine cover?_iff (c := .nat) (ρ := ρ1 lo) (body := body2) (Total.ofNat v) (fib2 lo v) fun g hg => ?_
    have hm : along line2 (ρ1 lo) g ∈ gs2 := by
      rw [← alongs2 lo]; exact List.mem_map_of_mem hg
    unfold inScope
    simp only [gs2, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm <;> rw [hm] <;> rfl
  have hg := h1 lo v
  exact key.trans ⟨fun h => Nat.lt_of_not_le fun hle => h (hg.mpr hle).2,
    fun h hd => absurd (hg.mp ⟨Total.ofNat v, hd⟩) (Nat.not_le_of_lt h)⟩

/-- **H4**: the generated witness is the sum of the two lower endpoints, at every input. -/
theorem h4 (lo : Nat) : selGraph sum2.sel sum2.body (.ofNat lo, ()) (.ofNat (lo + lo)) :=
  (sum2.graph_iff lo (lo + lo)).mpr ⟨lo, lo, Nat.le_refl _, Nat.le_refl _, rfl⟩
theorem h4_box : ∀ lo < 6, (sum2.witness? (sum2.input lo)).map (·.v) = some (.ofNat (lo + lo)) := by
  decide +kernel

/-! ## T2: altered certificates -/

/-- A numeral end. -/
def at_ (k : Int) : End := ⟨0, [], k⟩

/-- **T2**, at the value 3: the cover `{0, 1}`, `{2, 3}` checks; with the point 1 uncovered, with a
first piece reaching 2 (where the first guard holds), with a piece starting at `-1` (outside, though
its guard fails there too) or ending at 4, and with no piece at all, it is refused. -/
theorem t2 :
    let ok := coverOk (ρ1 2) sum2.negQuery.body (.ofNat 3)
    ok [⟨at_ 0, at_ 1, 1⟩, ⟨at_ 2, at_ 3, 2⟩] = true ∧
    ok [⟨at_ 0, at_ 0, 1⟩, ⟨at_ 2, at_ 3, 2⟩] = false ∧
    ok [⟨at_ 0, at_ 2, 1⟩, ⟨at_ 2, at_ 3, 2⟩] = false ∧
    ok [⟨at_ (-1), at_ 1, 1⟩, ⟨at_ 2, at_ 3, 2⟩] = false ∧
    ok [⟨at_ 0, at_ 1, 1⟩, ⟨at_ 2, at_ 4, 2⟩] = false ∧
    ok [⟨at_ 0, at_ 1, 3⟩, ⟨at_ 2, at_ 3, 2⟩] = false ∧
    ok [] = false := by
  decide +kernel

/-! ## T3: a certificate whose size doesn't grow with the value -/

/-- The two pieces cover, for every `lo ≤ v < lo + lo`: the same certificate. -/
theorem pieces_ok (lo v : Nat) (h0 : 0 < lo) (h2 : lo ≤ v) (h3 : v < lo + lo) :
    coverOk (ρ1 lo) sum2.negQuery.body (.ofNat v) pieces = true := by
  show (match fibre? (ρ1 lo) body2 (.ofNat v) with
    | .line F => coverAt F (ρ1 lo) (numOf (.ofNat v)) (alongs F (ρ1 lo) body2) pieces
    | _ => false) = true
  have hn : numOf (Val.ofNat v) = v := by rw [numOf, PairSound.num?_ofNat]; rfl
  have hl : numIx (ρ1 lo) 0 = lo := numIx_vix (ρ1 lo) .here (PairSound.num?_ofNat lo)
  simp only [fib2, alongs2, hn]
  simp only [pieces, gs2, line2, sumFibre, restEnd, ixs, List.map_nil, coverAt, coversFrom, pieceOk,
    entry?, List.all_cons, List.all_nil, Along.failsOn, sameSide, End.eval, End.const, sumIx, hl,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  and_intros <;> first | omega | exact .inr trivial | exact .inl (.inr trivial) | trivial

/-- **T3**: at `lo = v = 10⁶`, the two pieces. (Proved from the symbolic statement: the numeral
`Val.ofNat (10 ^ 6)` is unary, so deciding on it would cost its size.) -/
theorem t3 : coverOk (ρ1 (10 ^ 6)) sum2.negQuery.body (.ofNat (10 ^ 6)) pieces = true :=
  pieces_ok _ _ (by decide) (Nat.le_refl _) (by decide)

/-- **T3, the exclusion**: from that certificate. -/
theorem t3_excluded : ¬ Derives (ρ1 (10 ^ 6)) sum2.negQuery.body (.ofNat (10 ^ 6)) :=
  coverOk_excl t3 (Total.ofNat _)

/-- The arithmetic of the check, at the same numbers, by evaluation: guards read along the fibre. -/
theorem t3_eval :
    (End.eval (.nil : Env []) (10 ^ 6) ⟨1, [], 0⟩ = 10 ^ 6) ∧
    coverAt (sumFibre ⟨1, [], 0⟩) (.nil : Env []) (10 ^ 6)
      [some ⟨.le, -1, .const (10 ^ 6)⟩, some ⟨.le, 1, ⟨-1, [], 10 ^ 6⟩⟩]
      [⟨.const 0, .const (10 ^ 6 - 1), 1⟩, ⟨⟨1, [], 1 - 10 ^ 6⟩, ⟨1, [], 0⟩, 2⟩] = true := by
  decide +kernel

/-! ## T4: no lower bound in effect; upper bounds added -/

/-- At `lo = 0` nothing is excluded: every value has no cover, and `any` gives 0. -/
theorem t4_none (v : Nat) : ¬ ∃ ps, cover? (ρ1 0) sum2.negQuery.body (.ofNat v) = some ps :=
  fun h => Nat.not_lt_zero v ((h3 0 v).mp h)
theorem t4_zero : (sum2.replyAny (Request.any (sum2.input 0)) full).outcome.status =
      .hasResult (.ofNat 0) .generated ∧
    ∀ v < 4, (sum2.reply (Request.make (sum2.input 0) (.ofNat v) ((isTotal_iff _).mpr (Total.ofNat v)))
      full).outcome.status = .noRule := by
  decide +kernel

/-- The same with upper bounds: `a ≤ hi`, `b ≤ hi`. -/
@[logic] def sum2U : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ hi) &> atom!(lo ≤ b) &> atom!(b ≤ hi) &> Cleap.Std.add a b

#guard_msgs (drop info) in
#logic_graph sum2U public lo hi
#guard_msgs (drop info) in
#logic_neg_table sum2U rules [guardAtom, letFree, guardJoint, outsideImage, fibreCover]

def fullU : RunReport sum2U.ctx sum2U.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- The arithmetic form, where the interval is not empty. -/
theorem h1U (lo hi v : Nat) (h : lo ≤ hi) :
    selGraph sum2U.sel sum2U.body (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔
      lo + lo ≤ v ∧ v ≤ hi + hi :=
  (sum2U.graph_iff lo hi v).trans
    ⟨fun h => by obtain ⟨a, b, h⟩ := h; and_intros <;> omega,
     fun h => ⟨max lo (v - hi), v - max lo (v - hi), by and_intros <;> omega⟩⟩

/-- The same query with a table for absence: the rule that opens both unknowns at once. -/
@[logic] def sum2A : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ hi) &> atom!(lo ≤ b) &> atom!(b ≤ hi) &> Cleap.Std.add a b
#guard_msgs (drop info) in #logic_graph sum2A public lo hi
#guard_msgs (drop info) in #logic_neg_table sum2A rules [guardAtom, freeN]

/-- **T4**, at `(2, 3)`: 3 excluded below, 4 to 6 not excluded, 7 excluded above. (At `(3, 2)` there
is no result: `sum2A` below.) -/
theorem t4_status :
    (sum2U.replyAny (Request.any (sum2U.input 2 3)) fullU).outcome.status =
      .hasResult (.ofNat 4) .generated ∧
    (outcomeReason (sum2U.reply (Request.make (sum2U.input 2 3) (.ofNat 3)) fullU).outcome).map
      Reason.kind = some .preimagesFail ∧
    (∀ v < 7, 4 ≤ v → (sum2U.reply (Request.make (sum2U.input 2 3) (.ofNat v)
      ((isTotal_iff _).mpr (Total.ofNat v))) fullU).outcome.status = .noRule) ∧
    (outcomeReason (sum2U.reply (Request.make (sum2U.input 2 3) (.ofNat 7)) fullU).outcome).map
      Reason.kind = some .preimagesFail := by
  decide +kernel

/--
info: certified: this value is excluded, by the rule fibreCover (tree fibreCover(guard 4, guard 2); witnessed at the canonical valuation of the input)
reason: each of the 8 preimages fails a guard (v is the value):
  a from 0 to 3 and b from 7 to 4: guard 4, b ≤ hi, fails (a from 0 to v - hi - 1)
  a from 4 to 7 and b from 3 to 0: guard 2, a ≤ hi, fails (a from hi + 1 to v)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sum2U.reply (Request.make (sum2U.input 2 3) (.ofNat 7)) fullU
/--
info: certified: no result at this input, by the rule freeN (tree free2(multipliers [1, 1, 0, 0]); every total output excluded)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show sum2A.replyAny (Request.any (sum2A.input 3 2)) ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## X4: three replies, as data -/

/-- `a + b + 2`: a value below 2 has no preimage. -/
@[logic] def sumSS : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> .succ (.succ (Cleap.Std.add a b))
/-- `a + a`: not a sum that reads each unknown once. -/
@[logic] def dbl : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> Cleap.Std.add a a

#guard_msgs (drop info) in #logic_graph sumSS public lo
#guard_msgs (drop info) in #logic_neg_table sumSS rules [guardAtom, letFree, outsideImage, fibreCover]
#guard_msgs (drop info) in #logic_graph dbl public lo
#guard_msgs (drop info) in #logic_neg_table dbl rules [guardAtom, letFree, outsideImage, fibreCover]

def fullS : RunReport sumSS.ctx sumSS.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def fullD : RunReport dbl.ctx dbl.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- **X4, the reader**: unreadable, no preimage, a line of them. -/
theorem x4_reader :
    readTwo (ρ1 2) dbl.negQuery.body (.ofNat 3) = .unreadable ∧
    readTwo (ρ1 2) sumSS.negQuery.body (.ofNat 1) = .empty 2 ∧
    readTwo (ρ1 2) sum2.negQuery.body (.ofNat 3) = .line line2 := by
  decide +kernel

/-- **X4, the replies**: no rule; no preimage; every preimage fails. -/
theorem x4_replies :
    (dbl.reply (Request.make (dbl.input 2) (.ofNat 3)) fullD).outcome.status = .noRule ∧
    outcomeReason (sumSS.reply (Request.make (sumSS.input 2) (.ofNat 1)) fullS).outcome =
      some (.noPreimage (.below 2)) ∧
    (outcomeReason (sumSS.reply (Request.make (sumSS.input 2) (.ofNat 5)) fullS).outcome).map
      Reason.kind = some .preimagesFail := by
  decide +kernel

/-! ## T6 (X9): the endpoint theorem -/

/-- Two lower bounds that cross. -/
@[logic] def two2 : N :=
  let k : N := free; let l : N := free; let h : N := free; let y : N := free
  atom!(k ≤ y) &> atom!(l ≤ y) &> atom!(y ≤ h) &> y
/-- No lower bound. -/
@[logic] def noLow : N :=
  let h : N := free; let y : N := free; atom!(y ≤ h) &> y

/--
info: #logic_graph Cleap.Bridge.M5Tests.two2: public inputs k : N, l : N, h : N (in this order); private bindings: free y
observation: the result, of type N
two2.graph: the graph, relating each public input to the results it admits
two2.graph_iff: at the input k, l, h, the number v is in the graph exactly when k ≤ v ∧ l ≤ v ∧ v ≤ h (on numbers: the private unknown is the result, removed by the one-point rule)
two2.exists_iff: at the input k, l, h, a result exists exactly when k ≤ h ∧ l ≤ h (the selection law: the guards at the lower endpoint of the private unknown's interval); two2.endpoint_mem: there the result max k l is one
-/
#guard_msgs in
#logic_graph two2 public k l h
#guard_msgs (drop info) in
#logic_neg_table two2 rules [guardAtom, letFree, guardJoint, valueGuard, outsideImage]
/--
info: #logic_graph Cleap.Bridge.M5Tests.noLow: public input h : N; private bindings: free y
observation: the result, of type N
noLow.graph: the graph, relating each public input to the results it admits
noLow.graph_iff: at the input h, the number v is in the graph exactly when v ≤ h (on numbers: the private unknown is the result, removed by the one-point rule)
noLow.exists_iff: at the input h, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); noLow.endpoint_mem: there the result 0 is one
-/
#guard_msgs in
#logic_graph noLow public h
example : type_of% @two2.exists_iff = ∀ (k l h : Nat),
    (∃ v : Nat, selGraph two2.sel two2.body (Val.ofNat k, Val.ofNat l, Val.ofNat h, ()) (Val.ofNat v)) ↔
      k ≤ h ∧ l ≤ h := rfl
example : type_of% @two2.endpoint_mem = ∀ (k l h : Nat), k ≤ h ∧ l ≤ h →
    selGraph two2.sel two2.body (Val.ofNat k, Val.ofNat l, Val.ofNat h, ()) (Val.ofNat (max k l)) := rfl
example : type_of% @noLow.exists_iff = ∀ (h : Nat),
    (∃ v : Nat, selGraph noLow.sel noLow.body (Val.ofNat h, ()) (Val.ofNat v)) ↔ True := rfl

def fullT : RunReport two2.ctx two2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- **T6, the replies**: crossing either way the larger bound is the witness; equal bounds; an upper
bound below both, no result (and `exists_iff` says so). -/
theorem t6 :
    (two2.replyAny (Request.any (two2.input 1 3 5)) fullT).outcome.status = .hasResult (.ofNat 3) .generated ∧
    (two2.replyAny (Request.any (two2.input 3 1 5)) fullT).outcome.status = .hasResult (.ofNat 3) .generated ∧
    (two2.replyAny (Request.any (two2.input 2 2 5)) fullT).outcome.status = .hasResult (.ofNat 2) .generated ∧
    (two2.witness? (two2.input 3 2 1)).isNone = true := by
  decide +kernel
example : ¬ ∃ v : Nat, selGraph two2.sel two2.body (.ofNat 3, .ofNat 2, .ofNat 1, ()) (.ofNat v) :=
  fun h => absurd ((two2.exists_iff 3 2 1).mp h) (by decide)

/-! ## X6: a guard that relates the two unknowns: the law doesn't apply -/

@[logic] def rel2 : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> Cleap.Std.add a b
#guard_msgs (drop info) in #logic_graph rel2 public lo
#guard_msgs (drop info) in #logic_neg_table rel2 rules [guardAtom, letFree, outsideImage, fibreCover]

/-- No witness is generated; and a value whose exclusion would need the guard `a ≤ b` (coefficient 2
along the fibre) stays unanswered, never wrongly excluded: 5 = 2 + 3 is a result. -/
theorem x6 :
    WitnessLaw.applies rel2.negQuery.body = false ∧
    (rel2.reply (Request.make (rel2.input 2) (.ofNat 5))
      ⟨0, Cleap.Bridge.defaultSchedule, 2⟩).outcome.status = .noRule := by
  decide +kernel

/-! ## X7: the recognised sum and the four readers -/

section Agreement
open Cleap.Bridge.WitnessLaw (resVal resVal_derives)
open Cleap.Bridge.GraphRead (Tm.det dev derives_iff_dev PEnv)

/-- **The witness reader agrees** with the recogniser wherever both read: the same number. -/
theorem agree_witness {Δ : Ctx} {isPub : (c : Ty) → Var Δ c → Bool} {σ : Env Δ} {c : Ty} {t : Tm Δ c}
    {w : Val c} {d : SumView Δ} (hw : resVal isPub σ t = some w) (ht : Total w)
    (hd : sumView? t = some d) :
    ∃ s n, linVal σ d.ts = some s ∧ w.num? = some n ∧ (n : Int) = s + d.k :=
  sumView?_sound t w d hd ht (resVal_derives t hw)

/-- **The graph reader covers** the recogniser's terms. -/
theorem agree_det {Δ : Ctx} {c : Ty} (t : Tm Δ c) : ∀ d, sumView? t = some d → Tm.det t = true := by
  fun_induction sumView? t with
  | case1 => intro _ _; rfl
  | case2 => intro _ _; rfl
  | case3 _ e ih =>
    intro d h
    cases he : sumView? e with
    | none => rw [he] at h; cases h
    | some d' => exact ih d' he
  | case4 _ e z d d' hz he ihe ihz =>
    intro _ _
    simp only [Tm.det, ihe d he, ihz d' hz, Bool.and_self]
  | case5 => intro d h; cases h
  | case6 => intro d h; cases h

/-- **The graph reader agrees**: a total value approximated by `dev` is the recogniser's number. -/
theorem agree_graph {Δ : Ctx} {δ : PEnv Δ} {c : Ty} {t : Tm Δ c} {v : Val c} {d : SumView Δ}
    (hd : sumView? t = some d) (hv : Total v) (h : Cleap.Source.Le v (dev t δ).enc) :
    ∃ s n, linVal δ.enc d.ts = some s ∧ v.num? = some n ∧ (n : Int) = s + d.k :=
  sumView?_sound t v d hd hv ((derives_iff_dev t (agree_det t d hd) δ v).mpr h)

/-- Terms over `y` (private, position 0) and two public numbers: `y`, `y + p`, `p + y`, `y + 1`,
`y + y`, `p + q`, and the mutant `addM y p`, whose step drops the successor. -/
def terms : List (Tm [.nat, .nat, .nat] .nat) :=
  let y : Tm [.nat, .nat, .nat] .nat := .var .here
  let p : Tm [.nat, .nat, .nat] .nat := .var (.there .here)
  let q : Tm [.nat, .nat, .nat] .nat := .var (.there (.there .here))
  [y, Tm.add y p, Tm.add p y, .succ y, Tm.add y y, Tm.add p q, Tm.addM y p]

/-- **What each reader reads**: the recogniser, the graph, the witness and the value reader. The
last two keep their own domain (an offset by a public variable); nobody reads the mutant. -/
theorem agree_domains :
    terms.map (fun t => (sumView? t).isSome) = [true, true, true, true, true, true, false] ∧
    terms.map (fun t => Tm.det t) = [true, true, true, true, true, true, false] ∧
    terms.map (fun t => WitnessLaw.pureRes WitnessLaw.isThere t) =
      [true, true, false, true, false, true, false] ∧
    terms.map (fun t => (ValRule.pre? (.cons (Val.ofNat 2) (.cons (Val.ofNat 4) .nil)) t (.ofNat 6)).isSome) =
      [true, true, false, true, false, true, false] := by
  decide +kernel

/-- **The value reader agrees**: at `y = 4`, `p = 2`, the value the recogniser gives has the preimage
4 for the terms with one `y`. -/
theorem agree_value :
    ValRule.pre? (.cons (Val.ofNat 2) (.cons (Val.ofNat 4) .nil))
      (Tm.add (.var .here) (.var (.there .here))) (.ofNat 6) = some (.point (Val.ofNat 4)) ∧
    (sumView? (Tm.add (.var (.here : Var [.nat, .nat, .nat] .nat)) (.var (.there .here)))).map (·.k) =
      some 0 := by
  decide +kernel

end Agreement

/-! ## X10: the fibre of a maximum, stated by the same type -/

/-- The fibres of `max y k` at `v`, one unknown `y`, public `k` at position 0: at `v = k`, `t` from 0
to `v`; above `k`, the point `v`; below, none. The ends are linear, and the case is on the value. -/
def maxFibre (k v : Nat) : List Fibre :=
  if v = k then [⟨.const 0, ⟨1, [], 0⟩, [(1, .const 0)]⟩]
  else if k < v then [⟨⟨1, [], 0⟩, ⟨1, [], 0⟩, [(1, .const 0)]⟩] else []

/-- **X10**: represents and reconstructs. -/
theorem max_fibre (k v y : Nat) :
    max y k = v ↔ ∃ F ∈ maxFibre k v, ∃ t : Int, F.Mem (ρ1 k) v t ∧ F.unknowns (ρ1 k) v t = [(y : Int)] := by
  unfold maxFibre
  split
  · simp only [List.mem_singleton, exists_eq_left, Fibre.Mem, Fibre.unknowns, End.eval, End.const, sumIx,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨fun h => ⟨y, by and_intros <;> omega⟩, fun h => by obtain ⟨t, h⟩ := h; omega⟩
  · split
    · simp only [List.mem_singleton, exists_eq_left, Fibre.Mem, Fibre.unknowns, End.eval, End.const,
        sumIx, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact ⟨fun h => ⟨y, by and_intros <;> omega⟩, fun h => by obtain ⟨t, h⟩ := h; omega⟩
    · exact ⟨fun h => absurd h (by omega), fun ⟨_, h, _⟩ => nomatch h⟩

/-- With both unknowns private, `max a b = v` has two segments, `(t, v)` and `(v, t)` for `t` from 0
to `v`: a list of fibres, each of this type. -/
def maxFibres : List Fibre :=
  [⟨.const 0, ⟨1, [], 0⟩, [(1, .const 0), (0, ⟨1, [], 0⟩)]⟩,
    ⟨.const 0, ⟨1, [], 0⟩, [(0, ⟨1, [], 0⟩), (1, .const 0)]⟩]
theorem max_fibres (a b v : Nat) :
    max a b = v ↔ ∃ F ∈ maxFibres, ∃ t : Int, F.Mem (.nil : Env []) v t ∧
      F.unknowns (.nil : Env []) v t = [(a : Int), (b : Int)] := by
  simp only [maxFibres, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Fibre.Mem, Fibre.unknowns, End.eval, End.const, sumIx, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  constructor
  · intro h
    rcases Nat.le_total a b with hab | hab
    · exact .inl ⟨a, by and_intros <;> omega⟩
    · exact .inr ⟨b, by and_intros <;> omega⟩
  · rintro (⟨t, h⟩ | ⟨t, h⟩) <;> omega

/-! ## Registration, rollback -/

@[logic] def regS : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> Cleap.Std.add a b

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regS public lo

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regS public lo

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regS rules [guardAtom, letFree, outsideImage, fibreCover]

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regS rules [guardAtom, letFree, outsideImage, fibreCover]

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M5Tests.t1_status' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_status
/--
info: 'Cleap.Bridge.M5Tests.t3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t3
/--
info: 'Cleap.Bridge.M5Tests.t3_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t3_excluded
/--
info: 'Cleap.Bridge.M5Tests.h3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms h3
/--
info: 'Cleap.Bridge.M5Tests.h4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms h4
/--
info: 'Cleap.Bridge.M5Tests.t4_status' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t4_status
/--
info: 'Cleap.Bridge.M5Tests.agree_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms agree_witness
/--
info: 'Cleap.Bridge.M5Tests.agree_graph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms agree_graph
/--
info: 'Cleap.Bridge.M5Tests.max_fibre' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms max_fibre
/--
info: 'Cleap.Bridge.M5Tests.max_fibres' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms max_fibres
/--
info: 'Cleap.Bridge.M5Client.sum2.graph_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sum2.graph_iff
/--
info: 'Cleap.Bridge.M5Client.sum2.witness?_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sum2.witness?_complete
/--
info: 'Cleap.Bridge.SumFibre.fibre?_represents' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumFibre.fibre?_represents
/--
info: 'Cleap.Bridge.SumFibre.fibre?_reconstructs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumFibre.fibre?_reconstructs
/--
info: 'Cleap.Bridge.SumFibre.cover?_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.SumFibre.cover?_iff

end Cleap.Bridge.M5Tests
