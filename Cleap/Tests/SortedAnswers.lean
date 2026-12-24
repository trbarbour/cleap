import Cleap.Tests.OpenAnswer
import KicsLean.SortCounterexample
import KicsLean.SortedAnswers
import KicsLean.SortedUnify
import Cleap.Meta.AuditChecks
open Cleap.Std (N)

/-!
# Cleap.Tests.SortedAnswers: the well-typed relation (step N2a)

doc/REVIEW-63-79.md §1 asks that the public meaning of a typed query range over coherent
valuations that are **well-typed** by its context; doc/reports/REPORT-N2.md. Tests:

* **T1, wrong context.** A number hole under a context that says Boolean: the raw relation
  answers 1, the well-typed one does not (a Boolean tree never decodes to 1), and still answers 0.
* **T2, mixed alias.** A valuation that gives a number root and a Boolean root the same tree
  is well-typed, but no alias between them is compatible (`AliasOK` fails): well-typedness alone does
  not decide alias compatibility.
* **T3, unused root.** A raw witness may put an ill-typed tree at a root the program never
  reads. It is not well-typed, but its repair is, and the answer survives (`answers_iff_raw`).
* **T4, `positive`.** The generated query `(x =:= succ y) &> x` answers exactly the positive
  numbers under its generated context, with the well-typed witness `σP n`.
* **T5, transport.** `Conserves` for a generated type by transport, and conservation for a
  generated query with no `=:=`.
* **T6, atom-free agreement.** Without atom guards the well-typed and the joint relation agree.
* **T7, `=:=` by conservation (N2d).** `positive` is typed by its generated context
  (`N.L.unify_typed`, `N.L.ensureL_typed`), so its well-typed and raw answers agree with no
  witness.
* **M1, M2, ill-typed contexts are refused.** `positive` is not typed when its root `x` is
  declared Boolean; unifying a number hole with a branch site's hole is not typed.
* **T8, generated typing (N2d stage 1).** The generator proves `q.typed`, `q.ctx_flat` and
  `q.wellTyped_iff_raw` for plain queries: `anyN` (no `=:=`; the `Conserves` instance is now the
  generated `N.L.instConserves`), `positive` (cross-checked against T7), a Boolean query.
* **T9, `cyclic`.** The generated conservation carries `cyclic`'s emptiness to the well-typed
  relation.
* **M3, products.** A product query gets no typing, with its reason recorded.
* **T10, match sites (N2d stage 2).** A match on a free variable narrows it; the generated
  typing of the match site (`flipC.L.typed`, by induction on `Coin.L.TY`) makes the query typed
  and conserving.
* **M4, a mis-typed scrutinee.** Under a context that declares the narrowed root a number, the
  query is not typed: narrowing offers two constants where a number's second constructor has a
  field.
* **T11, terminology acceptance** (doc/TYPE-TERMINOLOGY.md). Zero and false: a well-typed
  valuation satisfies the raw alias between a number and a Boolean, but the map is not
  compatible. Positive control: two numbers sharing a code. The product counterexample still
  fails compatibility.
-/

namespace Cleap.Tests.SortedAnswers

open KicsLean

/-! ## Reference programs -/

abbrev x0 : ID := .prog [0]
abbrev x1 : ID := .prog [1]

/-- The query that is its one root: a number hole. -/
def P1 : Program KicsLean.N.L := fun _ _ => .hole x0

/-- Root `[0]` a number. -/
def ctxN : TypingCtx
  | [0] => some (.data .nat)
  | _ => none

/-- Root `[0]` a Boolean. -/
def ctxB : TypingCtx
  | [0] => some (.data .bool)
  | _ => none

/-- Root `[0]` a number, root `[1]` a Boolean. -/
def ctxNB : TypingCtx
  | [0] => some (.data .nat)
  | [1] => some (.data .bool)
  | _ => none

/-- Roots `[0]` and `[1]` numbers. -/
def ctxNN : TypingCtx
  | [0] => some (.data .nat)
  | [1] => some (.data .nat)
  | _ => none

theorem flat_ctxB : FlatCtx ctxB := by
  intro p a b h
  match p, h with
  | [0], h => cases h

theorem flat_ctxNN : FlatCtx ctxNN := by
  intro p a b h
  match p, h with
  | [0], h => cases h
  | [1], h => cases h

/-! ## T1: the wrong context drops 1 -/

/-- A root valuation: `[0] ↦ g`, the rest zero. -/
def σ0 (g : GTerm) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then g else .app 0 []

theorem t1_raw : KicsLean.answersRaw P1 1 :=
  ⟨0, σ0 (.app 1 [.app 0 []]), Valuation.ofRoots_coherent _, rfl⟩

/-- A Boolean tree is never the number 1. -/
theorem bool_ne_one {g : GTerm} (h : matchesTypeCode .bool g = true) : KicsLean.N.L.decode g ≠ some 1 := by
  match g, h with
  | .app 0 [], _ => decide
  | .app 1 [], _ => decide

theorem t1_wellTyped_not : ¬ KicsLean.answers ctxB P1 1 := by
  rintro ⟨n, σ, _, hs, hv⟩
  have hb : matchesTypeCode .bool (σ x0) = true := hs x0 .bool rfl
  have hd : KicsLean.N.L.decode (σ x0) = some 1 := by
    change Sem.ofOption (KicsLean.N.L.decode (σ x0)) = .value 1 at hv
    cases h : KicsLean.N.L.decode (σ x0) with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; cases hv; rfl
  exact bool_ne_one hb hd

theorem t1_wellTyped_zero : KicsLean.answers ctxB P1 0 := by
  refine ⟨0, σ0 (.app 0 []), Valuation.ofRoots_coherent _, ?_, rfl⟩
  refine wellTyped_ofRoots flat_ctxB fun p s h => ?_
  match p, h with
  | [0], h => cases h; rfl

/-- **T1.** The raw relation answers 1; under a Boolean context the well-typed one does not. The
program is not typed under that context (its hole is a number), so conservation does not
apply. -/
theorem t1 : KicsLean.answersRaw P1 1 ∧ ¬ KicsLean.answers ctxB P1 1 ∧ KicsLean.answers ctxB P1 0 :=
  ⟨t1_raw, t1_wellTyped_not, t1_wellTyped_zero⟩

/-! ## T2: a mixed alias is well-typed, not compatible -/

/-- Every ID is zero (and `false`). -/
def σZ : Valuation := fun _ => .app 0 []

theorem σZ_wellTyped : WellTypedValuation ctxNB σZ := by
  intro i s h
  have hF : FlatCtx ctxNB := by
    intro p a b h
    match p, h with
    | [0], h => cases h
    | [1], h => cases h
  rcases typeCodeOf_flat hF h with rfl | rfl <;> rfl

/-- **T2.** `σZ` gives both roots one tree and is well-typed, but the alias is not compatible. -/
theorem t2 : WellTypedValuation ctxNB σZ ∧ σZ x0 = σZ x1 ∧ ¬ AliasOK ctxNB x0 x1 := by
  refine ⟨σZ_wellTyped, rfl, ?_⟩
  rintro ⟨s, h0, h1⟩
  cases h0
  cases h1

/-! ## T3: an unused root -/

/-- A raw witness with an ill-typed tree at the unused root `[1]`. -/
def σU : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then .app 1 [.app 0 []] else if p = [1] then .app 7 [] else .app 0 []

theorem t3_raw : KicsLean.answersRaw P1 1 := ⟨0, σU, Valuation.ofRoots_coherent _, rfl⟩

theorem t3_illTyped : ¬ WellTypedValuation ctxNN σU := fun h => nomatch h x1 .nat rfl

theorem P1_typed (n : Nat) : TermTyping.Typed ctxNN (P1 n Supply.root) :=
  KicsLean.N.L.Typed.hole rfl

/-- **T3.** The raw witness is ill-typed; its repair is well-typed, keeps the read root and resets
the unused one, so the answer survives. -/
theorem t3 : KicsLean.answers ctxNN P1 1 ∧ repairV ctxNN σU x1 = .app 0 [] ∧
    repairV ctxNN σU x0 = σU x0 :=
  ⟨(answers_iff_raw flat_ctxNN P1_typed 1).2 t3_raw, rfl, rfl⟩

/-! ## T4: `positive` under its generated context -/


open Cleap.Tests Cleap.Tests.OpenAnswer in
/-- **T4.** Every positive number is a well-typed answer of `positive`, and nothing else is
(`OpenAnswer.wellTyped_answers_iff`). -/
theorem t4 (v : N) : KicsLean.answers positive.ctx positive.R.run v ↔ ∃ n, v = N.succ n :=
  wellTyped_answers_iff v

/-! ## T5: transport, and a generated query without `=:=` -/

open Cleap.Tests

/-- A generated query: a successor of a free number. -/
@[logic] def anyN : N :=
  let x : N := free
  N.succ x

theorem anyN_typed (n : Nat) : TermTyping.Typed anyN.ctx (anyN.R.run n Supply.root) :=
  show KicsLean.N.L.Typed anyN.ctx (.succ (.hole (.prog [0]))) from .succ (.hole rfl)

theorem anyN_flat : FlatCtx anyN.ctx := by
  intro p a b h
  simp only [anyN.ctx, anyN.ctxR] at h
  split at h
  · cases h
  · split at h <;> cases h

/-- **T5.** The generated query has the same well-typed and raw answers. -/
theorem t5 (v : N) : KicsLean.answers anyN.ctx anyN.R.run v ↔ KicsLean.answersRaw anyN.R.run v :=
  answers_iff_raw anyN_flat anyN_typed v

/-! ## T6: agreement with the joint relation without atoms -/

/-- **T6.** `P1` has no atom guard, so its well-typed and joint answers agree, under any context. -/
theorem t6 (S : TypingCtx) (v : Nat) : KicsLean.answers S P1 v ↔ answersA S P1 v :=
  KicsLean.N.L.answers_iff_answersA (fun _ => .hole) v

theorem t6_ctxNN : answersA ctxNN P1 1 := (t6 ctxNN 1).1 t3.1

/-! ## T7: `positive` by conservation (step N2d) -/

open Cleap.Tests.OpenAnswer in
/-- `positive` is typed by its generated context, at every fuel: the `=:=` guard is typed. -/
theorem positive_typed (n : Nat) :
    TermTyping.Typed positive.ctx (positive.R.run n Supply.root) := by
  show KicsLean.N.L.Typed positive.ctx (positive.L n Supply.root).toRef
  rw [toRef_positive]
  exact KicsLean.N.L.ensureL_typed (.hole rfl) n
    (KicsLean.N.L.unify_typed _ (.hole rfl) (.succ (.hole rfl)))

open Cleap.Tests.OpenAnswer in
theorem positive_flat : FlatCtx positive.ctx := by
  intro p a b h
  simp only [positive.ctx, positive.ctxR] at h
  repeat (first | (split at h) | cases h)

open Cleap.Tests.OpenAnswer in
/-- **T7.** Well-typed and raw answers of `positive` agree, by conservation alone. -/
theorem t7 (v : N) :
    KicsLean.answers positive.ctx positive.R.run v ↔ KicsLean.answersRaw positive.R.run v :=
  answers_iff_raw positive_flat positive_typed v

/-- `positive`'s context with the root `x` declared Boolean. -/
def ctxBad : TypingCtx
  | [0] => some (.data .bool)
  | [1] => some (.data .nat)
  | _ => none

open Cleap.Tests.OpenAnswer in
/-- **M1.** Under the wrong context `positive` is not typed: its result hole is a number. -/
theorem m1 : ¬ TermTyping.Typed ctxBad (positive.R.run 0 Supply.root) := by
  intro h
  change KicsLean.N.L.Typed ctxBad (positive.L 0 Supply.root).toRef at h
  rw [toRef_positive] at h
  cases h with
  | guard _ hx => cases hx with
    | hole h => cases h

/-- Root `[0]` a number, root `[1]` a branch site. -/
def ctxBr : TypingCtx
  | [0] => some (.data .nat)
  | [1] => some .branch
  | _ => none

/-- **M2.** Aliasing a number hole with a branch site's hole is not typed (`AliasOK` fails). -/
theorem m2 (s : Supply) :
    ¬ Bool.L.Typed ctxBr (unify s (KicsLean.N.L.hole x0) (KicsLean.N.L.hole x1)) := by
  intro h
  cases h with
  | guard hc _ =>
    obtain ⟨_, _, h1⟩ := hc _ (List.mem_singleton.mpr rfl)
    cases h1

/-! ## T8, T9, M3: generated typing (step N2d, stage 1) -/

/-- **T8.** The generated conservation of `anyN` agrees with T5's hand proof. -/
theorem t8_anyN (v : N) :
    KicsLean.answers anyN.ctx anyN.R.run v ↔ KicsLean.answersRaw anyN.R.run v :=
  anyN.wellTyped_iff_raw v

open Cleap.Tests.OpenAnswer in
/-- **T8.** `positive`'s generated typing, with `=:=`, states what T7 proves by hand. -/
theorem t8_positive (v : N) :
    KicsLean.answers positive.ctx positive.R.run v ↔ KicsLean.answersRaw positive.R.run v :=
  positive.wellTyped_iff_raw v

open Cleap.Tests.OpenAnswer in
/-- **T8.** The generated typing is T7's: the same statement at every fuel. -/
example (n : Nat) : TermTyping.Typed positive.ctx (positive.L n Supply.root) := positive.typed n

/-- A Boolean query: a free Boolean. -/
@[logic] def pickB : Bool :=
  let b : Bool := free
  b

/-- **T8.** A Boolean query is typed and conserving. -/
theorem t8_pickB (v : Bool) :
    KicsLean.answers pickB.ctx pickB.R.run v ↔ KicsLean.answersRaw pickB.R.run v :=
  pickB.wellTyped_iff_raw v

/-- info: anyN: typed: anyN.typed; conserving: anyN.wellTyped_iff_raw -/
#guard_msgs in #logic_typing anyN
/-- info: pickB: typed: pickB.typed; conserving: pickB.wellTyped_iff_raw -/
#guard_msgs in #logic_typing pickB

open Cleap.Tests.OpenAnswer in
/-- **T9.** `cyclic` has no well-typed answer: the generated conservation and R1's `cyclic`. -/
theorem t9 (v : N) : ¬ KicsLean.answers cyclic.ctx cyclic.R.run v := fun h =>
  cyclic_no_answer v ((cyclic.wellTyped_iff_raw v).1 h)

/-- A product query. -/
@[logic] def pairN : N × N :=
  let x : N := free
  (x, N.succ x)

-- **M3.** Since step P6 the owner's public module `Cleap.Std.Prod` exports the pair's instances with
-- the lift, so a pair result is typed here too (it was "not typed" while this module saw the lift
-- alone); it is not conserving, and the reason is recorded.
/--
info: pairN: typed: pairN.typed; not conserving: pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)
-/
#guard_msgs in #logic_typing pairN

/-! ## T10, M4: match sites (step N2d, stage 2) -/

/-- A two-constant type. -/
inductive Coin where
  | heads
  | tails
  deriving DecidableEq, Repr, Inhabited, Lifted

/-- A match on its argument. -/
@[logic] def flipC (c : Coin) : Coin := match c with | .heads => .tails | .tails => .heads

/-- The match narrows a free coin. -/
@[logic] def flipFree : Coin := let x : Coin := free; flipC x

/-- info: flipC: typed: flipC.L.typed; not conserving: not a query -/
#guard_msgs in #logic_typing flipC
/-- info: flipFree: typed: flipFree.typed; conserving: flipFree.wellTyped_iff_raw -/
#guard_msgs in #logic_typing flipFree

/-- **T10.** The narrowing query's well-typed and raw answers agree, by generated typing. -/
theorem t10 (v : Coin) :
    KicsLean.answers flipFree.ctx (fun n s => flipFree.L n s) v ↔
      KicsLean.answersRaw (fun n s => flipFree.L n s) v :=
  flipFree.wellTyped_iff_raw v

/-- `flipFree`'s root declared a number. -/
def ctxNat : TypingCtx
  | [0] => some (.data .nat)
  | _ => none

/-- **M4.** Under `ctxNat` the query is not typed: a number's constructor `succ` has a field,
and the narrowing choice offers two constants. -/
theorem m4 : ¬ TermTyping.Typed ctxNat (flipFree.L 1 Supply.root) := by
  intro h
  have h' := Coin.L.TY_of_typed h
  simp only [flipFree.L, flipC.L] at h'
  cases h' with
  | choice hc _ =>
    obtain ⟨fs, hfs, hlen⟩ := hc 1 0 rfl
    cases hfs
    cases hlen

/-! ## T11: the terminology acceptance examples (doc/TYPE-TERMINOLOGY.md) -/

/-- The map `x0 ↦ alias x1`. -/
def Dxy : DecisionMap := [(x0, .alias x1)]

/-- `σZ` satisfies the raw alias: both IDs get the same tree. -/
theorem σZ_sat : σZ ⊨ Dxy := by
  intro e he
  cases he with
  | head => decide
  | tail _ h => cases h

/-- **T11, zero and false (D39 and D28 apart).** With `x0` a number and `x1` a Boolean, both
encoded `app 0 []`: the valuation is well-typed and satisfies the raw alias, but the map is not
compatible, because no type code is common to both IDs. -/
theorem t11_zero_false :
    WellTypedValuation ctxNB σZ ∧ (σZ ⊨ Dxy) ∧ ¬ AliasOK ctxNB x0 x1 ∧ ¬ Compatible ctxNB Dxy :=
  ⟨σZ_wellTyped, σZ_sat, t2.2.2, fun h => t2.2.2 (h _ (List.mem_singleton_self _))⟩

/-- **T11, positive control.** Two numbers sharing one type code and one value: the valuation
is well-typed, satisfies the alias, and the map is compatible. -/
theorem t11_same_code :
    WellTypedValuation ctxNN σZ ∧ (σZ ⊨ Dxy) ∧ AliasOK ctxNN x0 x1 ∧ Compatible ctxNN Dxy := by
  refine ⟨?_, σZ_sat, ⟨.nat, rfl, rfl⟩, compatibleB_sound (by decide)⟩
  intro i s h
  rcases typeCodeOf_flat flat_ctxNN h with rfl | rfl <;> rfl

/-- **T11, the product counterexample** still fails compatibility (`SortCounterexample.x4`). -/
theorem t11_product : ¬ Compatible SortCounterexample.Γx SortCounterexample.D :=
  SortCounterexample.x4.2

/-! ## Axioms -/

/--
info: audit: 212 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 212 none; 709 generated proofs, structural, executable, profiles: 232 none, 477 propext + Quot.sound
-/
#guard_msgs in
#audit_generated
/-- info: 'Cleap.Tests.SortedAnswers.t1' depends on axioms: [propext] -/
#guard_msgs in #print axioms t1
/-- info: 'Cleap.Tests.SortedAnswers.t2' does not depend on any axioms -/
#guard_msgs in #print axioms t2
/-- info: 'Cleap.Tests.SortedAnswers.t3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t3
/-- info: 'Cleap.Tests.SortedAnswers.t4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t4
/-- info: 'Cleap.Tests.SortedAnswers.t5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t5
/-- info: 'Cleap.Tests.SortedAnswers.t6' depends on axioms: [propext] -/
#guard_msgs in #print axioms t6
/-- info: 'Cleap.Tests.SortedAnswers.t7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t7
/-- info: 'Cleap.Tests.SortedAnswers.m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m1
/-- info: 'Cleap.Tests.SortedAnswers.m2' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2
/-- info: 'Cleap.Tests.SortedAnswers.t8_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t8_positive
/-- info: 'Cleap.Tests.SortedAnswers.t9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t9
/-- info: 'Cleap.Tests.SortedAnswers.t10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t10
/-- info: 'Cleap.Tests.SortedAnswers.m4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m4
/-- info: 'Cleap.Tests.SortedAnswers.t11_zero_false' does not depend on any axioms -/
#guard_msgs in #print axioms t11_zero_false
/-- info: 'Cleap.Tests.SortedAnswers.t11_same_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t11_same_code
/-- info: 'Cleap.Tests.SortedAnswers.t11_product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t11_product

end Cleap.Tests.SortedAnswers
