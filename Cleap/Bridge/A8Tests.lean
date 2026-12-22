import Audit.Registration
import Cleap.Bridge.AddRefRec
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Tests.Basic

/-!
# Cleap.Bridge.A8Tests: the tests of step A8

doc/TASK-A8.md: an unknown that is never used, and a recursion that steps by two. The rules are in
`Cleap.Bridge.A8Unused` and `Cleap.Bridge.A8RecTwo`, the source term in `Cleap.Source.RecursionTwo`.

* **H1, T1, T2.** An unused private unknown leaves the statement and stays allocated; an unused public
  input stays in the interface; an unknown a guard or one arm reads is used.
* **H3, T3.** `half`, through the public commands: at numbers, at undefined numbers, at a hole.
* **T4.** Mutants of the encoding and of the program differ at a named number.
* **T5** (Z7). The shapes refused, each with its message.
-/

open Cleap.Source (Tm Val Total Env Derives Le Iter Iter2 Obs rec2_iff iter2_half half_iff)
open Cleap.Bridge.Graph (numGraph CandRep LateRep Dom iface)

set_option linter.unusedVariables false

namespace Cleap.Bridge.A8Tests

open Cleap.Std

/-! ## An unknown that is never used (H1, T1) -/

/-- Not used at all. -/
@[logic] def un : N := let x : N := free; let y : N := free; x
/-- Two unused, around one that is used. -/
@[logic] def two : N := let y : N := free; let x : N := free; let z : N := free; atom!(1 ≤ x) &> x
/-- An unused one between two used ones. -/
@[logic] def mid : N := let x : N := free; let y : N := free; let z : N := free; atom!(z ≤ x) &> z
/-- Read only by a binding that nothing reads. -/
@[logic] def chain : N := let x : N := free; let y : N := free; let z : N := .succ y; x
/-- An unused unknown inside the value of a binding that is read: the value's own unknown stays. -/
@[logic] def inner : N :=
  let x : N := (let u : N := free; let y : N := free; .succ y)
  let z : N := free
  atom!(z ≤ x) &> x
/-- Used by a guard only: used (Z4). -/
@[logic] def guardOnly : N := let x : N := free; let y : N := free; atom!(y ≤ x) &> x
/-- Used under one arm only: used. -/
@[logic] def arm : N := let x : N := free; let y : N := free; match x with | .zero => y | .succ p => p

/--
info: Cleap.Bridge.A8Tests.un.cmpF: 8 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.A7Rules.Demandless.of_unneeded ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.A8Tests.un.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.A8Unused.Snd.letUnread ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing un
/--
info: #logic_graph Cleap.Bridge.A8Tests.un: public input x : N; private bindings: free y
observation: the result, of type N
un.graph: the graph, relating each public input to the results it admits
un.graph_iff: at the input x, the result v is in the graph exactly when v = Val.ofNat x (`y` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph un public x
#guard_msgs (drop info) in
#logic_graph_sound un
#guard_msgs (drop info) in
#logic_graph_covers un
#guard_msgs (drop info) in
#logic_derive_claims un

/-- **H1 at a query**, through the public assembler: the results of `un` at the input `n` are those of
its body, `n` alone. -/
theorem un_sound (n : Nat) (σ : KicsLean.Valuation) (v : Val .nat)
    (hn : PVal.gval (σ (.prog un.pub)) = Val.ofNat n) (h : CandRep un.ctx un.L scalarView σ v) :
    v = Val.ofNat n := (un.graph_iff n v).mp (un.soundAt n σ v hn h)

/--
info: #logic_graph Cleap.Bridge.A8Tests.two: public input x : N; private bindings: free y, z
observation: the result, of type N
two.graph: the graph, relating each public input to the results it admits
two.graph_iff: at the input x, the number v is in the graph exactly when 1 ≤ x ∧ v = x (`y`, `z` are never used: their types have values, so they leave the statement)
-/
#guard_msgs in
#logic_graph two public x
#guard_msgs (drop info) in
#logic_graph_sound two
#guard_msgs (drop info) in
#logic_graph_covers two

/--
info: #logic_graph Cleap.Bridge.A8Tests.mid: public input x : N; private bindings: free y, z
observation: the result, of type N
mid.graph: the graph, relating each public input to the results it admits
mid.graph_iff: at the input x, the number v is in the graph exactly when ∃ z, z ≤ x ∧ v = z (on numbers: nested existentials in binding order, one per private binder: z; step G9.1) (`y` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph mid public x
#guard_msgs (drop info) in
#logic_graph_sound mid
/-- **Z3**: `y` is still allocated, at root `[1]`, and `z` keeps root `[2]`. -/
example : mid.ctx [0] = some (.data .nat) ∧ mid.ctx [1] = some (.data .nat) ∧
    mid.ctx [2] = some (.data .nat) := ⟨rfl, rfl, rfl⟩
/-- The program's holes, with their roots: `x` at `[0]`, `z` at `[2]`. -/
example (n : Nat) : mid.T n = KicsLean.ensure.L n
    (KicsLean.linAtom (Cleap.Supply.site 3 .root) .le
      [(1, .hole (.prog [2])), (-1, .hole (.prog [0]))] 0) (.hole (.prog [2])) := rfl

#guard_msgs (drop info) in
#logic_pairing inner
#guard_msgs (drop info) in
#logic_derive_claims inner
/-- `u` keeps its root `[0]`; the target reads the holes of `y` at `[1]` and of `z` at `[2]`. -/
example : inner.ctx [0] = some (.data .nat) := rfl
example (n : Nat) : inner.T n = KicsLean.ensure.L n
    (KicsLean.linAtom (Cleap.Supply.site 3 .root) .le
      [(1, .hole (.prog [2])), (-1, .succ (.hole (.prog [1])))] 0) (.succ (.hole (.prog [1]))) := rfl

/--
info: #logic_graph Cleap.Bridge.A8Tests.chain: public input x : N; private bindings: free y; deterministic z
observation: the result, of type N
chain.graph: the graph, relating each public input to the results it admits
chain.graph_iff: at the input x, the result v is in the graph exactly when v = Val.ofNat x (`y` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph chain public x

/--
info: #logic_graph Cleap.Bridge.A8Tests.guardOnly: public input x : N; private bindings: free y
observation: the result, of type N
guardOnly.graph: the graph, relating each public input to the results it admits
guardOnly.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, y ≤ x ∧ v = Val.ofNat x (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph guardOnly public x
/--
info: Cleap.Bridge.A8Tests.arm.cmpF: 13 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×3
Cleap.Bridge.A8Tests.arm.snd: 8 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×3
reference forms: [Cleap.Bridge.A8Tests.arm.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing arm

/-! ### T2: an unused public input -/

/-- `x` is public and unused: it stays in the interface, and the graph holds at every value of it. -/
@[logic] def pub : N := let x : N := free; let y : N := free; N.succ y
/--
info: #logic_graph Cleap.Bridge.A8Tests.pub: public input x : N; private bindings: free y
observation: the result, of type N
pub.graph: the graph, relating each public input to the results it admits
pub.graph_iff: at the input x, the number v is in the graph exactly when 1 ≤ v (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
pub.exists_iff: at the input x, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); pub.endpoint_mem: there the result 1 is one
-/
#guard_msgs in
#logic_graph pub public x
#guard_msgs (drop info) in
#logic_graph_sound pub
example : pub.pubs.length = 1 := rfl
example (n v : Nat) : numGraph pub.body n (Val.ofNat v) ↔ 1 ≤ v := pub.graph_iff n v

/-! ### A result that is a pair -/

@[logic] def pair : N × N := let x : N := free; let y : N := free; (x, x)
#guard_msgs (drop info) in
#logic_pair_source pair
/--
info: #logic_graph Cleap.Bridge.A8Tests.pair: public input x : N; private bindings: free y
observation: the result, of type N × N
pair.graph: the graph, relating each public input to the results it admits
pair.graph_iff: at the input x, the result v is in the graph exactly when v = Val.pair (Val.ofNat x) (Val.ofNat x) (`y` is never used: its type has a value, so it leaves the statement)
-/
#guard_msgs in
#logic_graph pair public x
#guard_msgs (drop info) in
#logic_graph_sound pair
#guard_msgs (drop info) in
#logic_graph_covers pair

/-! ### What stays refused, by name (Z1) -/

/-- A number query pairs numbers: an unread pair is refused. -/
@[logic] def unPair : N := let x : N := free; let p : N × N := free; x
/--
error: #logic_pairing: `p` is never used, and its type `N ×
  N` is not a number: a number query is paired only when each of its unread bindings is a number. Remove the binding
-/
#guard_msgs in
#logic_pairing unPair
/-- An unread binding of a type the pair readers have no hole for. -/
@[logic] def unNest : N × N := let x : N := free; let p : N × (N × N) := free; (x, x)
/--
error: #logic_pair_source: `p` is never used, and its type is not one of the table's ([Cleap.Bridge.Bit.L,
 Cleap.Std.N.L], and a pair of numbers)
-/
#guard_msgs in
#logic_pair_source unNest

/-! ## A recursion that steps by two (H3, T3) -/

@[logic] def half : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (half n)
@[logic] def halfQ : N := let x : N := free; half x

example : source% halfQ = .let_ .free (Tm.half (.var .here)) := rfl
/--
info: halfQ := let x := free; rec2 x (0) (0) (fun n r => r + 1)
-/
#guard_msgs in
#logic_print halfQ
/--
info: Cleap.Bridge.A8Tests.halfQ.cmpF: 17 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.A8RecTwo.CmpF.rec2 ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×2, Cleap.Bridge.PairComplete.Supp.zero ×2, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×1
Cleap.Bridge.A8Tests.halfQ.snd: 8 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.A8RecTwo.Snd.rec2 ×1, Cleap.Bridge.PairSound.Snd.var ×2, Cleap.Bridge.PairSound.Snd.nzero ×2, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.A8Tests.half.toRef_rec]
-/
#guard_msgs in
#logic_pairing halfQ
/--
info: #logic_derive_claims Cleap.Bridge.A8Tests.halfQ:
  certified: halfQ.certified
  sound: halfQ.sound
  covered: halfQ.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: halfQ.correct
-/
#guard_msgs in
#logic_derive_claims halfQ
/--
info: #logic_graph Cleap.Bridge.A8Tests.halfQ: public input x : N; private bindings: none
observation: the result, of type N
halfQ.graph: the graph, relating each public input to the results it admits
Cleap.Bridge.A8Tests.halfQ.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a recursion other than addition (`recNat` whose step is not the successor of the recursive result)); the claims stay over the source term
-/
#guard_msgs in
#logic_graph halfQ public x
#guard_msgs (drop info) in
#logic_graph_sound halfQ
#guard_msgs (drop info) in
#logic_graph_covers halfQ

/-- **The graph of `half`**, by the direct recursion: at the number `n`, the number `n / 2`. -/
theorem halfQ_graph (n k : Nat) : numGraph halfQ.body n (Val.ofNat k) ↔ k = n / 2 := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨m, hm, rfl⟩ := half_iff.mp h
    rw [Cleap.Source.Val.ofNat_injective (Total.le_eq (Total.ofNat m) (Derives.var_iff.mp hm))]
  · rintro rfl
    exact ⟨Total.ofNat _, half_iff.mpr ⟨n, .var (Le.refl _), rfl⟩⟩

/-- **H3, soundness**: what the search of `half x` finds at the input `n` is `n / 2`. -/
theorem h3_sound (n k : Nat) (σ : KicsLean.Valuation)
    (hn : PVal.gval (σ (.prog halfQ.pub)) = Val.ofNat n)
    (h : CandRep halfQ.ctx halfQ.L scalarView σ (Val.ofNat k)) : k = n / 2 :=
  (halfQ_graph n k).mp (halfQ.soundAt n σ _ hn h)
/-- **H3, coverage**: it finds that number. -/
theorem h3_covers (n : Nat) :
    ∃ σ, Dom halfQ.ctx (iface halfQ.pub) σ ∧ σ (.prog halfQ.pub) = KicsLean.num n ∧
      LateRep halfQ.ctx defaultSchedule halfQ.L scalarView σ (Val.ofNat (n / 2)) :=
  halfQ.coversAt n _ ((halfQ_graph n _).mpr rfl)

/-! ### At numbers and at undefined numbers -/

@[logic] def h0 : N := half N.zero
@[logic] def h1 : N := half (N.succ N.zero)
@[logic] def h2 : N := half (N.succ (N.succ N.zero))
@[logic] def h3 : N := half (N.succ (N.succ (N.succ N.zero)))
@[logic] def h4 : N := half (N.succ (N.succ (N.succ (N.succ N.zero))))
@[logic] def h5 : N := half (N.succ (N.succ (N.succ (N.succ (N.succ N.zero)))))
#guard Cleap.Tests.answersAre (h0.L 4) ([N.zero] : List N)
#guard Cleap.Tests.answersAre (h1.L 4) ([N.zero] : List N)
#guard Cleap.Tests.answersAre (h2.L 4) ([N.succ N.zero] : List N)
#guard Cleap.Tests.answersAre (h3.L 4) ([N.succ N.zero] : List N)
#guard Cleap.Tests.answersAre (h4.L 4) ([N.succ (N.succ N.zero)] : List N)
#guard Cleap.Tests.answersAre (h5.L 4) ([N.succ (N.succ N.zero)] : List N)
#guard_msgs (drop info) in
#logic_pairing h5

@[logic] def f0 : N := half Logic.failed
@[logic] def f1 : N := half (N.succ Logic.failed)
@[logic] def f2 : N := half (N.succ (N.succ Logic.failed))
/-- `half (succ (succ failed))` is a successor: a match that ignores its predecessor sees it. -/
@[logic] def f2s : N := match half (N.succ (N.succ Logic.failed)) with | .zero => N.zero | .succ _ => N.succ N.zero
@[logic] def f1s : N := match half (N.succ Logic.failed) with | .zero => N.zero | .succ _ => N.succ N.zero
#guard Cleap.Tests.answersAre (f0.L 4) ([] : List N)
#guard Cleap.Tests.answersAre (f1.L 4) ([] : List N)
#guard Cleap.Tests.answersAre (f2.L 4) ([] : List N)
#guard Cleap.Tests.answersAre (f2s.L 4) ([N.succ N.zero] : List N)
#guard Cleap.Tests.answersAre (f1s.L 4) ([] : List N)
#guard_msgs (drop info) in
#logic_pairing f0
#guard_msgs (drop info) in
#logic_pairing f1
#guard_msgs (drop info) in
#logic_pairing f2
#guard_msgs (drop info) in
#logic_pairing f2s
example {v : Val .nat} : Derives .nil (source% f0) v ↔ v = .bot := by
  refine ⟨fun h => ?_, fun h => h ▸ .bot⟩
  obtain ⟨_, hu, h⟩ := Derives.let_iff.mp h
  cases Derives.failed_iff.mp hu
  obtain ⟨n, hn, h⟩ := rec2_iff.mp h
  cases Le.bot_iff.mp (Derives.var_iff.mp hn)
  cases h; rfl

/-! ### A shared unknown read again, and holes -/

/-- `x` is read by `half`, by the guards, and once more in the result. -/
@[logic] def shared : N := let x : N := free; let y := half x; atom!(3 ≤ x) &> atom!(x ≤ 4) &> add x y
/-- A hole two levels down. -/
@[logic] def deep : N := let x : N := free; half (N.succ (N.succ x))
/-- Two steps by two, one in the other. -/
@[logic] def quarter : N := let x : N := N.succ (N.succ (N.succ (N.succ N.zero))) <|> free; half (half x)
#guard_msgs (drop info) in
#logic_pairing shared
#guard_msgs (drop info) in
#logic_derive_claims shared
#guard_msgs (drop info) in
#logic_pairing deep
#guard_msgs (drop info) in
#logic_derive_claims deep
/--
info: Cleap.Bridge.A8Tests.quarter.cmpF: 53 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×6, Cleap.Bridge.PairCompleteF.Cmp.toF ×8, Cleap.Bridge.PairComplete.Cmp.nzero ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairGenRules.Supp.choice2 ×1, Cleap.Bridge.PairComplete.Supp.succ ×7, Cleap.Bridge.PairComplete.Supp.zero ×7, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.A8RecTwo.CmpF.rec2 ×2, Cleap.Bridge.PairComplete.Cmp.var ×4, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.A8RecTwo.Supp.rec2L ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.A8RecTwo.rec2L_mono_all ×2
Cleap.Bridge.A8Tests.quarter.snd: 21 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.succ ×6, Cleap.Bridge.PairSound.Snd.nzero ×5, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.A8RecTwo.Snd.rec2 ×2, Cleap.Bridge.PairSound.Snd.var ×4
reference forms: [Cleap.Bridge.A8Tests.half.toRef_rec]
-/
#guard_msgs in
#logic_pairing quarter

/-! ### A fixed parameter, on either side; an unused unknown beside the call; a matched number -/

@[logic] def stepL : N → N → N
  | .zero, y => y | .succ .zero, y => .succ y | .succ (.succ n), y => .succ (stepL n y)
@[logic] def stepR : N → N → N
  | y, .zero => y | y, .succ .zero => .succ y | y, .succ (.succ n) => .succ (stepR y n)
@[logic] def paramL : N := let x : N := free; let z : N := free; let y : N := N.zero <|> N.succ N.zero; stepL x y
@[logic] def paramR : N := let x : N := free; let y : N := free; stepR y x
/-- `half` in a branch, where the number matched is read again (step A6): the term is refined, and the
recursion is recognised in it (`foldRecTwo`). -/
@[logic] def refined : N := let x : N := free; match x with | .zero => x | .succ p => stepL p x
#guard_msgs (drop info) in
#logic_pairing paramL
#guard_msgs (drop info) in
#logic_derive_claims paramL
#guard_msgs (drop info) in
#logic_pairing paramR
#guard_msgs (drop info) in
#logic_derive_claims paramR
#guard_msgs (drop info) in
#logic_pairing refined
#guard_msgs (drop info) in
#logic_derive_claims refined

/-! ## T4: mutants -/

/-- The step computes the next result from the second of the pair, not from the first. -/
def pStepSnd {c : Cleap.Source.Ty} {Γ : Cleap.Source.Ctx} (f : Tm (c :: .nat :: Γ) c) :
    Tm (.pair c c :: .nat :: Γ) (.pair c c) :=
  .pair (.snd (.var .here)) (.let_ (.snd (.var .here)) (f.rename Cleap.Source.twoRen))
/-- `half` with that step. -/
def halfSnd (s : Tm [] .nat) : Tm [] .nat :=
  .fst (.recNat s (.pair .nzero .nzero) (pStepSnd (.succ (.var .here))))
/-- **It differs at 3**, where it derives 2 and `half` derives 1 alone. -/
theorem halfSnd_three : Derives .nil (halfSnd (Val.ofNat 3).quote) (Val.ofNat 2) ∧
    ¬ Derives .nil (Tm.half (Val.ofNat 3).quote) (Val.ofNat 2) := by
  constructor
  · have z : Derives .nil (.pair .nzero .nzero : Tm [] _) (.pair .nzero .nzero) := .pair .nzero .nzero
    have s (u : Val .nat) (a b : Val .nat) :
        Derives (.cons (.pair a b) (.cons u .nil)) (pStepSnd (.succ (.var .here)))
          (.pair b (.succ b)) :=
      .pair (Derives.snd_iff.mpr (.inr (.var (.pair .bot (Le.refl _)))))
        (Derives.let_iff.mpr ⟨b, Derives.snd_iff.mpr (.inr (.var (.pair .bot (Le.refl _)))),
          .succ (.var (Le.refl _))⟩)
    have h := Derives.recNat_iff.mpr ⟨Val.ofNat 3, Derives.quote_iff.mpr (Le.refl _),
      .succ (.succ (.succ (.zero z) (s _ _ _)) (s _ _ _)) (s _ _ _)⟩
    exact Derives.fst_iff.mpr (.inr (h.mono (.pair (Le.refl _) .bot)))
  · intro h
    obtain ⟨m, hm, e⟩ := half_iff.mp h
    cases Cleap.Source.Val.ofNat_injective (Total.le_eq (Total.ofNat m) (Derives.quote_iff.mp hm))
    cases e

/-- The number modulo two: its two starting results differ. -/
@[logic] def parity : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => parity n
@[logic] def parityQ : N := let x : N := free; parity x
#guard_msgs (drop info) in
#logic_pairing parityQ

/-- `parity` with the starting pair exchanged. -/
def paritySwap (s : Tm [] .nat) : Tm [] .nat :=
  .fst (.recNat s (.pair (.succ .nzero) .nzero) (Cleap.Source.pStep (.var .here)))
/-- **It differs at 0**, where it derives 1. -/
theorem paritySwap_zero : Derives .nil (paritySwap .nzero) (Val.ofNat 1) ∧
    ¬ Derives .nil (Tm.rec2 .nzero .nzero (.succ .nzero) (.var .here) : Tm [] .nat) (Val.ofNat 1) := by
  constructor
  · exact Derives.fst_iff.mpr (.inr (Derives.recNat_iff.mpr
      ⟨.nzero, .nzero, .zero (.pair (.succ .nzero) .bot)⟩))
  · intro h
    obtain ⟨n, hn, h⟩ := rec2_iff.mp h
    cases h with
    | zero h => cases h
    | one => cases hn
    | succ => cases hn

/-! A program with its two alternatives exchanged, and one whose step looks one below, are refused
against the terms they aren't. -/

@[logic] def swapped : N → N
  | .zero => .succ .zero | .succ .zero => .zero | .succ (.succ n) => swapped n
namespace MutSwap
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  swapped.L lvl (KicsLean.NonDet.hole (Cleap.Supply.idAt 0 s))
end MutSwap
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.zero
but the program has
  KicsLean.N.L.zero.succ
the prediction of the source subterm at [1, 1]:
  Tm.nzero
-/
#guard_msgs in
#logic_pairing MutSwap from parityQ

/-! ## T5: the shapes refused (Z7) -/

/-! A call one below the parameter, alone or with one two below, is refused by the lifter, before the
reader sees it: its two mutually recursive levels have no structural recursion there. Lean's message
goes on with advice that the repository's keyword check forbids in a source, so only its head is
pinned. -/

/-- Elaborate the command, undo it, and report the first two lines of each message it logs. -/
elab "#message_heads " c:command : command => do
  let s ← get
  modify ({ · with messages := {} })
  Lean.Elab.Command.elabCommandTopLevel c
  let msgs := (← get).messages.toList
  set s
  for m in msgs do
    let text ← m.data.toString
    Lean.logInfo ("\n".intercalate ((text.splitOn "\n").take 2))

/--
info: fail to show termination for
  Cleap.Bridge.A8Tests.below.G
-/
#guard_msgs in
#message_heads @[logic] def below : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (below (.succ n))
/--
info: fail to show termination for
  Cleap.Bridge.A8Tests.fib.G
-/
#guard_msgs in
#message_heads @[logic] def fib : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => add (fib n) (fib (.succ n))
/-- Four alternatives. -/
@[logic] def third : N → N
  | .zero => .zero | .succ .zero => .zero | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ n)) => .succ (third n)
@[logic] def thirdQ : N := let x : N := free; third x
/--
error: source%: the recursion's `match` inspects its recursive parameter below `n.succ.succ` (four alternatives or more), which is not in the fragment: a recursion has the alternatives `N.zero` and `n.succ`, or `N.zero`, `N.zero.succ` and `n.succ.succ`
  match x✝ with
  | N.zero => N.zero
  | N.zero.succ => N.zero
  | N.zero.succ.succ => N.zero
  | n.succ.succ.succ => (LogicSkel.Cleap.Bridge.A8Tests.third n).succ
-/
#guard_msgs in
#logic_pairing thirdQ
/-- Another argument changes. -/
@[logic] def moves : N → N → N
  | .zero, y => y | .succ .zero, y => y | .succ (.succ n), y => moves n (.succ y)
@[logic] def movesQ : N := let x : N := free; let y : N := free; moves x y
/--
error: source%: the recursive call must be on `n`, two below, with the other parameters unchanged
  LogicSkel.Cleap.Bridge.A8Tests.moves n y.succ
-/
#guard_msgs in
#logic_pairing movesQ
/-- Two calls at `n`: they would share one result in the term, and each makes its own choices. -/
@[logic] def twice : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => add (twice n) (twice n)
@[logic] def twiceQ : N := let x : N := free; twice x
/--
error: source%: a recursion with 2 recursive calls is not in the fragment (exactly one)
  LogicSkel.Cleap.Std.add (LogicSkel.Cleap.Bridge.A8Tests.twice n) (LogicSkel.Cleap.Bridge.A8Tests.twice n)
-/
#guard_msgs in
#logic_pairing twiceQ

/-! ## Positions in a recursion that steps by two

A message names a position of the source term; a refined term's positions are found in constructors
(`unfoldPath`), and come back (`foldPath`). -/

/-- A term with the recursion one level down. -/
def halfPlus : Tm [] .nat := .succ (Tm.half .nzero)
/-- Whether each part of `Tm.rec2`, and the step's own subterm, comes back from its position in
constructors. -/
def pathsBack : Lean.MetaM Bool := do
  let e := Lean.mkConst ``halfPlus
  [[0], [0, 0], [0, 1], [0, 2], [0, 3], [0, 3, 0]].allM fun p => do
    let q ← Cleap.Meta.PairGen.unfoldPath e p
    return (← Cleap.Meta.PairGen.foldPath e q.reverse) == p.reverse
/-- info: true -/
#guard_msgs in #eval pathsBack

/-! ## Registration and rollback

`#logic_pairing` generates `f.toRef_rec` for a recursion with three alternatives. -/

@[logic] def regF : N → N
  | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ n) => .succ (.succ (regF n))
@[logic] def regQ : N := let y : N := free; let x : N := free; regF x
/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regQ public x
#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regQ public x
#guard_msgs (drop info) in #check @regF.toRef_rec

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.A8Tests.un_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms un_sound
/--
info: 'Cleap.Bridge.A8Tests.h3_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_sound
/--
info: 'Cleap.Bridge.A8Tests.h3_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_covers
/--
info: 'Cleap.Bridge.A8Tests.halfQ.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms halfQ.correct
/--
info: 'Cleap.Bridge.A8Tests.refined.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms refined.correct
/--
info: 'Cleap.Bridge.A8Tests.halfSnd_three' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms halfSnd_three
/--
info: 'Cleap.Bridge.A8Tests.paritySwap_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms paritySwap_zero

end Cleap.Bridge.A8Tests
