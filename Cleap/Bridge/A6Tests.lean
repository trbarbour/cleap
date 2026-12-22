import Cleap.Bridge.A5Fixtures
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.A6Tests: the tests of step A6

doc/TASK-A6.md: pairing a program whose case branch reads its scrutinee. The target is predicted
from the refined term (`Cleap.Source.refineAll`); every statement is about `source%`'s term.

* **H2.** `privR`, `privS`: both halves, stated of the source term, by the public assembler.
* **H3.** The graph of `privR.L` at the input `n`: exactly `0` and `n`.
* **T1.** Five programs through the public commands.
* **T2.** Mutant lifter outputs: the branch reads the scrutinee as the variable's hole. Refused.
* **T3.** A successor of an unknown as the scrutinee, shadowing, nested cases.
* **T4** (Z7). Two equal subterms, one source span: the message names the one that differs.
* **T5** (Z3). A program with no such case is predicted from its own source term.
* **T6** (Z9, H4). The summary of a chain when an entry it did not read changes, and when one it read
  does. The listing with one summary returns the separate root requests' certificates.
* **Z8.** The tests of step R4's summarised search, on the extended library.
* **Z5.** Positions of the refined term, mapped back. **Z6.** A second case on the same variable.
-/

open Cleap.Std (N)
open Cleap.Source (Tm Val Total Env Derives refineAll refineAll_eq_self findLimit originOf Origin)
open Cleap.Bridge.Graph (numGraph CandRep LateRep Dom iface)

namespace Cleap.Bridge.A6Tests

/-! ## T1: five programs through the public commands -/

open Cleap.Bridge.A5Tests

/-- The branch reads the scrutinee in an atom and returns it. -/
@[logic] def atomR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ _ => atom!(y ≤ x) &> y
/-- A second case, on another private number. -/
@[logic] def twoR : N := let x : N := free; let y : N := free; let z : N := free;
  match y with
  | .zero => y
  | .succ _ => match z with | .zero => y | .succ w => atom!(w ≤ x) &> z
/-- The case inside a `let`. -/
@[logic] def letR : N := let x : N := free; let y : N := free;
  let r : N := (match y with | .zero => y | .succ w => atom!(w ≤ x) &> y); N.succ r

#guard_msgs (drop info) in
#logic_graph_sound privR
#guard_msgs (drop info) in
#logic_graph_covers privR
#guard_msgs (drop info) in
#logic_graph_sound privS
#guard_msgs (drop info) in
#logic_graph_covers privS

/--
info: #logic_graph Cleap.Bridge.A6Tests.atomR: public input x : N; private bindings: free y
observation: the result, of type N
atomR.graph: the graph, relating each public input to the results it admits
atomR.graph_iff: at the input x, the number v is in the graph exactly when ∃ y, y = 0 ∧ v = x ∨ 1 ≤ y ∧ y ≤ x ∧ v = y (on numbers: nested existentials in binding order, one per private binder: y; step G9.1)
-/
#guard_msgs in
#logic_graph atomR public x
/--
info: #logic_graph_sound Cleap.Bridge.A6Tests.atomR:
  atomR.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  atomR.soundAtRead: the same, read through atomR.graph_iff
-/
#guard_msgs in
#logic_graph_sound atomR
/--
info: #logic_graph_covers Cleap.Bridge.A6Tests.atomR at `Cleap.Bridge.defaultSchedule`:
  atomR.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  atomR.coversAtRead: the same, read through atomR.graph_iff
-/
#guard_msgs in
#logic_graph_covers atomR
#guard_msgs (drop info) in
#logic_graph twoR public x
#guard_msgs (drop info) in
#logic_graph_sound twoR
#guard_msgs (drop info) in
#logic_graph_covers twoR
#guard_msgs (drop info) in
#logic_graph letR public x
#guard_msgs (drop info) in
#logic_graph_sound letR
#guard_msgs (drop info) in
#logic_graph_covers letR

/--
info: #logic_pairing? Cleap.Bridge.A6Tests.twoR:
  soundness (snd): emitted
  completeness (cmpF): emitted
-/
#guard_msgs in
#logic_pairing? twoR

/-! The closed route (`#logic_pairing`, both halves at once, then the claims) on copies of the five. -/

namespace Closed
@[logic] def privR : N := let x : N := free; let y : N := free;
  match y with | .zero => y | .succ w => atom!(w ≤ x) &> x
@[logic] def privS : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ w => atom!(w ≤ x) &> y
@[logic] def atomR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ _ => atom!(y ≤ x) &> y
@[logic] def twoR : N := let x : N := free; let y : N := free; let z : N := free;
  match y with
  | .zero => y
  | .succ _ => match z with | .zero => y | .succ w => atom!(w ≤ x) &> z
@[logic] def letR : N := let x : N := free; let y : N := free;
  let r : N := (match y with | .zero => y | .succ w => atom!(w ≤ x) &> y); N.succ r

/--
info: Cleap.Bridge.A6Tests.Closed.privR.cmpF: 21 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairGenRules.Cmp.letC ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairComplete.Cmp.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, Cleap.Bridge.PairComplete.Cmp.atom ×1
Cleap.Bridge.A6Tests.Closed.privR.snd: 17 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×4, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1
reference forms: [Cleap.Bridge.A6Tests.Closed.privR.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing privR
#guard_msgs (drop info) in
#logic_pairing privS
#guard_msgs (drop info) in
#logic_pairing atomR
#guard_msgs (drop info) in
#logic_pairing twoR
#guard_msgs (drop info) in
#logic_pairing letR
#guard_msgs (drop info) in
#logic_derive_claims privR
#guard_msgs (drop info) in
#logic_derive_claims privS
#guard_msgs (drop info) in
#logic_derive_claims atomR
#guard_msgs (drop info) in
#logic_derive_claims twoR
#guard_msgs (drop info) in
#logic_derive_claims letR
end Closed

/-! ## H2: the statements are about `source%`'s term -/

/-- **H2, soundness.** -/
example : ∀ n σ, KicsLean.Coherent σ →
    PairSound.Snd σ .nil (source% privR) (privR.L n KicsLean.Supply.root).toRef := privR.snd
example : ∀ n σ, KicsLean.Coherent σ →
    PairSound.Snd σ .nil (source% privS) (privS.L n KicsLean.Supply.root).toRef := privS.snd
/-- **H2, coverage.** -/
example : PairCompleteF.CmpF privR.ctx [] .nil (source% privR)
    fun n => (privR.L n KicsLean.Supply.root).toRef := privR.cmpF
example : PairCompleteF.CmpF privS.ctx [] .nil (source% privS)
    fun n => (privS.L n KicsLean.Supply.root).toRef := privS.cmpF

/-! ## H3: the graph of `privR` -/

/-- The graph of `privR` at the input `n` (T1: at a positive input two values, at `0` one). -/
theorem h3_graph (n : Nat) (v : Val .nat) : numGraph privR.body n v ↔ v = .nzero ∨ v = Val.ofNat n :=
  ⟨fun h => (A5Tests.h2_priv n h.1).mp h.2, fun h =>
    have ht : Total v := h.elim (· ▸ .nzero) (· ▸ Total.ofNat n)
    ⟨ht, (A5Tests.h2_priv n ht).mpr h⟩⟩

/-- **H3, the lifted program is sound**: at the input `n` the search represents only `0` and `n`. -/
theorem h3_sound (n : Nat) (σ : KicsLean.Valuation) (v : Val .nat)
    (hn : PVal.gval (σ (.prog privR.pub)) = Val.ofNat n)
    (h : CandRep privR.ctx privR.L scalarView σ v) : v = .nzero ∨ v = Val.ofNat n :=
  (h3_graph n v).mp (privR.soundAt n σ v hn h)

/-- **H3, and covers**: both `0` and `n` are represented. -/
theorem h3_covers (n : Nat) (v : Val .nat) (hv : v = .nzero ∨ v = Val.ofNat n) :
    ∃ σ, Dom privR.ctx (iface privR.pub) σ ∧ σ (.prog privR.pub) = KicsLean.num n ∧
      LateRep privR.ctx defaultSchedule privR.L scalarView σ v :=
  privR.coversAt n v ((h3_graph n v).mpr hv)

/-! ## T2: the two readers are independent

Lifter outputs by hand, with the branch reading the scrutinee as the variable's hole, which is what
the source term says literally. The prediction reads the constructor there, so each is refused. -/

namespace MutR
/-- `privR.L` with `y` where the lifter puts `zero`. -/
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := KicsLean.NonDet.hole (Cleap.Supply.idAt 0 s)
  let y : N.L := KicsLean.NonDet.hole (Cleap.Supply.idAt 1 s)
  privR.M1.L lvl (fun _ => y)
    (fun n => KicsLean.ensure.L lvl (Bool.L.ofRef (KicsLean.linAtom (Cleap.Supply.site 2 s) .le
      [(1, n.toRef), (-1, x.toRef)] 0)).toRef x) y
end MutR
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.zero
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [1, 1] (a binding introduced by refining the case there)
read through the variable at [1, 1, 1]
in the branch `zero` of the match on `y` in `Cleap.Bridge.A5Tests.privR` (number 1 of 2 of the match at [1, 1])
-/
#guard_msgs in
#logic_pairing MutR from privR

namespace MutS
/-- `privS.L` with `y` where the lifter puts `succ w`. -/
def L (lvl : Nat) (s : KicsLean.Supply) : N.L :=
  let x : N.L := KicsLean.NonDet.hole (Cleap.Supply.idAt 0 s)
  let y : N.L := KicsLean.NonDet.hole (Cleap.Supply.idAt 1 s)
  privS.M1.L lvl (fun _ => x)
    (fun n => KicsLean.ensure.L lvl (Bool.L.ofRef (KicsLean.linAtom (Cleap.Supply.site 2 s) .le
      [(1, n.toRef), (-1, x.toRef)] 0)).toRef y) y
end MutS
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  fun p => p.succ
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [1, 1] (a binding introduced by refining the case there)
read through the variable at [1, 2, 1, 1]
in the branch `succ w` of the match on `y` in `Cleap.Bridge.A5Tests.privS` (number 2 of 2 of the match at [1, 1])
-/
#guard_msgs in
#logic_pairing MutS from privS

/-! ## T3: a successor of an unknown as the scrutinee, shadowing, nested cases; Z6 -/

/-- The scrutinee is a successor of an unknown. -/
@[logic] def partR : N := let x : N := free; let y : N := .succ free;
  match y with | .zero => x | .succ v => atom!(v ≤ x) &> y
/-- Shadowing inside a refined case: the branch's `y` is the predecessor, `z` the scrutinee. -/
@[logic] def shadowS : N := let x : N := free; let y : N := free; let z : N := free;
  match z with | .zero => y | .succ y => atom!(y ≤ x) &> z
/-- Three cases, each branch reading every scrutinee above it. -/
@[logic] def nestR : N := let x : N := free; let y : N := free; let z : N := free;
  match y with
  | .zero => match z with | .zero => y | .succ w => atom!(w ≤ y) &> z
  | .succ v => match z with | .zero => atom!(v ≤ x) &> y | .succ w => atom!(w ≤ y) &> atom!(v ≤ z) &> z
/-- **Z6**: a second case on the same variable inside its successor branch, reading it again. -/
@[logic] def sameS : N := let x : N := free; let y : N := free;
  match y with
  | .zero => x
  | .succ _ => match y with | .zero => x | .succ w => atom!(w ≤ x) &> y
/-- The same with every branch reading. -/
@[logic] def sameA : N := let x : N := free; let y : N := free;
  match y with
  | .zero => y
  | .succ v => match y with | .zero => y | .succ w => atom!(w ≤ x) &> atom!(y ≤ v) &> v
/-- With a case on another number between the two. -/
@[logic] def sameB : N := let x : N := free; let y : N := free; let z : N := free
  match y with
  | .zero => x
  | .succ _ => match z with
    | .zero => y
    | .succ _ => match y with | .zero => z | .succ w => atom!(w ≤ z) &> y

#guard_msgs (drop info) in
#logic_pairing partR
#guard_msgs (drop info) in
#logic_pairing shadowR
#guard_msgs (drop info) in
#logic_pairing shadowS
#guard_msgs (drop info) in
#logic_pairing nestR
#guard_msgs (drop info) in
#logic_pairing sameS
#guard_msgs (drop info) in
#logic_pairing sameA
#guard_msgs (drop info) in
#logic_pairing sameB

/-- The lifter's reading (Z6), on the source: in `sameS` the inner case is not refined, since inside
the outer branch `y` is already the successor. -/
theorem z6_outermost :
    refineAll (source% sameS) = .let_ .free (.let_ .free (.caseNat (.var .here) (.let_ .nzero (.var (.there (.there .here))))
      (.let_ (.succ (.var .here)) (.caseNat (.var .here) (.var (.there (.there (.there .here))))
        (.guard (.atom .le [(1, .here), (-1, .there (.there (.there (.there .here))))] 0)
          (.var (.there .here))))))) := rfl

/-! ## T4: the message names the subterm that differs (Z7) -/

/-- Two copies of one term, so one source span. -/
local macro "twice! " t:term : term => `($t <|> $t)
@[logic] def twin : N := twice! (N.succ N.zero)

namespace MutTwin
/-- The second copy differs. -/
def L (_ : Nat) (s : KicsLean.Supply) : N.L :=
  Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => N.L.succ N.L.zero) fun _ => N.L.succ (N.L.succ N.L.zero)
end MutTwin
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.zero
but the program has
  KicsLean.N.L.zero.succ
the prediction of the source subterm at [0, 1]:
  Tm.nzero
-/
#guard_msgs in
#logic_pairing MutTwin from twin

/-- One bound term read twice; the second occurrence differs in the mutant. -/
@[logic] def occ : N := let a : N := N.zero; N.succ a <|> N.succ (N.succ a)
namespace MutOcc
def L (_ : Nat) (s : KicsLean.Supply) : N.L :=
  Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => N.L.succ N.L.zero)
    fun _ => N.L.succ (N.L.succ (N.L.succ N.L.zero))
end MutOcc
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.zero
but the program has
  KicsLean.N.L.zero.succ
the prediction of the source subterm at [0]:
  Tm.nzero
read through the variable at [0, 0, 1, 1]
-/
#guard_msgs in
#logic_pairing MutOcc from occ

/-! ## T5: other programs keep their target (Z3) -/

/-- Where no branch reads its scrutinee, the refined term is the source term. -/
theorem t5_same : refineAll (source% pubR) = source% pubR ∧ refineAll (source% shadowR) = source% shadowR :=
  ⟨refineAll_eq_self _ [] (by decide +kernel), refineAll_eq_self _ [] (by decide +kernel)⟩

/-- And the generator's prediction starts from the very expression, not from a rebuilt copy. -/
def predictsFrom (q : Lean.Name) : Lean.MetaM (Bool × Bool) := do
  let (src, _) ← Lean.Elab.Term.TermElabM.run' (Extract.ofDeclWith q)
  let pr ← Cleap.Meta.PairGen.predictedOf src
  return (pr.refined, pr.term.equal src)
/-- info: [(false, true), (false, true), (true, false)] -/
#guard_msgs in
#eval [`Cleap.Bridge.A5Tests.pubR, `Cleap.Bridge.A5Tests.shadowR, `Cleap.Bridge.A5Tests.privR].mapM predictsFrom

/-! ## Z5: positions -/

/-- In the refined `privS`: the body of the successor branch, one deeper, is the original's
guard; the binding above it, and the value it binds, were introduced by the case at `[1, 1]`. -/
theorem z5_positions :
    originOf (source% privS) [1, 2, 1, 1] = some (.at [2, 1, 1]) ∧
    originOf (source% privS) [2, 1, 1] = some (.introduced [1, 1]) ∧
    originOf (source% privS) [0, 2, 1, 1] = some (.introduced [1, 1]) ∧
    originOf (source% privS) [3, 1, 1] = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## T6: what the summary depends on (Z9, H4) -/

section T6

open Cleap.Bridge.AbsRules (firstFalse leadAtoms scanned summary_agree)
open Cleap.Bridge.AbsCases
open Cleap.Source (Ctx Ty Var)

/-- `x ≤ 9`, `x ≤ 2`, `z ≤ 4`, then `0`; `x` innermost. -/
def chain6 : Tm [.nat, .nat] .nat :=
  .guard (.atom .le [(1, .here)] (-9)) (.guard (.atom .le [(1, .here)] (-2))
    (.guard (.atom .le [(1, .there .here)] (-4)) .nzero))
/-- `x`, `z`. -/
def ρ6 (x z : Nat) : Env [.nat, .nat] := .cons (.ofNat x) (.cons (.ofNat z) .nil)

/-- At `x = 3` the second atom is the first false one, and `z` is not read. **An irrelevant entry
changed**: the same summary, for every `z`, by the agreement lemma. -/
theorem t6_irrelevant (z z' : Nat) :
    firstFalse (ρ6 3 z') (leadAtoms chain6) = firstFalse (ρ6 3 z) (leadAtoms chain6) :=
  summary_agree fun c hc p hp => by
    have hs : scanned (ρ6 3 z) (leadAtoms chain6) =
        [⟨.le, [(1, .here)], -9⟩, ⟨.le, [(1, .here)], -2⟩] := rfl
    rw [hs] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · cases List.mem_singleton.mp hp; rfl
    · cases List.mem_singleton.mp hc; cases List.mem_singleton.mp hp; rfl

/-- **The entry of the first false atom changed**: another summary, so none is carried from one
environment to the next; the listing at each computes its own. -/
theorem t6_relevant :
    firstFalse (ρ6 3 5) (leadAtoms chain6) = some 1 ∧ firstFalse (ρ6 1 5) (leadAtoms chain6) = some 2 ∧
    firstFalse (ρ6 1 4) (leadAtoms chain6) = none := ⟨rfl, rfl, rfl⟩

/-- The certificates of a listing over the three roots of a chain, at an input. -/
def listing6 (share : Bool) (x z : Nat) : List CertX :=
  (rsX pairProposer [] pairTwo share).list [.guardAtom, .guardJoint, .guardBody] (ρ6 x z) chain6 (.ofNat 0)

/-- At each of the inputs, the listing with one summary is the listing of separate requests, as data;
at `(10, 0)` the head is false, at `(1, 4)` every atom holds and no root applies. -/
theorem t6_listing :
    listing6 true 3 5 = [.guardJoint, .guardBody .guardAtom] ∧ listing6 false 3 5 = listing6 true 3 5 ∧
    listing6 true 1 5 = [.guardJoint, .guardBody (.guardBody .guardAtom)] ∧
    listing6 false 1 5 = listing6 true 1 5 ∧
    listing6 true 10 0 = [.guardAtom, .guardJoint, .guardBody .guardAtom] ∧
    listing6 false 10 0 = listing6 true 10 0 ∧
    listing6 true 1 4 = [] ∧ listing6 false 1 4 = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- In general (Z9): the root requests of a listing return what the separate ones return. -/
example (names : List libX.Root) {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (rsX pairProposer).list names ρ e v = names.filterMap ((rsX pairProposer).find · ρ e v) :=
  (rsX pairProposer).list_eq names ρ e v

/-! ### Z8: step R4's tests of the summarised search, on the extended library -/

/-- The summarised proposal is the plain one, at every term. -/
example {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) :
    proposeS pairProposer ρ none e = propose pairProposer ρ e := proposeS_eq e ρ none .none

/-- The prefix of a chain one pass inspects (`true`: the atom is false). -/
def scanLen : List Bool → Nat
  | [] => 0
  | f :: fs => if f then 1 else 1 + scanLen fs

/-- A model of `propose`'s atom inspections on a chain that ends in no certificate: at each guard the
head, then the rest, then, where that found nothing, the whole chain from the head. -/
def plainInsp : List Bool → Nat
  | [] => 0
  | f :: fs => if f then 1 else 1 + plainInsp fs + (if fs.any id then 0 else scanLen (f :: fs))

/-- A model of the inspections of a listing of `guardAtom`, `guardJoint` and `guardBody`, the replay of
the certificates found left out: with no summary, with one per proposal call, with one per listing. -/
def listInsp (fs : List Bool) : List Nat :=
  let replays := 1 + scanLen fs
  [replays + plainInsp fs.tail, replays + scanLen fs.tail,
    scanLen fs + if fs.head? == some true then scanLen fs.tail else 0]

/-- Five atoms: all true; the first false; the last false. -/
def models : List (List Nat) :=
  [[false, false, false, false, false], [true, false, false, false, false],
    [false, false, false, false, true]].map listInsp
/--
info: [[20, 10, 5], [16, 6, 5], [10, 10, 5]]
-/
#guard_msgs in
#eval models

end T6

/-! ## Registration and rollback on a refined program -/

@[logic] def regR : N := let x : N := free; let y : N := free;
  match y with | .zero => y | .succ w => atom!(w ≤ x) &> y

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 13 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regR public x
#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regR public x

/-! ## Axioms -/

/--
info: 'Cleap.Source.refineAll_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Source.refineAll_iff
/--
info: 'Cleap.Source.refineAll_eq_self' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Source.refineAll_eq_self
/--
info: 'Cleap.Source.originOf_head' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Source.originOf_head
/--
info: 'Cleap.Bridge.A6Refine.Snd.of_refineAll' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.A6Refine.Snd.of_refineAll
/--
info: 'Cleap.Bridge.A6Refine.CmpF.of_refineAll' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.A6Refine.CmpF.of_refineAll
/--
info: 'Cleap.Bridge.A5Tests.privR.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.A5Tests.privR.snd
/--
info: 'Cleap.Bridge.A5Tests.privR.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.A5Tests.privR.cmpF
/--
info: 'Cleap.Bridge.A6Tests.h3_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_sound
/--
info: 'Cleap.Bridge.A6Tests.h3_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h3_covers

/--
info: 'Cleap.Bridge.AbsRules.firstFalse_agree' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.AbsRules.firstFalse_agree
/--
info: 'Cleap.Bridge.AbsRules.summary_agree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.AbsRules.summary_agree
/--
info: 'Cleap.Bridge.AbsCases.listAtX_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.AbsCases.listAtX_eq
/--
info: 'Cleap.Bridge.NegTable.RootSearch.list_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.NegTable.RootSearch.list_eq

example := @Cleap.Bridge.A5Tests.t2_exactAt

end Cleap.Bridge.A6Tests
