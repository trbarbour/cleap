import Cleap.Bridge.AtomPairedGenF
import Cleap.Bridge.OpenPaired
/-!
# Reading of a query (B1.4b: G1, G2)

`gq` posts an atom (`atom!(x + 1 ≤ 0)`) on a free variable, so the lifter
records its reading as `joint`: its answers are read by the joint semantics
(`answersA`), not by bindings (`answers`).

* G1: the binding statement `SourceLevel` for `gq` is provable (both sides are
  empty: the binding reading cuts at the atom), yet registering it as `source`
  is refused, because a cut is not a failure. Before the reading switch the
  same registration was accepted (recorded in REPORT-B1).
* G2: the joint statement `SourceLevelA` is proved through the atom pairing
  (`paired_ofF`) and accepted; `#logic_record gq` shows the reading.
* `sourceRaw` is refused for a joint query.
-/
open Cleap.Tests (N)
open KicsLean
namespace Cleap.Bridge.ReadingTests
@[logic] def gq : N := let x : N := free; atom!(x + 1 ≤ 0) &> x
theorem gq.typed : ∀ n, TermTyping.Typed gq.ctx (gq.L n Supply.root) := fun n => by
  unfold gq.L
  apply ensure.L_typed
  · show KicsLean.Bool.L.Typed _ (_root_.Bool.L.ofRef _).toRef
    simp only [_root_.Bool.L.toRef_ofRef]
    apply linAtom_typed
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact TermTyping.hole_typed (α := KicsLean.N.L) (Γ := gq.ctx) (i := Cleap.Supply.idAt 0 Supply.root) rfl
  · exact TermTyping.hole_typed rfl
open Cleap.Bridge Cleap.Bridge.AtomPairedGen PVal PairSound PairComplete PairCompleteF
theorem gq_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% gq) (gq.L n s₀).toRef := by
  simp only [gq.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free (Snd.atom (rel := .le) (ops1 1 (by rfl)) (Snd.var (by rfl)))
theorem gq_cmp (n : Nat) :
    Cmp gq.ctx [] .nil (source% gq) (gq.L n s₀).toRef := by
  simp only [gq.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.atom (Cmp.var .here))
theorem gq_ref : AtomPaired.SourceLevelA gq.ctx (source% gq)
    AtomPaired.encNat fun n s => (gq.L n s).toRef :=
  paired_ofF (fun n σ _ => gq_snd n σ) (Cmp.toF (gq_cmp 1)) (by natOnly_tac gq.ctx gq.ctxR)
theorem encN_eq : (AtomPaired.encN : N → _) = Faithful.enc := by
  funext b
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Cleap.Source.Val.succ ih
theorem gq_joint : SourceLevelA gq.ctx (source% gq) Faithful.enc gq.L :=
  encN_eq ▸ SourceLevelA.of_ref gq_ref
theorem gq_no_binding (b : N) : ¬ answers gq.ctx gq.L b := by
  rintro ⟨n, σ, _, _, h⟩
  cases n <;> exact nomatch h
open Cleap.Source in
theorem gq_no_obs (v : Val .nat) : ¬ Obs (source% gq) v := by
  rintro ⟨ht, h⟩
  obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
  rcases Derives.guard_iff.mp hb with h | ⟨ha, _⟩
  · exact absurd h ht.ne_bot
  · obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
    obtain ⟨n, _, rfl⟩ := (AtomPaired.lin1 u s).mp hs
    simp only [Rel.test, decide_eq_true_eq, Int.ofNat_eq_coe, Int.natCast_one] at hr; omega
theorem gq_binding : SourceLevel gq.ctx (source% gq) Faithful.enc gq.L := fun b =>
  ⟨fun h => absurd h (gq_no_obs _), fun h => absurd h (gq_no_binding b)⟩
/-- info: 'Cleap.Bridge.ReadingTests.gq_binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gq_binding
/-- info: 'Cleap.Bridge.ReadingTests.gq_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gq_joint
/-- info: 'Cleap.Bridge.ReadingTests.gq_no_binding' does not depend on any axioms -/
#guard_msgs in #print axioms gq_no_binding

-- G1: the binding statement is true but refused for a joint query.
/--
error: logic: `Cleap.Bridge.ReadingTests.gq`'s reading is joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom); `Cleap.Bridge.ReadingTests.gq_binding_reg` is a binding statement, which cuts at the atom, and a cut is not a failure; state `Cleap.Bridge.SourceLevelA` (R5 of doc/TASK-B1.md)
-/
#guard_msgs in
@[logic_capability gq source] theorem gq_binding_reg :
    SourceLevel gq.ctx (source% gq) Faithful.enc gq.L := gq_binding

-- `sourceRaw` is refused for a joint query.
/--
error: logic: `Cleap.Bridge.ReadingTests.gq`'s reading is joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom); the raw binding claim `sourceRaw` cuts at atoms, and a cut is not a failure; state `source` jointly (`Cleap.Bridge.SourceLevelA`)
-/
#guard_msgs in
@[logic_capability gq sourceRaw] theorem gq_raw_reg :
    SourceLevelRaw (source% gq) Faithful.enc gq.L := fun b =>
  ⟨fun h => absurd h (gq_no_obs _), fun ⟨n, _, _, h⟩ => by cases n <;> exact nomatch h⟩

-- G2: the joint statement is accepted.
@[logic_capability gq source] theorem gq_joint_reg :
    SourceLevelA gq.ctx (source% gq) Faithful.enc gq.L := gq_joint

/--
info: Cleap.Bridge.ReadingTests.gq: program Cleap.Bridge.ReadingTests.gq.L; typing context: generated (Cleap.Bridge.ReadingTests.gq.ctx); reading: joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom)
  source: Cleap.Bridge.ReadingTests.gq_joint_reg; evidence: [Cleap.Bridge.ReadingTests.gq_joint_reg, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.ReadingTests.gq.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record gq
/--
info: Cleap.Bridge.ReadingTests.gq:
  iterates: proved by Cleap.Bridge.ReadingTests.gq.R (Refining.refines); axioms: none
  good: proved by Cleap.Bridge.ReadingTests.gq.good (generated); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: proved by Cleap.Bridge.ReadingTests.gq_joint_reg (registered); axioms: propext + Quot.sound
  reading: joint (`Cleap.Bridge.ReadingTests.gq.L` may post an atom)
  rigid callees: none
  axioms of Cleap.Bridge.ReadingTests.gq.R: none; computational: none
-/
#guard_msgs in #logic_capabilities gq
end Cleap.Bridge.ReadingTests
