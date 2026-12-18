import Cleap.Tests.S5Evidence

/-!
# Generated legality of atom references (step S5.1, C2; V3, V4)

doc/TASK-S5.md, A2/A3, with Fable's design (REPORT-S5).

* **C2**: the generator proves legality (`KicsLean.LegalS`) for a definition with parameters
  (`small.L.legal`), for a match site (`predQ.M1.L.legal`, by induction on the scrutinee's
  `N.L.Legal`) and for a query in the empty scope at its typing context, at every fuel
  (`predQ.legal`). The derivation's premise follows by the bridge: `predQ_refsLegal`, for the
  query that posts an atom on a field (V1 of S5.0), where S4's root-only premise is false.
* Declined with a reason: `=:=` (`u1`; aliases, A4).
* **V3**: an atom on an ID of Boolean type is not legal, and the search's `refsOK` rejects it.
* **V4**: an atom on a field whose parent is undecided is not legal, and `refsOK` rejects it at the
  root branch.
-/

namespace Cleap.Tests.S5Legal

set_option synthInstance.maxSize 1024

open Cleap.Tests Cleap.Tests.S5Evidence
open KicsLean

/-! ## C2: generated legality -/

/-- info: small: legal: small.L.legal -/
#guard_msgs in #logic_legal small

/-- info: predQ.M1: legal: predQ.M1.L.legal -/
#guard_msgs in #logic_legal predQ.M1

/-- info: predQ: legal: predQ.legal -/
#guard_msgs in #logic_legal predQ

/-- info: c4: legal: c4.legal -/
#guard_msgs in #logic_legal c4

example : ∀ n, LegalS predQ.ctx [] (predQ.L n Supply.root) := predQ.legal

/-- `DemandBound` for the lifted number type, by transport (emitted in S5.3). -/
local instance : DemandBound Cleap.Tests.N.L (β := Cleap.Tests.N) :=
  DemandBound.ofRef Cleap.Tests.N.L.toRef Cleap.Tests.N.L.ofRef (fun _ _ => rfl) id

/-- **C2 for `predQ`**: its posts are legal at every branch of the derivation, at every fuel and
every valuation, although it posts an atom on a field. -/
theorem predQ_refsLegal (n : Nat) (σ : Valuation) :
    RefsLegal (β := Cleap.Tests.N) predQ.ctx (predQ.L n Supply.root) σ :=
  LegalS.refsLegal (predQ.legal n)

/-- info: 'Cleap.Tests.S5Legal.predQ_refsLegal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms predQ_refsLegal

/-! ## Declined -/

/-- A unification: legality is declined. -/
@[logic] def u1 : N := let x : N := free; (x =:= N.zero) &> x

/--
info: u1: not legal: `=:=` is declined: a binding guard can alias a parent, and legality is stated for terms without aliases (A4)
-/
#guard_msgs in #logic_legal u1

/-! ## V3, V4: illegal references -/

/-- A context: root 0 a number, root 1 a Boolean. -/
def ctxV : TypingCtx := fun p => match p with
  | [0] => some (.data .nat)
  | [1] => some (.data .bool)
  | _ => none

/-- An atom on the Boolean root. -/
def atomB : LinAtom := ⟨[(.prog [1], 1)], -2, .le⟩

/-- An atom on the field of the number root. -/
def atomF : LinAtom := ⟨[(.arg 0 (.prog [0]), 1)], -2, .le⟩

/-- **V3**: an atom on an ID of Boolean type is not legal. -/
theorem v3_not_legal : ¬ N.L.Legal ctxV [] (.guard (.prog [2]) (.atom atomB) .zero) := by
  intro h
  cases h with
  | guard ha _ =>
    have := (ha.refs (.prog [1]) (by simp [atomB, LinAtom.refs])).2
    simp [ctxV, typeCodeOf] at this

/-- **V3**: and the search's reference check rejects it at every branch. -/
theorem v3_refused (D : DecisionMap) : atomB.refsOK ctxV D = false := by
  simp [atomB, LinAtom.refsOK, LinAtom.refs, ctxV, typeCodeOf]

/-- **V4**: an atom on a field whose parent is undecided is not legal in the empty scope. -/
theorem v4_not_legal : ¬ N.L.Legal ctxV [] (.guard (.prog [2]) (.atom atomF) .zero) := by
  intro h
  cases h with
  | guard ha _ =>
    have := (ha.refs (.arg 0 (.prog [0])) (by simp [atomF, LinAtom.refs])).1
    simp [InScope] at this

/-- **V4**: and the search's reference check rejects it at the root branch. -/
theorem v4_refused : atomF.refsOK ctxV Branch.root.map = false := by decide

/-- **V4**, the legal counterpart: in the scope where the parent is decided to `succ`, the same
atom is legal. -/
theorem v4_legal_in_scope :
    N.L.Legal ctxV [(.prog [0], 1)] (.guard (.prog [2]) (.atom atomF) .zero) :=
  .guard ⟨fun x hx => by
    simp [atomF, LinAtom.refs] at hx
    subst hx
    exact ⟨⟨trivial, 1, List.mem_cons_self, Nat.zero_lt_one⟩, rfl⟩⟩ .zero

end Cleap.Tests.S5Legal
