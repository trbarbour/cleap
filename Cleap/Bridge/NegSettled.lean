import Cleap.Bridge.NegTable

/-!
# Cleap.Bridge.NegSettled: a reply whose input is known to be total (step M103)

doc/reports/REPORT-M91.md, P1; doc/reports/REPORT-M103.md; doc/trace/M103.md. A reply first tests that its input is total: it counts every input's successors, also of an input that no guard reads.
An input that is written as a number is total without a look at its value (`written`). For such inputs a proof takes the test's place:

* `settled`: the reply without the test. It can't be stated without the proof that the input is total.
* `settled_eq`: it is the same reply. So what the kernel confirms of the one holds of the other.

`#logic_neg_show` uses this (`NegShow.Asked.settle?`).
-/

namespace Cleap.Bridge.NegSettled

open Cleap.Source (Ctx Ty Val Env Total)
open Cleap.Bridge.NegTable
open KicsLean (Valuation Program)

/-! ## Inputs written as numbers -/

theorem written_nil : EnvTotal .nil := trivial

theorem written {Γ : Ctx} {ρ : Env Γ} (n : Nat) (h : EnvTotal ρ) : EnvTotal (.cons (.ofNat n) ρ) := ⟨Total.ofNat n, h⟩

/-! ## The reply -/

variable {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} {E : Valuation → Type} {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- The reply without the test: its payload at the canonical valuation. -/
def settled (hu : Inp.Total input) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) : AnswerG q input E β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome := .at (q.canon input) (q.canon_dom input) (q.canon_env hu) (f _ (q.canon_env hu))

/-- **It is the reply.** -/
theorem settled_eq (hu : Inp.Total input) (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) :
    replyG (β := β) q input E f rep = settled hu f rep := by
  unfold replyG settled
  rw [dite_eq_left hu]

end Cleap.Bridge.NegSettled
