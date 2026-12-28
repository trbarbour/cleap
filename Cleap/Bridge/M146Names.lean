import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M146Names: when `#logic_neg_show` reads the names of the unknowns (step M146, an experiment)

doc/TASK-LEAN-AFTER-1147.md M146; doc/reports/REPORT-M146.md. Since step M143A the command reads the names before the record. Before that it settled the answer, recorded the table's reply with the kernel's check, read the names, and wrote the text. Reading the names is short, and it looks at the heartbeat limit. So a reply that was just checked could
be lost there, with Lean's message about the limit in its place. No command uses this module.

* `Order`, `textBy`, `text`: the same functions in three orders: the names last (`now`), before the record, and before the answer is settled.
* `ends`: **when work of several parts comes to its end under a limit.** Each part has a cost, and either looks at the limit when it ends or not. The kernel's check may pass with more than the limit.
* `sooner`: **moving a part that looks to an earlier place loses nothing**, whatever the others cost.
* `sooner_needs`: it isn't so for a part that doesn't look. `sooner_gains`: and the earlier place can be better.
-/

namespace Cleap.Bridge.M146Names

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegTableGen (operandNames)

/-! ## The three orders -/

/-- Where the names are read. -/
inductive Order where
  /-- After the record: the command's order until step M143A. -/
  | now
  /-- After the answer is settled, before the record: the command's order since step M143A. -/
  | record
  /-- Before the answer is settled. -/
  | settle
  deriving DecidableEq, Repr

/-- An answer that can't be settled, for whatever reason, is read with its test, as in `NegShow.answerText`. -/
def settled (a : Asked) : MetaM (Option (Expr × Expr)) := tryCatchRuntimeEx a.settle? fun _ => return none

/-- **The message in each order.** `settle` is the first step, so that a test can put a wrong one in its place. -/
def textBy (settle : Asked → MetaM (Option (Expr × Expr))) (o : Order) (a : Asked) : MetaM String := do
  let names := operandNames a.type.getAppArgs
  match o with
  | .now =>
    let r ← a.record (← settle a)
    return r.text (← names)
  | .record =>
    let s ← settle a
    let ops ← names
    return (← a.record s).text ops
  | .settle =>
    let ops ← names
    return (← a.record (← settle a)).text ops

/-- With `record` it is `NegShow.answerText`'s. -/
def text : Order → Asked → MetaM String := textBy settled

/-! ## Work under a limit -/

/-- A part of the work: what it costs, and whether it looks at the limit when it ends. -/
structure Part where
  cost : Nat
  looks : Bool

/-- **The work comes to its end**: each part that looks finds no more than the limit used, its own cost included. -/
def ends (limit : Nat) : (used : Nat) → List Part → Bool
  | _, [] => true
  | used, p :: ps => (!p.looks || decide (used + p.cost ≤ limit)) && ends limit (used + p.cost) ps

def total (ps : List Part) : Nat := (ps.map Part.cost).sum

theorem ends_append (limit : Nat) : ∀ (used : Nat) (ps qs : List Part), ends limit used (ps ++ qs) = (ends limit used ps && ends limit (used + total ps) qs)
  | used, [], qs => by simp [ends, total]
  | used, p :: ps, qs => by
    show (_ && ends limit (used + p.cost) (ps ++ qs)) = ((_ && ends limit (used + p.cost) ps) && _)
    rw [ends_append limit _ ps qs, Bool.and_assoc]
    simp [total, Nat.add_assoc]

/-- With room for everything it ends, in any order. -/
theorem ends_room {limit : Nat} : ∀ {used : Nat} {ps : List Part}, used + total ps ≤ limit → ends limit used ps = true
  | _, [], _ => rfl
  | used, p :: ps, h => by
    have h : used + (p.cost + total ps) ≤ limit := h
    have h1 : used + p.cost ≤ limit := by omega
    have h2 : used + p.cost + total ps ≤ limit := by omega
    show (_ && _) = true
    rw [decide_eq_true h1, Bool.or_true, Bool.true_and]
    exact ends_room h2

/-- **A last part that looks can go to any earlier place**: work that came to its end still does. -/
theorem sooner {limit used : Nat} {n : Part} (hn : n.looks = true) {ps qs : List Part} (h : ends limit used (ps ++ qs ++ [n]) = true) :
    ends limit used (ps ++ n :: qs) = true := by
  have h := (Bool.and_eq_true_iff.mp ((ends_append ..).symm.trans h)).2
  have h : (!n.looks || decide (used + total (ps ++ qs) + n.cost ≤ limit)) = true := (Bool.and_eq_true_iff.mp h).1
  rw [hn] at h
  have h : used + total (ps ++ qs) + n.cost ≤ limit := of_decide_eq_true h
  refine ends_room ?_
  have e1 : total (ps ++ qs) = total ps + total qs := by simp [total]
  have e2 : total (ps ++ n :: qs) = total ps + (n.cost + total qs) := by simp [total]
  omega

/-- A part that doesn't look can take from the others what they need. -/
theorem sooner_needs : ends 10 0 ([⟨10, true⟩] ++ [⟨1, false⟩]) = true ∧ ends 10 0 (⟨1, false⟩ :: [⟨10, true⟩]) = false := by decide

/-- **What happens in `#logic_neg_show`**: settling and reading the reply look at the limit, the kernel's check goes beyond it, and then a name of cost 1 is too much. Read before, it isn't. -/
theorem sooner_gains : ends 10 0 ([⟨2, true⟩, ⟨6, true⟩, ⟨5, false⟩] ++ [⟨1, true⟩]) = false ∧ ends 10 0 ([⟨2, true⟩] ++ ⟨1, true⟩ :: [⟨6, true⟩, ⟨5, false⟩]) = true := by decide

end Cleap.Bridge.M146Names
