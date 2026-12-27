import Cleap.Bridge.M33First

/-!
# Cleap.Bridge.M39When: a finder beside the command's own search, before it or after it (step M39, an experiment)

doc/TASK-LEAN-AFTER-625.md M39; doc/reports/REPORT-M39.md. Step M33 put today's command and the finder of step M30 into one type. Here are the two places
that the finder can have in a command, and what each place keeps. **No rule or table reads this module.** `#logic_neg_find` asks its search where `eligible` says so (step LU4).

* `eligible`: whether the finder is asked at all. It reads the request and runs no search.
* `after`: the finder only where today's command has no answer. **Every answer of today stays exactly as it is**, with its result, its private numbers or its
  certificate (`after_same`).
* `first`: the finder before today's command, which stays as the fallback. The answers are those of `after` (`first_after`), but where both find something **the evidence is
  another**, and so can be the result that is shown (`M39Tests`).
* `point_eligible`: for any result, a point that the finder has for an eligible request is always accepted on the term.
-/

open Cleap.Source (Ctx Ty Tm Env Total)
open Cleap.Bridge.NegTable (Table TableChecker Inp)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.LeastPoint (valueCons)
open Cleap.Bridge.M26Answer (Evaluable answer?_of_rows)
open Cleap.Bridge.AnyWitness (valueAt?)
open Cleap.Bridge.M33First

namespace Cleap.Bridge.M39When

/-! ## Finders in turn, by their replies -/

section Turn

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {q : Ask a}

/-- **The first finder's answer is the reply itself**, evidence and all. `inTurn_answer` says only that the answers agree. -/
theorem inTurn_head {f : Unit → Reply ρ e q} {fs : List (Unit → Reply ρ e q)} {b : Bool} (h : (f ()).answer = some b) : inTurn (f :: fs) = f () := by
  show (match f () with | .miss ws => (match inTurn fs with | .miss ws' => .miss (ws ++ ws') | r => r) | r => r : Reply ρ e q) = f ()
  cases hf : f () with
  | miss ws => rw [hf] at h; cases h
  | no | yes | result => rfl

/-- **A finder that isn't asked changes nothing**, not even the reasons of a miss. -/
theorem inTurn_skipped {g : Unit → Reply ρ e q} : inTurn [fun _ => .miss [], g] = g () := by
  show (match (match g () with | .miss ws => .miss (ws ++ []) | r => r : Reply ρ e q) with | .miss ws' => .miss ([] ++ ws') | r => r : Reply ρ e q) = g ()
  cases g () with
  | miss ws => exact congrArg Reply.miss (List.append_nil ws)
  | no | yes | result => rfl

end Turn

/-! ## The two places -/

section Places

variable {Γ : Ctx} {a : Ty}

/-- **Whether the finder is asked.** `alone`: one answer is asked for and none is supplied, so not a list of all rules that apply. Every input must be defined, since the
command offers nothing otherwise. The term must be in the grammar of step M26, where the rows leave nothing out, and the equation of a value must be read. -/
def eligible (alone : Bool) (input : Inp Γ) (e : Tm Γ a) (q : Ask a) : Bool :=
  alone && decide (Inp.Total input) && Evaluable (Inp.env input) e && match q with
    | .any => true
    | .value v _ => !(valueCons (Inp.env input) e v).isEmpty

/-- The finder of step M30, where the request is eligible. -/
def tried (lim : M30Bound.Limits) (alone : Bool) (input : Inp Γ) (e : Tm Γ a) (q : Ask a) : Reply (Inp.env input) e q :=
  if eligible alone input e q then bound lim _ e q else .miss []

variable (lim : M30Bound.Limits) (alone : Bool) (ck : TableChecker libXV) (tbl : Table libXV.Root) (input : Inp Γ) (e : Tm Γ a) (q : Ask a)

/-- Today's command, then the finder. -/
def after : Reply (Inp.env input) e q := inTurn [fun _ => table ck tbl input e q, fun _ => tried lim alone input e q]

/-- The finder, then today's command. -/
def first : Reply (Inp.env input) e q := inTurn [fun _ => tried lim alone input e q, fun _ => table ck tbl input e q]

variable {lim alone ck tbl input e q}

/-- **After today's command the finder changes no reply that is an answer.** -/
theorem after_same {b : Bool} (h : (table ck tbl input e q).answer = some b) : after lim alone ck tbl input e q = table ck tbl input e q :=
  inTurn_head h

/-- **Both places answer the same requests in the same way.** -/
theorem first_after : (first lim alone ck tbl input e q).answer = (after lim alone ck tbl input e q).answer := inTurn_perm (.swap ..)

/-- **Before it, the finder loses no answer** either. -/
theorem first_keeps {b : Bool} (h : (table ck tbl input e q).answer = some b) : (first lim alone ck tbl input e q).answer = some b :=
  first_after.trans ((congrArg Reply.answer (after_same h)).trans h)

/-- **A request that isn't eligible has today's reply**, a miss with its reasons included. -/
theorem first_unasked (h : eligible alone input e q = false) : first lim alone ck tbl input e q = table ck tbl input e q := by
  have ht : tried lim alone input e q = .miss [] := ite_eq_right (Bool.eq_false_iff.mp h)
  show inTurn [fun _ => tried lim alone input e q, fun _ => table ck tbl input e q] = _
  rw [ht]
  exact inTurn_skipped

/-- A list of all rules, or an answer of the request's own, is never handed to the finder. -/
theorem eligible_alone : eligible false input e q = false := rfl

/-- The command offers nothing at an undefined input, and neither does the finder. -/
theorem eligible_defined (h : eligible alone input e q = true) : Inp.Total input :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

/-- **For any result, a point for an eligible request is always accepted on the term.** So a miss of the finder is one of its own search. -/
theorem point_eligible (h : eligible alone input e .any = true) (hp : (M30Bound.seek lim (Inp.env input) e).1.solves = true) :
    (tried lim alone input e .any).answer = some true := by
  have he : Evaluable (Inp.env input) e = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  unfold tried
  rw [ite_eq_left h]
  unfold bound
  dsimp only
  cases hs : (M30Bound.seek lim (Inp.env input) e).1 with
  | excluded | stopped => rw [hs] at hp; cases hp
  | point y hl hy =>
    obtain ⟨x, hx, _⟩ := answer?_of_rows he hl hy
    have hr : reaches (Inp.env input) e y.reverse .any = true := by
      show (valueAt? y.reverse (Inp.env input) e).isSome = true
      cases hv : valueAt? y.reverse (Inp.env input) e with
      | some v => rfl
      | none =>
        unfold M26Answer.answer? at hx
        split at hx
        · rename_i h'; rw [hv] at h'; cases h'
        · cases hx
    show (yes? (Inp.env input) e .any y.reverse).answer = some true
    unfold yes?
    rw [dite_eq_left hr]
    rfl

end Places

end Cleap.Bridge.M39When
