import Cleap.Bridge.M183Named

/-!
# Cleap.Bridge.M192First: two readers for the second change, and one answer (step M192, an experiment)

doc/TASK-LEAN-AFTER-1440.md M192; doc/reports/REPORT-M192.md. The user fixes one input and asks how another has to change then. Step M172's reader takes plain lists of guards and is quick. Step M183's reader also takes queries that name their sums. Here the first is asked wherever it can read the query, and the second elsewhere.

**It can't matter for the answer which one is asked**, since both prove the same statement (`Given.Means`), and that statement leaves one answer:

* `one_answer`: two answers for one direction agree. If both are complete, they are the same. If one is a bound, the other isn't nearer.
* `readers_agree`: so whatever the two readers find, by any evidence. `not_enough`: where one shows that the first change is enough, the other can't show that a change is needed.
* `first?`, `first_ok`: the answer of the chosen reader is right. `first_again`: it is right for the request written again with the first change in it, and agrees with step M171's answer there (`written_again`).

No rule, table or command uses this.
-/

namespace Cleap.Bridge.M192First

open Cleap.Source (Ctx Tm Env)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M167Repair (Answer Far Works)
open Cleap.Bridge.M172Fixed (Given input_other)
open Cleap.Bridge.NegFind.Change (putN)

/-! ## One statement has one answer -/

/-- **Two answers for one direction agree.** Complete ones are equal. A bound isn't further than the nearest number. -/
def Agree (side : Side) : Answer → Answer → Prop
  | .exactly n, .exactly m => n = m
  | .never, .never => True
  | .exactly _, .never | .never, .exactly _ => False
  | .atLeast l, .exactly n | .exactly n, .atLeast l => Far side l n
  | .atLeast _, _ | _, .atLeast _ => True

/-- The nearest number, or that there is none. A bound is neither. -/
def Complete : Answer → Prop
  | .atLeast _ => False
  | _ => True

/-- **Complete answers that agree are the same.** -/
theorem Agree.eq {side : Side} : ∀ {a b : Answer}, Agree side a b → Complete a → Complete b → a = b
  | .exactly _, .exactly _, h, _, _ => congrArg _ h
  | .never, .never, _, _, _ => rfl

theorem far_antisymm {side : Side} {n m : Nat} (h : Far side n m) (h' : Far side m n) : n = m := by
  cases side with
  | atLeast => exact Nat.le_antisymm h h'
  | atMost => exact Nat.le_antisymm h' h

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {a b : Answer} {g : Given}

theorem one_answer (ha : a.Means ρ e i side) (hb : b.Means ρ e i side) : Agree side a b := by
  cases a <;> cases b
  case exactly.exactly => exact far_antisymm (ha.2.2 _ hb.2.1) (hb.2.2 _ ha.2.1)
  case exactly.atLeast => exact hb.2.2 _ ha.2.1
  case exactly.never => exact hb _ ha.2.1
  case atLeast.exactly => exact ha.2.2 _ hb.2.1
  case never.exactly => exact ha _ hb.2.1
  all_goals trivial

/-- **Whatever the two readers accept agrees**, from any evidence. Neither has to know about the other. -/
theorem readers_agree {f f' : M167Repair.Found} (h : Reads ρ ns) (ha : M172Fixed.given? ns e g i side f = .ok a) (hb : M183Named.given? ns e g i side f' = .ok b) : Agree side a b :=
  one_answer (M172Fixed.given_ok h ha).2.2 (M183Named.given_ok h hb).2.2

/-- **Where the first change is enough, no answer asks for a second one**: neither a nearest number, nor a bound, nor "no number helps". -/
theorem not_enough (h : g.At ρ e i ((inputs ρ).getD i 0)) : ¬ g.Means ρ e i side a := fun ⟨hi, _, ha⟩ => by
  have ht := input_other ρ g.b hi
  have hw : Works (M157Reached.put ρ g.j g.b) e i side ((inputs ρ).getD i 0) := ⟨by rw [ht]; cases side <;> exact Nat.le_refl _, h⟩
  cases a with
  | exactly n => exact ha.1 ((far_antisymm (ha.2.2 _ hw) (by have := ha.2.1.1; rwa [ht] at this)).trans ht.symm)
  | atLeast n => exact ha.1 ((far_antisymm (ha.2.2 _ hw) (by have := ha.2.1; rwa [ht] at this)).trans ht.symm)
  | never => exact ha _ hw

/-! ## The chosen reader -/

inductive Reader where
  /-- Step M172's: a plain list of guards. -/
  | plain
  /-- Step M183's: sums may have names. -/
  | named
  deriving DecidableEq, Repr

/-- The answer of one reader, or nothing. -/
def first? (r : Reader) (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i : Nat) (side : Side) (f : M167Repair.Found) : Option Answer := match r with
  | .plain => (M172Fixed.given? ns e g i side f).toOption
  | .named => (M183Named.given? ns e g i side f).toOption

theorem of_toOption {ε α : Type} : ∀ {x : Except ε α} {a : α}, x.toOption = some a → x = .ok a
  | .ok _, _, h => by cases h; rfl
  | .error _, _, h => by cases h

/-- **It is right**, whichever reader it was. -/
theorem first_ok {r : Reader} {f : M167Repair.Found} (h : Reads ρ ns) (ha : first? r ns e g i side f = some a) : g.Means ρ e i side a := by
  cases r
  · exact M172Fixed.given_ok h (of_toOption ha)
  · exact M183Named.given_ok h (of_toOption ha)

/-- **Written again**: it is right for any request whose inputs read as today's with `g.b` for input `g.j`. The first change is fixed there, and nothing else is assumed. -/
theorem first_again {r : Reader} {f : M167Repair.Found} {ρ' : Env Γ} (h : Reads ρ' (putN ns g.j g.b)) (ha : first? r ns e g i side f = some a) : a.Means ρ' e i side := by
  cases r
  · have ha := of_toOption ha
    unfold M172Fixed.given? at ha
    split at ha
    · cases hr : NegFind.Change.answerN? (putN ns g.j g.b) e i side f with
      | error => rw [hr] at ha; cases ha
      | ok a' => rw [hr] at ha; cases ha; exact M167Repair.answer_ok ((NegFind.Change.answerN_eq h).symm.trans hr)
    · cases ha
  · exact (M183Named.reentered h (of_toOption ha)).2

/-- **And what the installed command finds for that request agrees with it**, from any evidence of its own. -/
theorem written_again {r : Reader} {f f' : M167Repair.Found} {ρ' : Env Γ} (h : Reads ρ' (putN ns g.j g.b)) (ha : first? r ns e g i side f = some a) (hb : M171Change.answer? (putN ns g.j g.b) e i side f' = .ok b) : Agree side a b :=
  one_answer (first_again h ha) (M171Change.answer_ok h hb)

end Cleap.Bridge.M192First
