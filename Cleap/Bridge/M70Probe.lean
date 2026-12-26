import Cleap.Bridge.M30Bound
import Cleap.Bridge.M70Before

/-!
# Cleap.Bridge.M70Probe: one bounded search for a contradiction, before any elimination (step M70, an experiment)

doc/TASK-LEAN-AFTER-726.md M70; doc/reports/REPORT-M70.md. `probe` asks once whether some multiples of the rows, none negative, add up to a row that can't hold. It uses
step M30's simplex method with a limit on its steps. With `divide` each row is first divided by the common divisor of its coefficients, and its constant is rounded.

* The reply is step M30's: a derivation that step M23 accepts, a point, or a stop. **A stop says nothing about the rows.**
* `probe_first`: without the division **this is the first step of step M30's finder**. With as many steps or more, that finder gives the same answer.
* `probe_excl`, `probe_result`: what an answer says of the original term.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M70Probe

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding find

/-- The greatest common divisor of the coefficients, 0 where all are 0. -/
def divisor (r : Row) : Nat := r.1.foldl (fun g c => g.gcd c.natAbs) 0

/-- The rows as facts, each divided first if its coefficients have a common divisor. -/
def divided (n : Nat) (gs : List Con) (facts : List (Src × Row)) : List Line × List (Src × Row) :=
  facts.foldl (init := ([], [])) fun (lines, out) (s, r) =>
    if divisor r ≤ 1 then (lines, out ++ [(s, r)]) else match push n gs lines (.div (divisor r) s) with
    | some (lines, s, r) => (lines, out ++ [(s, r)])
    | none => (lines, out ++ [(s, r)])

def facts (gs : List Con) : List (Src × Row) := gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k))

/-- What a table comes to when the search ends, with the lines so far. -/
def conclude (n : Nat) (gs : List Con) (lines : List Line) : Corner → Reply n gs
  | .spent => .stopped .pivots
  | .clash t r => match push n gs lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
    | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
    | none => .stopped (.refused none)
  | .reached t => ((t.corner n).bind (tryPoint n gs)).getD (.stopped .closed)

/-- **The search**, with at most `steps` steps of the simplex method. With the reply, the steps that were made. -/
def probe (divide : Bool) (steps n : Nat) (gs : List Con) : Reply n gs × Nat :=
  let (lines, rows) := if divide then divided n gs (facts gs) else ([], facts gs)
  let (c, left) := (start n rows).settle steps
  (conclude n gs lines c, steps - left)

variable {n : Nat} {gs : List Con}

/-- Whether there is an answer. -/
def Answers : Reply n gs → Prop
  | .stopped _ => False
  | _ => True

/-- More steps change nothing where they weren't used up. -/
theorem settle_more (more : Nat) : ∀ {fuel left : Nat} {t : Tab} {c : Corner}, t.settle fuel = (c, left) → (c = .spent → False) →
    t.settle (fuel + more) = (c, left + more) := by
  intro fuel
  induction fuel with
  | zero =>
    intro left t c h hc
    unfold Tab.settle at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h; exact (hc rfl).elim
  | succ fuel ih =>
    intro left t c h hc
    unfold Tab.settle at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h; dsimp only [Nat.add_eq]
    · split at h
      · cases h; dsimp only [Nat.add_eq]
      · rw [Nat.succ_add]; exact ih h hc

/-- **Without the division an answer is the one that step M30's finder gives**, in its first round and with the same evidence. So a request that this search settles
is no gain over that finder. It can only save work for a method that eliminates first. -/
theorem probe_first {lim : Limits} {steps : Nat} (hr : 0 < lim.rounds) (hs : steps ≤ lim.pivots) (h : Answers (probe false steps n gs).1) :
    (M30Bound.find lim n gs).1 = (probe false steps n gs).1 := by
  obtain ⟨k, hk⟩ : ∃ k, lim.rounds = k + 1 := ⟨lim.rounds - 1, by omega⟩
  obtain ⟨more, hm⟩ : ∃ more, lim.pivots = steps + more := ⟨lim.pivots - steps, by omega⟩
  have hf : (M30Bound.find lim n gs).1 = (rounds n gs lim.facts lim.rounds lim.pivots ⟨[], facts gs, false⟩).1 := rfl
  rw [hf, hk, hm, rounds]
  have hp : (probe false steps n gs).1 = conclude n gs [] ((start n (facts gs)).settle steps).1 := rfl
  rw [hp] at h ⊢
  generalize he : (start n (facts gs)).settle steps = e at h ⊢
  obtain ⟨c, left⟩ := e
  dsimp only
  rw [settle_more more he fun hc => by subst hc; exact h]
  cases c with
  | spent => exact h.elim
  | clash t r => rfl
  | reached t =>
    dsimp only at h ⊢
    unfold conclude at h ⊢
    dsimp only at h ⊢
    generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
    cases p with
    | none => exact h.elim
    | some r => rfl

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- The search on the guards of a request, for any value. -/
def probeQuery (divide : Bool) (steps : Nat) (ρ : Env Γ) (e : Tm Γ a) : Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Nat := probe divide steps _ _

/-- **A contradiction is one of the original term**: it has no total value. -/
theorem probe_excl {divide : Bool} {steps : Nat} (h : (probeQuery divide steps ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Reply.unsolvable h y hy

/-- A point is a result, in the grammar of step M26. -/
theorem probe_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) {divide : Bool} {steps : Nat} (h : (probeQuery divide steps ρ e).1.solves = true) :
    ∃ v, Total v ∧ Derives ρ e v := (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Reply.solvable h)

end Request

end Cleap.Bridge.M70Probe
