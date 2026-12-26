import Cleap.Bridge.M51Retire

/-!
# Cleap.Bridge.M75Once: step M51's finder with its first half run once (step M75)

doc/TASK-LEAN-AFTER-754.md M75; doc/reports/REPORT-M75.md; `scripts/m75`.

Step M51's finder is step M30's, and then rounds of its own if that one stops. Its text names the first half three times: for the reply, for the work, and in
`after` for the simplex steps that are left. As a function that is one value. As a program it is up to three computations, and the emitted code has two on each
path, also where the first half has the answer.

Here the first half is **an argument** (`join`), so it is evaluated once, whatever the compiler shares. `find_same` says that nothing else changes: reply,
evidence, work and the state at the end are step M51's for all requests and limits.

A number of runs isn't a property of a function, so it is counted on a twin. `original` and `once` do what the two programs do, with the first half as an
action. Without an effect they are the two finders, and with a log of the runs the first has two entries and the second one. That `original` is what the
compiled step M51 does is an observation, by the emitted code and by counting calls in the linked program (`scripts/m75`), and not a theorem.

An experiment: no rule, table or default changes, and step M51 is imported as it is.
-/

open Cleap.Source (Ctx Ty Env Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M30Bound (Reply Work)
open Cleap.Bridge.M51Retire (Limits State Found Done rounds initial first)

namespace Cleap.Bridge.M75Once

section Finder

variable (lim : Limits) (n : Nat) (gs : List Con)

/-- The result of step M51's finder. -/
abbrev Result (n : Nat) (gs : List Con) : Type := Found n gs × Work × Option State

/-- The second half, after a first one that did this work. -/
def rest (w : Work) : Done n gs := rounds lim n gs lim.rounds (lim.pivots - w.pivots) (initial gs)

/-- What the finder returns if both halves ran. -/
def closing (w : Work) (d : Done n gs) : Result n gs :=
  (d.found, ⟨w.rounds + (lim.rounds - d.rounds), lim.pivots - d.pivots, d.last.facts.length⟩, some d.last)

/-- **From the first half to the end.** Only the value comes in, so nothing here can run the first half again. -/
def join : Reply n gs × Work → Result n gs
  | (.stopped _, w) => closing lim n gs w (rest lim n gs w)
  | (.excluded D ok, w) => (.replied (.excluded D ok), w, none)
  | (.point y hl hy, w) => (.replied (.point y hl hy), w, none)

/-- **The finder**, with its first half run once. -/
def find : Result n gs := join lim n gs (first lim n gs)

/-! ## The same function -/

theorem rest_after : rest lim n gs (first lim n gs).2 = M51Retire.after lim n gs := rfl

/-- **Nothing but the time changes**: the reply with its evidence, the work it reports, and the state at the end, for all requests and limits. -/
theorem find_same : find lim n gs = M51Retire.find lim n gs := by
  unfold find M51Retire.find M51Retire.after
  generalize first lim n gs = r
  obtain ⟨_ | _ | _, w⟩ := r <;> rfl

/-! ## How often the first half runs -/

section Twin

variable {m : Type → Type} [Monad m] (stage : m (Reply n gs × Work))

/-- **What the compiled step M51 does**: the first half for its reply. If that is a stop, `after` runs the first half for the steps that are left. If it is an
answer, the first half runs for the work to report. -/
def original : m (Result n gs) := do
  let r ← stage
  match r.1 with
  | .stopped _ =>
    let again ← stage
    return closing lim n gs r.2 (rest lim n gs again.2)
  | .excluded D ok =>
    let again ← stage
    return (.replied (.excluded D ok), again.2, none)
  | .point y hl hy =>
    let again ← stage
    return (.replied (.point y hl hy), again.2, none)

/-- What `find` does. -/
def once : m (Result n gs) := do
  return join lim n gs (← stage)

end Twin

/-- A value, and the work of each run of the first half on the way to it. -/
structure Logged (α : Type) where
  value : α
  runs : List Work

instance : Monad Logged where
  pure a := ⟨a, []⟩
  bind x f := ⟨(f x.value).value, x.runs ++ (f x.value).runs⟩

/-- The first half, which logs itself. -/
def logged : Logged (Reply n gs × Work) := ⟨first lim n gs, [(first lim n gs).2]⟩

/-- **The twins are the two finders**, whatever is logged. -/
theorem original_value : (original lim n gs (logged lim n gs)).value = M51Retire.find lim n gs := by
  rw [← find_same]
  unfold original logged find
  generalize first lim n gs = r
  obtain ⟨_ | _ | _, w⟩ := r <;> rfl

theorem once_value : (once lim n gs (logged lim n gs)).value = find lim n gs := rfl

/-- **Step M51 pays for its first half twice, on every request**, and doesn't report it: both runs did the work `(first lim n gs).2`. -/
theorem original_runs : (original lim n gs (logged lim n gs)).runs = [(first lim n gs).2, (first lim n gs).2] := by
  unfold original logged
  generalize first lim n gs = r
  obtain ⟨_ | _ | _, w⟩ := r <;> rfl

/-- **Here it is paid for once.** -/
theorem once_runs : (once lim n gs (logged lim n gs)).runs = [(first lim n gs).2] := rfl

end Finder

/-! ## Clients -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Result (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Result (valueSystem ρ e v).1 (valueSystem ρ e v).2 := find lim _ _

theorem seek_same : seek lim ρ e = M51Retire.seek lim ρ e := find_same ..
theorem seekValue_same : seekValue lim ρ e v = M51Retire.seekValue lim ρ e v := find_same ..

/-- An exclusion is one of the original term. -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := M51Retire.seek_excl (seek_same ▸ h)

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := M51Retire.seekValue_excl (seekValue_same ▸ h) hv

/-- A point is a result, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  M51Retire.seek_result hg (seek_same ▸ h)

end Request

end Cleap.Bridge.M75Once
