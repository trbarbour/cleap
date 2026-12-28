import Cleap.Bridge.NegFind
import Cleap.Bridge.M155Again

/-!
# Cleap.Bridge.M161Last: the search of `#logic_neg_find` with 1,024 bits for the last sum (step M161, an experiment)

doc/TASK-LEAN-AFTER-1258.md M161; doc/reports/REPORT-M161.md. The command allows 256 bits for the last sum of a derivation. Here it may have 1,024, and nothing else changes. Step M155 proved that no answer is lost (`last_keeps`, and before it step M92's `final_more`), for the finder's
result. **Here the statement is about `M144Stops.look`, the call that the command makes**, and about what it hands on: a derivation, a point or a stop.

* `look_keeps`: **where today's call has a derivation, the new one has a derivation, and where it has a point, a point.** So "no result" stays "no result", and "has a result" stays so. The two can't change places, since each is checked on the rows.
* `look_same`: **the very same derivation or point**, unless the first half came to a last sum that was too long. Only then can the first half answer in place of the second, in other words.
* `lastOnly_eq`: these are step M155's limits.

The rest of the command doesn't get the limits. It gets what `look` returns.
-/

namespace Cleap.Bridge.M161Last

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M83Sums (Closed Engine finish_more)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.NegFind (limits)
open Cleap.Bridge.M144Stops (look foundOf)

variable {n : Nat} {gs : List Con} {lim : Limits} {f : Nat}

/-- **The command's limits, with 1,024 bits for the last sum.** -/
def lastOnly : Limits := { limits with caps := { limits.caps with final := 1024 } }

example : lastOnly.caps = { table := 1024, rounds := 128, final := 1024 } := rfl

/-- The limits with another one for the last sum. -/
abbrev withFinal (lim : Limits) (f : Nat) : Limits := { lim with caps := { lim.caps with final := f } }

/-! ## What the search says -/

/-- `some true` for a point, `some false` for a derivation that excludes one, and nothing for a stop. -/
def says : NegFind.Found → Option Bool
  | .yes _ => some true
  | .no _ => some false
  | .stopped _ => none

theorem says_of (r : Result n gs Unit Unit) :
    says (foundOf r) = if r.found.solves then some true else if r.found.excludes then some false else none := by
  obtain ⟨g, a, b⟩ := r
  match g with
  | .table .. | .sums (.wide ..) | .sums (.told (.short ..)) | .sums (.told (.whole .archive)) | .sums (.told (.whole (.replied (.excluded ..))))
  | .sums (.told (.whole (.replied (.point ..)))) | .sums (.told (.whole (.replied (.stopped .closed)))) | .sums (.told (.whole (.replied (.stopped .rounds))))
  | .sums (.told (.whole (.replied (.stopped .pivots)))) | .sums (.told (.whole (.replied (.stopped .facts)))) | .sums (.told (.whole (.replied (.stopped (.refused _))))) => rfl

theorem answers_of (g : Found n gs) : g.answers = (g.solves || g.excludes) := by
  match g with
  | .table .. | .sums (.wide ..) | .sums (.told (.short ..)) | .sums (.told (.whole .archive)) | .sums (.told (.whole (.replied (.excluded ..))))
  | .sums (.told (.whole (.replied (.point ..)))) | .sums (.told (.whole (.replied (.stopped _)))) => rfl

/-- **A point and a derivation can't both be found**, by whatever limits. -/
theorem one_way {g g' : Found n gs} (h : g.solves = true) (h' : g'.excludes = true) : False :=
  let ⟨y, _, hy⟩ := Found.solvable h
  Found.unsolvable h' y hy

/-- **No answer of the command's search is lost, and none is turned round.** -/
theorem look_keeps (hf : lim.caps.final ≤ f) {b : Bool} (h : says (look n gs lim ()).1 = some b) : says (look n gs (withFinal lim f) ()).1 = some b := by
  show says (foundOf (M113Look.run n gs (withFinal lim f))) = some b
  have h : says (foundOf (M113Look.run n gs lim)) = some b := h
  rw [M113Look.run_same, says_of] at h ⊢
  have more := final_more (n := n) (gs := gs) (lim := lim) (w := .none) (s := ()) (e := ()) hf
  have k : ((M92Joint.run n gs (withFinal lim f)).found.solves || (M92Joint.run n gs (withFinal lim f)).found.excludes) = true := by
    rw [← answers_of]
    refine more ((answers_of _).trans ?_)
    show ((M92Joint.run n gs lim).found.solves || (M92Joint.run n gs lim).found.excludes) = true
    cases h1 : (M92Joint.run n gs lim).found.solves with
    | true => rfl
    | false => cases h2 : (M92Joint.run n gs lim).found.excludes with
      | true => rfl
      | false => rw [h1, h2] at h; cases h
  cases s' : (M92Joint.run n gs (withFinal lim f)).found.solves with
  | true =>
    cases h1 : (M92Joint.run n gs lim).found.solves with
    | true => rw [h1] at h; exact h
    | false => cases h2 : (M92Joint.run n gs lim).found.excludes with
      | true => exact (one_way s' h2).elim
      | false => rw [h1, h2] at h; cases h
  | false =>
    rw [s'] at k
    have k : (M92Joint.run n gs (withFinal lim f)).found.excludes = true := k
    cases h1 : (M92Joint.run n gs lim).found.solves with
    | true => exact (one_way h1 k).elim
    | false => cases h2 : (M92Joint.run n gs lim).found.excludes with
      | true => rw [h1, h2] at h; rw [k]; exact h
      | false => rw [h1, h2] at h; cases h

/-! ## The same words -/

/-- The half came to a last sum that was too long. -/
def tooLong : Told n gs → Bool
  | .closed (.wide _) => true
  | _ => false

theorem told_same {σ ν μ : Type} {E : Engine σ} (hf : lim.caps.final ≤ f) {x : End n gs σ ν μ} (h : tooLong (x.told E lim.caps) = false) :
    x.told E (withFinal lim f).caps = x.told E lim.caps := by
  unfold End.told at h ⊢
  generalize x.way = o at h ⊢
  cases o with
  | table => rfl
  | met m =>
    dsimp only at h ⊢
    cases k : M83Sums.finish (some lim.caps.rounds) (some lim.caps.final) (E.lines x.enter.held.st) m with
    | wide => rw [k] at h; cases h
    | said g => exact congrArg Told.closed (finish_more (a := some lim.caps.final) (b := some f) hf k)

theorem answers_short {g : Told n gs} (h : g.answers = true) : tooLong g = false := by
  match g, h with
  | .closed (.said _), _ => rfl

/-- **Where the first half has no last sum that is too long, an answer is the very same**, with the same numbers. -/
theorem look_same (hf : lim.caps.final ≤ f) (h1 : tooLong (M113Look.run n gs lim).first.told = false) (h : (says (look n gs lim ()).1).isSome = true) :
    (look n gs (withFinal lim f) ()).1 = (look n gs lim ()).1 := by
  show foundOf (M113Look.run n gs (withFinal lim f)) = foundOf (M113Look.run n gs lim)
  have h : (says (foundOf (M113Look.run n gs lim))).isSome = true := h
  rw [M113Look.run_same] at h h1 ⊢
  rw [M113Look.run_same]
  unfold foundOf
  suffices e : (M92Joint.run n gs (withFinal lim f)).found = (M92Joint.run n gs lim).found by rw [e]
  have ha : (M92Joint.run n gs lim).found.answers = true := by
    rw [says_of] at h; rw [answers_of]
    cases h1 : (M92Joint.run n gs lim).found.solves with
    | true => rfl
    | false => cases h2 : (M92Joint.run n gs lim).found.excludes with
      | true => rfl
      | false => rw [h1, h2] at h; cases h
  have first : firstPart n gs (withFinal lim f) .none () () = firstPart n gs lim .none () () := by
    have : tooLong (firstPart n gs lim .none () ()).told = false := by
      unfold M92Joint.run M92Joint.find at h1
      dsimp only at h1
      split at h1 <;> exact h1
    exact congrArg (Part.mk · _) (told_same hf this)
  unfold M92Joint.run M92Joint.find at ha ⊢
  dsimp only at ha ⊢
  rw [first]
  split
  · rfl
  · rename_i hn
    rw [ite_eq_right hn] at ha
    have later : laterPart n gs (withFinal lim f) .none (firstPart n gs lim .none () ()) = laterPart n gs lim .none (firstPart n gs lim .none () ()) :=
      congrArg (Part.mk · _) (told_same hf (answers_short ((two_answers ..).symm.trans ha)))
    rw [later]

/-- The two for the command's limits. -/
theorem command_keeps {b : Bool} (h : says (look n gs limits ()).1 = some b) : says (look n gs lastOnly ()).1 = some b := look_keeps (by decide) h

/-- They are those of step M155. -/
theorem lastOnly_eq : lastOnly = M145Equal.wider limits limits.caps.rounds 1024 := rfl

end Cleap.Bridge.M161Last
