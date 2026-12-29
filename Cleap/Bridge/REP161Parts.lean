import Cleap.Bridge.REP160Exact

/-!
# Cleap.Bridge.REP161Parts: a search in several parts (step REP161)

doc/TASK-LEAN-AFTER-1379.md; doc/DESIGN.md D24, D33, Q22. The kernel needs more memory for a longer certificate. So a long search of step
REP160 is cut into parts. Each part ends at a list of states that is written down, and the next one begins there.

* `leads`: whether some steps lead from a list of states to another one. `starts`: the same from the first state with some words.
* **`leads_sound`**, **`starts_sound`**: if no state of the second list is true of a table, then none of the first is.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Exactly

open Absent (Word)
open Reuse (Setup Tree)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- Whether two lists of states are the same. -/
noncomputable def same : Stack → Stack → Bool :=
  Stack.rec (motive := fun _ => Stack → Bool) (fun t => Stack.rec true (fun _ _ _ _ => false) t)
    (fun s f _ next t => Stack.rec (motive := fun _ => Bool) false (fun s' f' t' _ =>
      when% (Nat.beq s s') (when% (Nat.beq f f') (next t') false) false) t)

/-- **Whether these steps lead to the states `goal`.** With no state there it is the search of step REP160. -/
noncomputable def leads (rows : Tree Open.Row) (goal : Stack) (cs : List Nat) : Stack → Bool :=
  List.rec (motive := fun _ => Stack → Bool) (fun st => same st goal)
    (fun c _ next st => Stack.rec (motive := fun _ => Bool) false (fun s f t _ =>
      Option.rec (motive := fun _ => Bool) false (fun r =>
        when% (Nat.beq (Nat.land s r.one) 0) (next (branch s f r.words t)) false) (get rows c)) st) cs

/-- The same from the first state with the words `ws`. -/
noncomputable def starts (Z : Setup) (k : Nat) (gs ws : List Word) (goal : Stack) (cs : List Nat) : Bool :=
  load (pick Z (entry Z k) (entries Z k)) (fun s f => leads (rows Z k) goal cs (.cons s f .nil)) ws (shut Z gs) (single Z gs)

theorem same_eq : ∀ {s t : Stack}, same s t = true → s = t
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => nomatch h
  | .cons .., .nil, h => nomatch h
  | .cons s f st, .cons s' f' t, h => by
    replace h : (when% (Nat.beq s s') (when% (Nat.beq f f') (same st t) false) false : Bool) = true := h
    cases e : Nat.beq s s' with
    | false => rw [e] at h; cases h
    | true =>
      cases e' : Nat.beq f f' with
      | false => rw [e, e'] at h; cases h
      | true =>
        rw [e, e'] at h
        rw [Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e', same_eq h]

section
variable {Z : Setup} (G : Z.Good) {gs : List Word} {F : Word → Prop} (S : Counts gs Z.xs F) (hl : Z.xs.length ≤ Z.long)
  (hg : Apart gs Z.xs)
include G S hl hg

/-- **No part loses a table.** -/
theorem leads_sound {k : Nat} {goal : Stack} (hn : ¬ Stack.Has (Fits Z F) goal) :
    ∀ {cs : List Nat} {st : Stack}, leads (rows Z k) goal cs st = true → ¬ Stack.Has (Fits Z F) st
  | [], _, h => same_eq h ▸ hn
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f t, h => by
    replace h : (Option.rec (motive := fun _ => Bool) false (fun r => when% (Nat.beq (Nat.land s r.one) 0)
        (leads (rows Z k) goal cs (branch s f r.words t)) false) (get (rows Z k) c) : Bool) = true := h
    rw [Open.get_eq] at h
    cases e : (rows Z k).get c with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      replace h : (when% (Nat.beq (Nat.land s r.one) 0) (leads (rows Z k) goal cs (branch s f r.words t)) false : Bool) = true := h
      cases free : Nat.beq (Nat.land s r.one) 0 with
      | false => rw [free] at h; cases h
      | true =>
        rw [free] at h
        exact fun hs => leads_sound hn h (hs.elim (fun T => step_sound G S hl hg T e free) fun T => branch_old T)

/-- **The first part**: the words of the start aren't all in the table, if none of the states at its end is true. -/
theorem starts_sound {k : Nat} {goal : Stack} {ws : List Word} {cs : List Nat} (h : starts Z k gs ws goal cs = true)
    (go : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (hn : ¬ Stack.Has (Fits Z F) goal) : ¬ ∀ w ∈ ws, F w := fun hw =>
  load_sound G S hl hg (fun _ _ h T => leads_sound G S hl hg hn h (st := .cons _ _ .nil) (Or.inl T)) hw h
    ⟨_, first G S hl go⟩

end

end Cleap.Trace.Obs.FieldsEnv.Open.Exactly
