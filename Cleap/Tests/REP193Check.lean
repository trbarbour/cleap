import Cleap.Bridge.REP191Pair
import Cleap.Tests.REP192Search

/-!
# Cleap.Tests.REP193Check: what a certificate for two absent lists of four fields says (step REP193)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP193"; results in doc/reports/REPORT-REP193.md. The fields are `0` to `5`. A table lacks
`0, 1, 2, 3` and one other list of four fields. The search is step REP192's `Full.refutes`, and so are the words. The certificates are in
the modules `REP193Search0` to `REP193Search5`.
-/

namespace Cleap.Tests.REP193

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open Two (Refuted)
open REP150 (S₆ good₆)
open REP192 (wordOf words_at unpack)

/-- The other absent list, and a certificate. -/
abbrev Case := Word × List Nat

/-- **Are these lists of different fields, and do their certificates refute them?** -/
noncomputable def right (l : List Case) : Bool := l.all fun c =>
  decide c.1.Nodup && (c.1.all (Nat.blt · 6) && Full.refutes S₆ wordOf [0, 1, 2, 3] c.1 (unpack c.2))

/-- **Then no table for six fields lacks just `0, 1, 2, 3` and one of them.** -/
theorem right_sound {l : List Case} (h : right l = true) : ∀ c ∈ l, Refuted 4 c.1 := fun c hc ws S => by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)
  obtain ⟨o, h⟩ := Bool.and_eq_true_iff.mp h
  exact Full.refutes_sound good₆ (by decide) S words_at (by decide) (of_decide_eq_true n) (by decide)
    (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))) (by decide) h

/-! ## A certificate in parts

The kernel needs more memory for a longer certificate, so the longest are cut. Each part ends at a list of states that is written down, and
the next one begins there. Step REP161 does the same for another search. -/

/-- Whether two lists of states are the same. -/
noncomputable def same : Full.Stack → Full.Stack → Bool :=
  Full.Stack.rec (motive := fun _ => Full.Stack → Bool) (fun t => Full.Stack.rec true (fun _ _ _ _ _ => false) t)
    (fun f s r _ next t => Full.Stack.rec (motive := fun _ => Bool) false (fun f' s' r' t' _ =>
      Bool.rec false (Bool.rec false (Bool.rec false (next t') (Nat.beq r r')) (Nat.beq s s')) (Nat.beq f f')) t)

theorem same_eq : ∀ {s t : Full.Stack}, same s t = true → s = t
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => nomatch h
  | .cons .., .nil, h => nomatch h
  | .cons f s r st, .cons f' s' r' t, h => by
    replace h : (Bool.rec false (Bool.rec false (Bool.rec false (same st t) (Nat.beq r r')) (Nat.beq s s')) (Nat.beq f f') : Bool) = true := h
    cases a : Nat.beq f f' with
    | false => rw [a] at h; cases h
    | true =>
      cases b : Nat.beq s s' with
      | false => rw [a, b] at h; cases h
      | true =>
        cases c : Nat.beq r r' with
        | false => rw [a, b, c] at h; cases h
        | true =>
          rw [a, b, c] at h
          rw [Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c, same_eq h]

/-- **Whether these steps lead to the states `goal`.** With no state there it is step REP192's `Full.walk`. -/
noncomputable def leads (rows : Nat → List Nat) (goal : Full.Stack) (cs : List Nat) : Full.Stack → Bool :=
  List.rec (motive := fun _ => Full.Stack → Bool) (fun st => same st goal)
    (fun c _ next st => Full.Stack.rec (motive := fun _ => Bool) false (fun f s r t _ =>
      Bool.rec false (next (Full.branch f s r (rows c) t)) (Nat.beq (Nat.land f (bit c)) 0)) st) cs

/-- **Two parts are one certificate.** -/
theorem walk_append {rows : Nat → List Nat} {goal : Full.Stack} {cs : List Nat} (h : Full.walk rows cs goal = true) :
    ∀ {as : List Nat} {st : Full.Stack}, leads rows goal as st = true → Full.walk rows (as ++ cs) st = true
  | [], _, l => same_eq l ▸ h
  | _ :: _, .nil, l => nomatch l
  | c :: as, .cons f s r t, l => by
    replace l : (Bool.rec false (leads rows goal as (Full.branch f s r (rows c) t)) (Nat.beq (Nat.land f (bit c)) 0) : Bool) = true := l
    show (Bool.rec false (Full.walk rows (as ++ cs) (Full.branch f s r (rows c) t)) (Nat.beq (Nat.land f (bit c)) 0) : Bool) = true
    cases e : Nat.beq (Nat.land f (bit c)) 0 with
    | false => rw [e] at l; cases l
    | true => rw [e] at l; exact walk_append h l

/-- What the search knows of each demand. -/
noncomputable def rows : Nat → List Nat := Several.forced (Full.row S₆ wordOf)

/-- The first state for `0, 1, 2, 3` and `q`. -/
noncomputable def start (q : Word) : Full.Stack := Full.begin_ S₆ wordOf (Full.mask S₆ [0, 1, 2, 3]) (Full.mask S₆ q)

/-- **Three parts refute a list.** -/
theorem cut_sound {q : Word} {s₁ s₂ : Full.Stack} {a b c : List Nat} (n : q.Nodup) (o : ∀ x ∈ q, x < 6) (h₁ : leads rows s₁ (unpack a) (start q) = true)
    (h₂ : leads rows s₂ (unpack b) s₁ = true) (h₃ : Full.walk rows (unpack c) s₂ = true) : Refuted 4 q := fun _ S =>
  Full.refutes_sound good₆ (by decide) S words_at (by decide) n (by decide) (fun x hx => List.mem_range.mpr (o x hx)) (by decide)
    (cs := unpack a ++ (unpack b ++ unpack c)) (walk_append (walk_append h₃ h₂) h₁)

end Cleap.Tests.REP193
