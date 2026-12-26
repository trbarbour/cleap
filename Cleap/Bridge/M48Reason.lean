import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M48Reason: the first line of a derivation that is wrong, and a derivation as a proof about one request (step M48, an experiment)

doc/TASK-LEAN-AFTER-654.md M48; doc/reports/REPORT-M48.md. Step M23's check returns a place and a reason. Here is what they mean, how they read, and
the statements that a command of its own would prove. **No rule, table or command reads this module.** The two patches under `scripts/m48` do, on a copy.

* `check_line`: the check names line `i` **exactly where** the lines before it are right and this one is wrong for that reason. `check_last`: it names the
  end exactly where every line is right and the end isn't.
* `Refused.text`: a refusal in words. It is a message and never a premise.
* `NoneBy`, `NotBy`: "no result" and "not this value", with the derivation. **They name no table and no rule**, so nothing has to be enabled for them.
* `why?_guards`: a derivation about the guards passes for each value too. The other direction needs that it names no row of the value's equation.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl)

namespace Cleap.Bridge.M48Reason

open Cleap.Bridge.LeastPoint (Con system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round

/-! ## What a refusal means -/

section Check

variable {n : Nat} {gs : List Con}

theorem firstWrong_some {all : List Line} : ∀ {ls : List Line} {i : Nat} {r : Refused}, firstWrong n gs all i ls = some r ↔
    ∃ k l w, r = .line (i + k) w ∧ ls[k]? = some l ∧ wrong n (find n gs all (i + k)) l = some w ∧
      ∀ j l', j < k → ls[j]? = some l' → wrong n (find n gs all (i + j)) l' = none
  | [], _, _ => ⟨nofun, fun ⟨_, _, _, _, h, _⟩ => nomatch h⟩
  | l :: ls, i, r => by
    unfold firstWrong
    split
    · rename_i w hw
      constructor
      · intro h
        cases h
        exact ⟨0, l, w, rfl, rfl, hw, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨k, l', w', rfl, hl, hw', hb⟩
        cases k with
        | zero => cases hl; exact congrArg (fun x => some (Refused.line i x)) (Option.some.inj (hw.symm.trans hw'))
        | succ k => have := hb 0 l (Nat.succ_pos k) rfl; rw [Nat.add_zero, hw] at this; cases this
    · rename_i hw
      rw [firstWrong_some]
      constructor
      · rintro ⟨k, l', w', rfl, hl, hw', hb⟩
        refine ⟨k + 1, l', w', by rw [Nat.add_right_comm, Nat.add_assoc], hl, by rwa [Nat.add_right_comm, Nat.add_assoc] at hw', fun j l₂ hj hl₂ => ?_⟩
        cases j with
        | zero => cases hl₂; exact hw
        | succ j => have := hb j l₂ (Nat.lt_of_succ_lt_succ hj) hl₂; rwa [Nat.add_right_comm, Nat.add_assoc] at this
      · rintro ⟨k, l', w', rfl, hl, hw', hb⟩
        cases k with
        | zero => cases hl; rw [Nat.add_zero, hw] at hw'; cases hw'
        | succ k =>
          refine ⟨k, l', w', by rw [Nat.add_right_comm, Nat.add_assoc], hl, by rwa [Nat.add_right_comm, Nat.add_assoc], fun j l₂ hj hl₂ => ?_⟩
          have := hb (j + 1) l₂ (Nat.succ_lt_succ hj) hl₂
          rwa [Nat.add_right_comm, Nat.add_assoc]

/-- **The line that is named is the first wrong one**: each line before it follows from the rows and the lines before that, and this one doesn't, for the reason
that is given. -/
theorem check_line {D : Derivation} {i : Nat} {w : Why} : check n gs D = some (.line i w) ↔
    (∃ l, D.lines[i]? = some l ∧ wrong n (find n gs D.lines i) l = some w) ∧
      ∀ j l, j < i → D.lines[j]? = some l → wrong n (find n gs D.lines j) l = none := by
  unfold check
  constructor
  · intro h
    split at h
    · rename_i r hr
      cases h
      obtain ⟨k, l, w', e, hl, hw, hb⟩ := firstWrong_some.mp hr
      cases e
      simp only [Nat.zero_add] at hw hb ⊢
      exact ⟨⟨l, hl, hw⟩, hb⟩
    · split at h
      · cases h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h
  · rintro ⟨⟨l, hl, hw⟩, hb⟩
    rw [firstWrong_some.mpr ⟨i, l, w, congrArg (Refused.line · w) (Nat.zero_add i).symm, hl, by rwa [Nat.zero_add], fun j l' hj hl' => by
      rw [Nat.zero_add]; exact hb j l' hj hl'⟩]

/-- **The end is named where every line is right**, and the row at the end isn't there, or can hold. -/
theorem check_last {D : Derivation} {w : Why} : check n gs D = some (.last w) ↔
    (∀ j l, D.lines[j]? = some l → wrong n (find n gs D.lines j) l = none) ∧
      (find n gs D.lines D.lines.length D.last = .error w ∨ ∃ r, find n gs D.lines D.lines.length D.last = .ok r ∧ ends r = some w) := by
  unfold check
  constructor
  · intro h
    split at h
    · rename_i r hr
      cases h
      obtain ⟨_, _, _, e, _⟩ := firstWrong_some.mp hr
      cases e
    · rename_i hn
      refine ⟨fun j l hl => by have := firstWrong_none hn j l hl; rwa [Nat.zero_add] at this, ?_⟩
      split at h
      · rename_i w' he; cases h; exact .inl he
      · rename_i r hr
        obtain ⟨w', hw, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        exact .inr ⟨r, hr, hw⟩
  · rintro ⟨hall, hend⟩
    have hn : firstWrong n gs D.lines 0 D.lines = none := by
      cases hf : firstWrong n gs D.lines 0 D.lines with
      | none => rfl
      | some r =>
        obtain ⟨k, l, w', _, hl, hw, _⟩ := firstWrong_some.mp hf
        rw [Nat.zero_add, hall k l hl] at hw; cases hw
    rw [hn]
    rcases hend with he | ⟨r, hr, hw⟩
    · rw [he]
    · rw [hr]; exact congrArg (Option.map Refused.last) hw

end Check

/-! ## In words -/

def rowText (r : Row) : String := s!"{r.1} with the constant {r.2}"

def Why.text : Why → String
  | .noRow i => s!"it uses row {i}, and the request has no such row"
  | .width i k => s!"row {i} has {k} coefficients, which isn't the number of unknowns"
  | .noUnknown j => s!"it uses unknown {j}, and the request has no such unknown"
  | .notEarlier i => s!"it uses line {i}, which isn't an earlier line"
  | .negative m => s!"the multiplier {m} is negative"
  | .byZero => "it divides by zero"
  | .remainder j c => s!"the divisor doesn't divide {c}, the coefficient of unknown {j}"
  | .differs r => s!"what follows is another row: {rowText r}"
  | .leftover j c => s!"unknown {j} has the coefficient {c} there, so a large number satisfies the row"
  | .holds k => s!"the row says {k} ≤ 0 where every unknown is 0, which is no contradiction"

/-- Lines, rows and unknowns are counted from 0. -/
def Refused.text : Refused → String
  | .line i w => s!"line {i} is the first that doesn't follow: {Why.text w}"
  | .last w => s!"every line follows, and the end isn't a contradiction: {Why.text w}"

/-! ## A derivation as a proof about one request -/

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {D : Derivation}

/-- **"No result", by this derivation.** No table is named. -/
structure NoneBy (ρ : Env Γ) (e : Tm Γ a) (D : Derivation) : Prop where
  checks : checkGuards ρ e D = none
  absent : Excl ρ e

/-- **"Not this value", by this derivation.** -/
structure NotBy (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (D : Derivation) : Prop where
  checks : checkValue ρ e v D = none
  excluded : ¬ Derives ρ e v

theorem NoneBy.of (h : (checkGuards ρ e D).isNone = true) : NoneBy ρ e D :=
  have h := Option.isNone_iff_eq_none.mp h; ⟨h, guards_excl h⟩

theorem NotBy.of (h : (checkValue ρ e v D).isNone = true) (hv : Total v) : NotBy ρ e v D :=
  have h := Option.isNone_iff_eq_none.mp h; ⟨h, value_excl h hv⟩

/-- **A result has a refusal for every derivation**, so no text of a refusal can stand for a proof. -/
theorem not_of_derives (hv : Total v) (hd : Derives ρ e v) : ¬ NoneBy ρ e D ∧ ¬ NotBy ρ e v D :=
  ⟨fun h => h.absent v hv hd, fun h => h.excluded hd⟩

/-- **The way back from a value to every value**: only where the derivation names no row of the value's equation. -/
theorem NotBy.none (h : NotBy ρ e v D) (hb : D.below (system (numIx ρ) 0 e).2.length = true) : NoneBy ρ e D :=
  have h := (check_append hb).symm.trans h.checks; ⟨h, guards_excl h⟩

end Cleap.Bridge.M48Reason
