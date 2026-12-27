import Cleap.Bridge.M117Early
import Cleap.Bridge.M140Shown

/-!
# Cleap.Bridge.M149Multipliers: the guards behind a list of multipliers (step M149, an experiment)

doc/TASK-LEAN-AFTER-1147.md M149; doc/reports/REPORT-M149.md. Step M140 shows the guards behind a derivation. The rule `freeN` takes other evidence: one multiplier for each guard, in their order, so that the sum can't hold.
**A guard with a multiplier other than 0 is shown.** Its place in the list is its number in the original term, so nothing is searched by content, and equal guards aren't mixed up.

* `guards`: the numbers to show. `rest`: the multipliers without the zeros.
* `shorter_check`: **the rule accepts these multipliers for the term with the shown guards alone** (step M122's `drop`), so there is no result there (`shorter_excl`). `others_check`: the original list is also accepted with any other
  guards in the place of those that aren't shown (step M108).
* `places_shown`: guard `j` of the shorter term is the `j`-th that is shown. `rest_at`: with its own multiplier. `rest_guards`: and all of them are used.
* `explain`: the original list is checked first, and a refusal says why.

A list that is shown is enough. It isn't claimed to be smallest. No rule, table, command or message reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env)

namespace Cleap.Bridge.M149Multipliers

open Cleap.Bridge.AbsRules (Atom leadAtoms Excl)
open Cleap.Bridge.AbsCases
open Cleap.Bridge.M108Support (Support Other others replace swap swap_atoms)
open Cleap.Bridge.M117Early (combineN_length)
open Cleap.Bridge.M122Source
open Cleap.Bridge.M19Cert (Refusal whyNot)

/-! ## What is shown -/

/-- Whether the guard has a multiplier other than 0. -/
def taken (ls : List Int) : Nat → Bool := fun g => match ls[g]? with
  | some l => decide (l ≠ 0)
  | none => false

/-- **The guards to show**, by their numbers in the term. -/
def guards (ls : List Int) : List Nat := placesFrom (taken ls) 0 ls.length

/-- Their multipliers. -/
def rest (ls : List Int) : List Int := keepFrom (taken ls) 0 ls

/-- The same as in steps M108 and M140. A list of multipliers is never about a requested value. -/
def shown (ls : List Int) : Support := ⟨guards ls, false⟩

theorem mem_guards {ls : List Int} {g : Nat} : g ∈ guards ls ↔ taken ls g = true := by
  refine mem_placesFrom.trans ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, ?_, h⟩⟩
  rw [Nat.zero_add]
  unfold taken at h
  cases hl : ls[g]? with
  | none => rw [hl] at h; cases h
  | some l => exact (List.getElem?_eq_some_iff.mp hl).1

theorem holds_taken (ls : List Int) : (shown ls).holds = taken ls := funext fun g => by
  have : (shown ls).holds g = true ↔ taken ls g = true := decide_eq_true_iff.trans mem_guards
  cases h : taken ls g with
  | true => exact this.mpr h
  | false => exact Bool.eq_false_iff.mpr fun h' => by rw [this.mp h'] at h; cases h

theorem rest_eq (ls : List Int) : rest ls = ls.filter fun l => l ≠ 0 := by
  refine (filter_keepFrom fun i hi => ?_).symm
  rw [Nat.zero_add]
  unfold taken
  rw [List.getElem?_eq_getElem hi]; rfl

/-! ## The combination without the zeros, and with other guards there -/

section Combine

variable {Γ : Ctx} {n : Nat} {ρ : Env Γ}

/-- One guard more: its multiplier is 0, or it is admitted and can be read. -/
theorem combine_cons {c : Atom (natCtx n Γ)} {cs : List (Atom (natCtx n Γ))} {l : Int} {ls : List Int} {p : (Nat → Int) × Int} (h : combineN n ρ (c :: cs) (l :: ls) = some p) :
    ∃ q, combineN n ρ cs ls = some q := by
  unfold combineN at h
  cases hq : combineN n ρ cs ls with
  | none => rw [hq] at h; cases h
  | some q => exact ⟨q, rfl⟩

theorem combine_zero {c : Atom (natCtx n Γ)} {cs : List (Atom (natCtx n Γ))} {ls : List Int} : combineN n ρ (c :: cs) (0 :: ls) = combineN n ρ cs ls := by
  show (match combineN n ρ cs ls with
    | none => none
    | some (A, K) => some (A, K)) = _
  cases combineN n ρ cs ls <;> rfl

theorem combine_more {c : Atom (natCtx n Γ)} {cs cs' : List (Atom (natCtx n Γ))} {l : Int} {ls ls' : List Int} (h : combineN n ρ cs ls = combineN n ρ cs' ls') :
    combineN n ρ (c :: cs) (l :: ls) = combineN n ρ (c :: cs') (l :: ls') := by
  unfold combineN
  rw [h]

/-- **Leaving out the guards that are taken 0 times changes nothing.** -/
theorem combine_keep {keep : Nat → Bool} : ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int} {g : Nat} {p : (Nat → Int) × Int}, (∀ i l, ls[i]? = some l → keep (g + i) = decide (l ≠ 0)) →
    combineN n ρ cs ls = some p → combineN n ρ (keepFrom keep g cs) (keepFrom keep g ls) = some p
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => nomatch h
  | c :: cs, l :: ls, g, p, hk, h => by
    have h0 : keep g = decide (l ≠ 0) := hk 0 l rfl
    have hs : ∀ i l, ls[i]? = some l → keep (g + 1 + i) = decide (l ≠ 0) := fun i l hi => by
      rw [Nat.add_right_comm]; exact hk (i + 1) l hi
    obtain ⟨q, hq⟩ := combine_cons h
    have ih := combine_keep hs hq
    unfold keepFrom
    by_cases hl : l = 0
    · subst hl
      rw [h0, ite_eq_right (by decide), ite_eq_right (by decide), ih, ← hq, ← h, combine_zero]
    · rw [h0, ite_eq_left (decide_eq_true hl), ite_eq_left (decide_eq_true hl), ← h]
      exact combine_more (ih.trans hq.symm)

/-- **Only the guards that are taken are read.** -/
theorem combine_same : ∀ {cs cs' : List (Atom (natCtx n Γ))} {ls : List Int}, cs.length = cs'.length → (∀ i, taken ls i = true → cs[i]? = cs'[i]?) → combineN n ρ cs ls = combineN n ρ cs' ls
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _ => rfl
  | c :: cs, c' :: cs', l :: ls, h, hs => by
    have ih := combine_same (ls := ls) (Nat.succ.inj h) fun i hi => hs (i + 1) hi
    by_cases hl : l = 0
    · subst hl; rw [combine_zero, combine_zero, ih]
    · cases Option.some.inj (hs 0 (decide_eq_true hl))
      exact combine_more ih

end Combine

/-! ## Terms under their private numbers -/

theorem drop_lets {keep : Nat → Bool} {Γ : Ctx} {a : Ty} : ∀ {n : Nat} {body : Tm (natCtx n Γ) a}, drop keep (lets n body) = lets n (drop keep body)
  | 0, _ => rfl
  | n + 1, body => drop_lets (n := n) (body := .let_ .free body)

theorem others_lets {S : Support} {w : Other} {Γ : Ctx} {a : Ty} : ∀ {n : Nat} {body : Tm (natCtx n Γ) a}, others S w (lets n body) = lets n (others S w body)
  | 0, _ => rfl
  | n + 1, body => others_lets (n := n) (body := .let_ .free body)

theorem count_lets {Γ : Ctx} {a : Ty} : ∀ {n : Nat} {body : Tm (natCtx n Γ) a}, guardCount (lets n body) = guardCount body
  | 0, _ => rfl
  | n + 1, body => count_lets (n := n) (body := .let_ .free body)

/-- With a guard in front there is no private number there. -/
theorem front {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : leadAtoms e ≠ []) : ∀ body, e = .let_ (a := .nat) .free body → False := fun _ he => h (he ▸ rfl)

theorem drop_front {keep : Nat → Bool} {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : leadAtoms e ≠ []) : drop keep e = dropFrom keep 0 e := by
  unfold drop
  split
  · exact (front h _ rfl).elim
  · rfl

theorem others_front {S : Support} {w : Other} {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : leadAtoms e ≠ []) : others S w e = swap S.holds w 0 e := by
  unfold others replace
  split
  · exact (front h _ rfl).elim
  · rfl

theorem count_front {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : leadAtoms e ≠ []) : guardCount e = (leadAtoms e).length := by
  unfold guardCount
  split
  · exact (front h _ rfl).elim
  · rfl

theorem swap_length {keep : Nat → Bool} {w : Other} {Δ : Ctx} {a : Ty} {g : Nat} {e : Tm Δ a} : (leadAtoms (swap keep w g e)).length = (leadAtoms e).length := by
  have h : ∀ i, (leadAtoms (swap keep w g e))[i]? = none ↔ (leadAtoms e)[i]? = none := fun i => by rw [swap_atoms, Option.map_eq_none_iff]
  refine Nat.le_antisymm ?_ ?_
  · exact List.getElem?_eq_none_iff.mp ((h _).mpr (List.getElem?_eq_none (Nat.le_refl _)))
  · exact List.getElem?_eq_none_iff.mp ((h _).mp (List.getElem?_eq_none (Nat.le_refl _)))

/-! ## What the multipliers prove -/

section Rule

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : Nat} {ls : List Int}

/-- An accepted list: the term under its private numbers, one multiplier for each guard, and a guard at least. -/
theorem accepted (h : checkX (.freeN n ls) ρ e = true) : ∃ body : Tm (natCtx n Γ) a, e = lets n body ∧ refutesN n ρ (leadAtoms body) ls = true ∧ leadAtoms body ≠ [] ∧
    (leadAtoms body).length = ls.length := by
  rw [checkX_freeN] at h
  cases hp : peel n e with
  | none => rw [hp] at h; cases h
  | some body =>
    rw [hp] at h
    have h : refutesN n ρ (leadAtoms body) ls = true := h
    refine ⟨body, peel_spec hp, h, fun h0 => ?_, ?_⟩
    · rw [h0] at h
      cases ls with
      | nil =>
        have : (allBelow (fun _ => decide ((0 : Int) ≤ 0)) n && decide ((0 : Int) < 0)) = true := h
        exact Bool.false_ne_true ((Bool.and_eq_true_iff.mp this).2)
      | cons _ _ => cases h
    · refine Decidable.byContradiction fun hl => ?_
      unfold refutesN at h
      rw [combineN_length fun h' => hl h'.symm] at h
      cases h

theorem check_lets {body : Tm (natCtx n Γ) a} : checkX (.freeN n ls) ρ (lets n body) = refutesN n ρ (leadAtoms body) ls := by
  rw [checkX_freeN, peel_lets]

/-- The term with the shown guards alone. -/
def shorter (e : Tm Γ a) (ls : List Int) : Tm Γ a := drop (shown ls).holds e

/-- **The multipliers that are left are accepted for the shorter term.** -/
theorem shorter_check (h : checkX (.freeN n ls) ρ e = true) : checkX (.freeN n (rest ls)) ρ (shorter e ls) = true := by
  obtain ⟨body, rfl, hr, h0, -⟩ := accepted h
  unfold shorter
  rw [holds_taken, drop_lets, check_lets, drop_front h0, dropFrom_atoms]
  unfold refutesN at hr ⊢
  cases hc : combineN n ρ (leadAtoms body) ls with
  | none => rw [hc] at hr; cases hr
  | some p =>
    rw [hc] at hr
    rw [show combineN n ρ (keepFrom (taken ls) 0 (leadAtoms body)) (rest ls) = some p from combine_keep (fun i l hi => by rw [Nat.zero_add]; unfold taken; rw [hi]) hc]
    exact hr

/-- **The shown guards are enough**: with these alone there is no result. -/
theorem shorter_excl (h : checkX (.freeN n ls) ρ e = true) : Excl ρ (shorter e ls) := (checkX_sound (shorter_check h)).excl

/-- **The same on the original term**: the list is accepted whatever stands in the place of the guards that aren't shown. -/
theorem others_check (h : checkX (.freeN n ls) ρ e = true) (w : Other) : checkX (.freeN n ls) ρ (others (shown ls) w e) = true := by
  obtain ⟨body, rfl, hr, h0, -⟩ := accepted h
  rw [others_lets, check_lets, others_front h0]
  unfold refutesN at hr ⊢
  rw [combine_same swap_length fun i hi => ?_]
  · exact hr
  · rw [swap_atoms, holds_taken, Nat.zero_add, hi]
    exact Option.map_id'

theorem others_excl (h : checkX (.freeN n ls) ρ e = true) (w : Other) : Excl ρ (others (shown ls) w e) := (checkX_sound (others_check h w)).excl

/-! ## The numbers -/

theorem accepted_count (h : checkX (.freeN n ls) ρ e = true) : guardCount e = ls.length := by
  obtain ⟨body, rfl, -, h0, hl⟩ := accepted h
  rw [count_lets, count_front h0, hl]

/-- **Guard `j` of the shorter term is the `j`-th that is shown.** -/
theorem places_shown (h : checkX (.freeN n ls) ρ e = true) : places (shown ls).holds e = guards ls := by
  unfold places guards
  rw [holds_taken, accepted_count h]

/-- **It has the multiplier of its own guard**, whatever other guards look like it. -/
theorem rest_at (ls : List Int) (j : Nat) : (rest ls)[j]? = (guards ls)[j]?.bind fun g => ls[g]? := keepFrom_at

theorem rest_length (ls : List Int) : (rest ls).length = (guards ls).length := M140Shown.keepFrom_length

/-- **Every guard of the shorter term is used.** -/
theorem rest_guards (ls : List Int) : guards (rest ls) = List.range (guards ls).length := by
  refine M126Order.rises_ext placesFrom_rises M140Shown.range_rises fun j => ?_
  rw [mem_guards, List.mem_range, ← rest_length]
  unfold taken
  constructor
  · intro h
    cases hj : (rest ls)[j]? with
    | none => rw [hj] at h; cases h
    | some l => exact (List.getElem?_eq_some_iff.mp hj).1
  · intro h
    rw [List.getElem?_eq_getElem h]
    have hm : ∀ l ∈ rest ls, decide (l ≠ 0) = true := by
      rw [rest_eq]
      exact fun l hl => (List.mem_filter.mp hl).2
    exact hm _ (List.getElem_mem h)

/-! ## The original first -/

/-- The shown guards, and their multipliers in the same order. -/
structure Explained where
  guards : List Nat
  multipliers : List Int
  deriving DecidableEq, Repr

/-- **The original list is checked before anything is left out.** A refusal is worded as `#logic_neg_confirm` does it (step M19). -/
def explain (ρ : Env Γ) (e : Tm Γ a) (n : Nat) (ls : List Int) : Except Refusal Explained :=
  if checkX (.freeN n ls) ρ e then .ok ⟨guards ls, rest ls⟩ else .error (whyNot ρ e .bot (.rule (.inl (.freeN n ls))))

/-- **An explanation is enough**, on the term with these guards alone, and on the original with any others beside them. -/
theorem explain_ok {x : Explained} (h : explain ρ e n ls = .ok x) : x = ⟨guards ls, rest ls⟩ ∧ checkX (.freeN n x.multipliers) ρ (drop (Support.holds ⟨x.guards, false⟩) e) = true ∧
    Excl ρ (drop (Support.holds ⟨x.guards, false⟩) e) ∧ ∀ w, Excl ρ (others ⟨x.guards, false⟩ w e) := by
  unfold explain at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, shorter_check hc, shorter_excl hc, others_excl hc⟩
  · cases h

/-- An accepted list always has one. -/
theorem explain_of (h : checkX (.freeN n ls) ρ e = true) : explain ρ e n ls = .ok ⟨guards ls, rest ls⟩ := ite_eq_left h

end Rule

end Cleap.Bridge.M149Multipliers
