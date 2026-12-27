import Cleap.Bridge.M19Cert
import Cleap.Bridge.PairSound

/-!
# Cleap.Bridge.M117Early: the reasons that need no input number (step M117, an experiment)

doc/TASK-LEAN-AFTER-976.md M117; doc/reports/REPORT-M117.md. Evidence for `#logic_neg_confirm` can be a list of multipliers: `freeN` for the guards, or `sum` for the guards and the equation of the requested
value. `refusal?` says why such evidence is refused. It runs the whole check first, and that can count a public number or the value before it comes to a reason that needs neither.

* `early?`: a refusal computed from the table, the term and the evidence. **The input and the value aren't arguments.**
* `refusal?_early`: **where it answers, that is the command's first reason**, at every input and every total value. Where it doesn't, only the last question is open: is the constant of the sum positive.
* `refusalAny?_early`: the same for a request about every value.

So the numbers are read for one question, and it comes last. **No command, table or rule reads this module.**
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Rel)

namespace Cleap.Bridge.M117Early

open Cleap.Bridge.AbsRules (leadAtoms Atom)
open Cleap.Bridge.AbsCases
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx sumView? afterLead ixs)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M13Sum (combine)
open Cleap.Bridge.M15Sum (why? why?_none firstNeg)
open Cleap.Bridge.M19Cert

/-! ## A sum of the guards: `freeN` -/

/-- The first negative multiplier of an inequality, from the relations. -/
def turned : List Rel → List Int → Nat → Option (Nat × Int)
  | r :: rs, l :: ls, i => if l < 0 ∧ r = .le then some (i, l) else turned rs ls (i + 1)
  | _, _, _ => none

/-- Why multipliers for the guards are refused, where the term alone says it. -/
def earlyN {Γ : Ctx} {a : Ty} (e : Tm Γ a) (n : Nat) (ls : List Int) : Option Refusal :=
  match peel (chainLen e) e with
  | none => none
  | some body =>
    if chainLen e ≠ n then some (.unknowns (chainLen e) n) else
    if ls.length ≠ (leadAtoms body).length then some (.length (leadAtoms body).length ls.length)
    else (turned ((leadAtoms body).map (·.rel)) ls 0).map fun p => .negative p.1 p.2

section FreeN

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : Nat} {ls : List Int}

theorem turned_rows {m : Nat} : ∀ (cs : List (Atom (natCtx m Γ))) (ls : List Int) (i : Nat),
    firstTurned (rowsOf m ρ cs) ls i = turned (cs.map (·.rel)) ls i
  | [], _, _ | _ :: _, [], _ => rfl
  | c :: cs, l :: ls, i => by
    show (if l < 0 ∧ c.rel = .le then some (i, l) else firstTurned (rowsOf m ρ cs) ls (i + 1)) = if l < 0 ∧ c.rel = .le then some (i, l) else turned (cs.map (·.rel)) ls (i + 1)
    rw [turned_rows cs ls (i + 1)]

/-- **The reason of the command is this one**, or that the evidence doesn't check. -/
theorem whyNot_freeN {v : Val a} : whyNot ρ e v (.rule (.inl (.freeN n ls))) = (earlyN e n ls).getD .fails := by
  show (match (peel (chainLen e) e).map fun body => (chainLen e, rowsOf (chainLen e) ρ (leadAtoms body)) with
    | none => Refusal.fails
    | some (m, rows) => if m ≠ n then .unknowns m n else if ls.length ≠ rows.length then .length rows.length ls.length
      else match firstTurned rows ls 0 with | some (i, l) => .negative i l | none => .fails) = _
  unfold earlyN
  cases peel (chainLen e) e with
  | none => rfl
  | some body =>
    have hl : (rowsOf (chainLen e) ρ (leadAtoms body)).length = (leadAtoms body).length := List.length_map ..
    simp only [Option.map_some, hl, turned_rows]
    split
    · rfl
    · split
      · rfl
      · cases turned ((leadAtoms body).map (·.rel)) ls 0 <;> rfl

theorem combineN_length : ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int}, ls.length ≠ cs.length → combineN n ρ cs ls = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | c :: cs, l :: ls, h => by
    unfold combineN
    rw [combineN_length (cs := cs) (ls := ls) fun h' => h (congrArg (· + 1) h')]

theorem combineN_turned : ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int} {i : Nat} {p : Nat × Int},
    turned (cs.map (·.rel)) ls i = some p → combineN n ρ cs ls = none
  | [], _, _, _, h | _ :: _, [], _, _, h => nomatch h
  | c :: cs, l :: ls, i, p, h => by
    have h : (if l < 0 ∧ c.rel = .le then some (i, l) else turned (cs.map (·.rel)) ls (i + 1)) = some p := h
    unfold combineN
    split at h
    · rename_i hc
      split
      · rfl
      · rw [ite_eq_right (by omega), hc.2, ite_eq_right (by simp [admits]; omega)]
    · rw [combineN_turned (cs := cs) h]

/-- A term with a private number in front has no leading guard. -/
theorem leadAtoms_chain {Δ : Ctx} : ∀ {e : Tm Δ a}, 0 < chainLen e → leadAtoms e = []
  | e, h => by
    unfold chainLen at h
    split at h
    · rfl
    · cases h

/-- Evidence for another number of unknowns never checks. -/
theorem other_unknowns (h : chainLen e ≠ n) : checkX (.freeN n ls) ρ e = false := by
  rw [checkX_freeN]
  cases hp : peel n e with
  | none => rfl
  | some body =>
    have hc : chainLen e = n + chainLen body := by rw [peel_spec hp, chainLen_lets]
    show refutesN n ρ (leadAtoms body) ls = false
    rw [leadAtoms_chain (by omega)]
    cases ls with
    | nil => show (allBelow _ n && decide ((0 : Int) < 0)) = false; exact Bool.and_false _
    | cons => rfl

theorem early_unchecked {r : Refusal} (h : earlyN e n ls = some r) : checkX (.freeN n ls) ρ e = false := by
  unfold earlyN at h
  split at h
  · cases h
  · rename_i body hp
    split at h
    · rename_i hn; exact other_unknowns hn
    · rename_i hn
      cases Decidable.not_not.mp hn
      rw [checkX_freeN, hp]
      show refutesN _ ρ (leadAtoms body) ls = false
      unfold refutesN
      split at h
      · rename_i hl; rw [combineN_length hl]
      · obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h
        rw [combineN_turned hp]

end FreeN

/-! ## A sum with the equation of the value -/

/-- The system where every public number is 0. Its coefficients are those of any input. -/
def zeros : Nat → Int := fun _ => 0

/-- `why?`, from the rows. `cons` are those of the equation. -/
def whyRows (n : Nat) (gs cons : List Con) (ls : List Int) : Option Cleap.Bridge.M15Sum.Refusal :=
  if cons.isEmpty then some .unread
  else if ls.length ≠ (gs ++ cons).length then some (.length (gs ++ cons).length ls.length)
  else match firstNeg ls 0 with
    | some (i, l) => some (.negative i l)
    | none =>
      let (A, K) := (combine n (gs ++ cons) ls).getD ([], 0)
      match firstNeg A 0 with
      | some (i, c) => some (.leftover i c)
      | none => if 0 < K then none else some (.holds K)

/-- The last answer is the only one that depends on the constants. -/
def settled : Option Cleap.Bridge.M15Sum.Refusal → Option Cleap.Bridge.M15Sum.Refusal
  | some (.holds _) => none
  | o => o

/-- The rows of the equation, where the value is 0 too. -/
def zeroCons {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List Con :=
  match equation zeros 0 e with
  | some (cs, _) => if (Cleap.Bridge.Diff.edge? ⟨0, cs, 0⟩).isSome then [⟨0, cs, 0⟩, ⟨0, cs.map (-·), 0⟩] else []
  | none => []

/-- Why multipliers for the guards and the equation are refused, where the term alone says it. -/
def earlySum {Γ : Ctx} {a : Ty} (e : Tm Γ a) (ls : List Int) : Option Cleap.Bridge.M15Sum.Refusal :=
  let s := system zeros 0 e
  settled (whyRows s.1 s.2 (zeroCons e) ls)

section Sum

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {ls : List Int}

/-- The coefficients of constraints, without the constants. -/
abbrev shape (gs : List Con) : List (List Int) := gs.map (·.cs)

theorem shape_append {gs cons : List Con} : shape (gs ++ cons) = shape gs ++ shape cons := List.map_append ..

theorem combine_shape {n : Nat} : ∀ {gs gs' : List Con} {ls : List Int}, shape gs = shape gs' → (combine n gs ls).map (·.1) = (combine n gs' ls).map (·.1)
  | [], [], _, _ => by rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | c :: cs, c' :: cs', [], _ => rfl
  | c :: cs, c' :: cs', l :: ls, h => by
    obtain ⟨hc, ht⟩ : c.cs = c'.cs ∧ shape cs = shape cs' := List.cons.inj h
    have ih := combine_shape (n := n) (ls := ls) ht
    unfold combine
    rw [hc]
    cases h1 : combine n cs ls <;> cases h2 : combine n cs' ls <;> rw [h1, h2] at ih
    · cases ih
    · cases ih
    · rename_i p q
      have hp : p.1 = q.1 := Option.some.inj ih
      obtain ⟨A, K⟩ := p; obtain ⟨A', K'⟩ := q
      cases hp
      dsimp only
      split
      · rfl
      · split <;> rfl

theorem whyRows_shape {n : Nat} {gs gs' cons cons' : List Con} (hg : shape gs = shape gs') (hc : shape cons = shape cons') :
    settled (whyRows n gs cons ls) = settled (whyRows n gs' cons' ls) := by
  have hs : shape (gs ++ cons) = shape (gs' ++ cons') := by rw [shape_append, shape_append, hg, hc]
  have hl : (gs ++ cons).length = (gs' ++ cons').length := by simpa using congrArg List.length hs
  have he : cons.isEmpty = cons'.isEmpty := by
    cases cons <;> cases cons' <;> first | rfl | cases hc
  have hA := combine_shape (n := n) (ls := ls) hs
  unfold whyRows
  rw [he, hl]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · have hA : ((combine n (gs ++ cons) ls).getD ([], 0)).1 = ((combine n (gs' ++ cons') ls).getD ([], 0)).1 := by
          cases h1 : combine n (gs ++ cons) ls <;> cases h2 : combine n (gs' ++ cons') ls <;> rw [h1, h2] at hA
          · cases hA
          · cases hA
          · exact Option.some.inj hA
        dsimp only
        rw [hA]
        split
        · rfl
        · split <;> split <;> rfl

theorem atomsCons_shape {Δ : Ctx} {n : Nat} {pub pub' : Nat → Int} : ∀ {g : Nat} {as : List (Atom Δ)}, shape (atomsCons n pub g as) = shape (atomsCons n pub' g as)
  | _, [] => rfl
  | g, a :: as => by
    show shape (atomCons n pub g a ++ atomsCons n pub (g + 1) as) = shape (atomCons n pub' g a ++ atomsCons n pub' (g + 1) as)
    have ha : shape (atomCons n pub g a) = shape (atomCons n pub' g a) := by unfold atomCons; cases a.rel <;> rfl
    rw [shape_append, shape_append, ha, atomsCons_shape (pub' := pub')]

/-- **The guards' coefficients don't depend on the input**, nor how many unknowns there are. -/
theorem system_shape {pub pub' : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} (e : Tm Δ c) :
    (system pub n e).1 = (system pub' n e).1 ∧ shape (system pub n e).2 = shape (system pub' n e).2 := by
  fun_induction system pub n e with
  | case1 n Δ c body ih => exact ih
  | case2 n Δ c e h => unfold system; split
                       · rename_i body; exact absurd rfl (h _)
                       · exact ⟨rfl, atomsCons_shape⟩

theorem equation_shape {pub pub' : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} (e : Tm Δ c) :
    (equation pub n e).map (·.1) = (equation pub' n e).map (·.1) := by
  fun_induction equation pub n e with
  | case1 n Δ c body ih => exact ih
  | case2 n Δ c e h => unfold equation; split
                       · rename_i body; exact absurd rfl (h _)
                       · cases sumView? (afterLead e) <;> rfl

/-- A result that is read as a sum is a number. -/
theorem sumView?_nat {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : (sumView? e).isSome = true) : c = .nat := by
  unfold sumView? at h
  split at h <;> first | rfl | cases h

theorem num?_isSome : ∀ {v : Val .nat}, Total v → v.num?.isSome = true
  | _, .nzero => rfl
  | .succ v, .succ h => by
    have := num?_isSome h
    show (v.num?.map _).isSome = true
    simpa using this

theorem equation_nat {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (h : (equation pub n e).isSome = true) : c = .nat := by
  fun_induction equation pub n e with
  | case1 n Δ c body ih => exact ih h
  | case2 n Δ c e _ => rw [Option.isSome_map] at h; exact sumView?_nat h

/-- **The rows of the equation have the same coefficients at every input and every total value.** Whether they are read doesn't depend on them either. -/
theorem valueCons_shape (hv : Total v) : shape (valueCons ρ e v) = shape (zeroCons e) := by
  have hs := equation_shape (pub := numIx ρ) (pub' := zeros) (n := 0) e
  unfold valueCons zeroCons
  cases he : equation (numIx ρ) 0 e with
  | none =>
    rw [he] at hs
    cases hz : equation zeros 0 e with
    | none => rfl
    | some _ => rw [hz] at hs; cases hs
  | some p =>
    cases equation_nat (pub := numIx ρ) (n := 0) (e := e) (by rw [he]; rfl)
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (num?_isSome hv)
    rw [he] at hs
    cases hz : equation zeros 0 e with
    | none => rw [hz] at hs; cases hs
    | some q =>
      rw [hz] at hs
      obtain ⟨cs, k⟩ := p; obtain ⟨cs', k'⟩ := q
      cases (Option.some.inj hs : cs = cs')
      have hd : (Cleap.Bridge.Diff.edge? ⟨0, cs, k - m⟩).isSome = (Cleap.Bridge.Diff.edge? ⟨0, cs, 0⟩).isSome := by
        unfold Cleap.Bridge.Diff.edge?; rw [Option.isSome_map, Option.isSome_map]
      rw [hm]
      dsimp only
      rw [hd]
      split <;> rfl

/-- **The command's reason is this one**, but for the last question. -/
theorem why?_early (hv : Total v) : settled (why? ρ e v ls) = earlySum e ls := by
  obtain ⟨hn, hg⟩ := system_shape (pub := numIx ρ) (pub' := zeros) (n := 0) e
  show settled (whyRows (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 (valueCons ρ e v) ls) = _
  rw [hn]
  exact whyRows_shape hg (valueCons_shape hv)

theorem settled_some {o : Option Cleap.Bridge.M15Sum.Refusal} {r : Cleap.Bridge.M15Sum.Refusal} (h : settled o = some r) : o = some r := by
  unfold settled at h
  split at h
  · cases h
  · exact h

theorem settled_none {o : Option Cleap.Bridge.M15Sum.Refusal} {r : Cleap.Bridge.M15Sum.Refusal} (h : settled o = none) (ho : o = some r) : ∃ k, r = .holds k := by
  subst ho
  cases r <;> first | exact ⟨_, rfl⟩ | cases h

end Sum

/-! ## The refusal -/

/-- **A refusal from the table, the term and the evidence.** For derivations and other certificates only the table is asked. -/
def early? {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (e : Tm Γ a) (w : Evidence) : Option Refusal :=
  if w.root ∈ tbl.names then match w with
    | .rule (.inl (.freeN n ls)) => earlyN e n ls
    | .sum ls => (earlySum e ls).map .sum
    | _ => none
  else some (.notEnabled w.root)

/-- For a request about every value the claim comes first. -/
def earlyAny? {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (e : Tm Γ a) (w : Evidence) : Option Refusal :=
  if w.scope = .noResult then early? tbl e w else some .oneValue

/-- Evidence that is a list of multipliers. -/
def Multipliers : Evidence → Prop
  | .rule (.inl (.freeN ..)) | .sum _ => True
  | _ => False

/-- The refusals of the last question: the sum of the rows is no contradiction. For `freeN` the command has one reason for a coefficient left over and for a constant that isn't positive. -/
def Last : Refusal → Prop
  | .fails | .sum (.holds _) => True
  | _ => False

section Refusals

variable {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {w : Evidence} {r : Refusal}

/-- **The input needn't be inspected where `early?` answers**: it is the command's refusal, with the reason that comes first, at every input. The value has to be total only where the evidence is about it. -/
theorem refusal?_early (hv : w.scope = .noResult ∨ Total v) (h : early? tbl e w = some r) : refusal? tbl ρ e v w = some r := by
  unfold early? at h
  unfold refusal?
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
    split at h
    · rename_i n ls
      have hc : Evidence.ok ρ e v (.rule (.inl (.freeN n ls))) = false := early_unchecked h
      rw [hc, whyNot_freeN, h]; rfl
    · rename_i ls
      have hv : Total v := hv.resolve_left nofun
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      have hw := settled_some ((why?_early (ρ := ρ) hv).trans hq)
      have hc : Evidence.ok ρ e v (.sum ls) = false := Bool.eq_false_iff.mpr fun ho => by rw [why?_none.mpr ho] at hw; cases hw
      rw [hc]
      show some (match why? ρ e v ls with | some r => Refusal.sum r | none => .fails) = _
      rw [hw]
    · cases h
  · rename_i hr
    rw [ite_eq_right hr]; exact h

/-- **And where it doesn't answer, only the last question is open.** -/
theorem only_last (hw : Multipliers w) (hv : w.scope = .noResult ∨ Total v) (h : early? tbl e w = none) (hr : refusal? tbl ρ e v w = some r) : Last r := by
  unfold early? at h
  unfold refusal? at hr
  split at h
  · rename_i hn
    rw [ite_eq_left hn] at hr
    split at hr
    · cases hr
    · cases Option.some.inj hr
      split at h
      · rw [whyNot_freeN, h]; trivial
      · rename_i ls _
        have hv : Total v := hv.resolve_left nofun
        have hs := (why?_early (ρ := ρ) hv).trans (Option.map_eq_none_iff.mp h)
        show Last (match why? ρ e v ls with | some r => Refusal.sum r | none => .fails)
        cases ho : why? ρ e v ls with
        | none => trivial
        | some q => obtain ⟨k, rfl⟩ := settled_none hs ho; trivial
      · rename_i h1 h2
        cases w with
        | rule c => cases c with
          | inl c => cases c <;> first | exact hw.elim | exact absurd rfl (h1 _ _)
          | inr c => exact hw.elim
        | sum ls => exact absurd rfl (h2 _)
        | guards | value => exact hw.elim
  · cases h

theorem refusalAny?_early (h : earlyAny? tbl e w = some r) : refusalAny? tbl ρ e w = some r := by
  unfold earlyAny? at h
  unfold refusalAny?
  split at h
  · rename_i hs; rw [ite_eq_left hs]; exact refusal?_early (.inl hs) h
  · rename_i hs; rw [ite_eq_right hs]; exact h

theorem onlyAny_last (hw : Multipliers w) (h : earlyAny? tbl e w = none) (hr : refusalAny? tbl ρ e w = some r) : Last r := by
  unfold earlyAny? at h
  unfold refusalAny? at hr
  split at h
  · rename_i hs; rw [ite_eq_left hs] at hr; exact only_last hw (.inl hs) h hr
  · cases h

/-- **So a reason of this kind is one for every input**: evidence that is refused with it here is refused with it everywhere. -/
theorem same_everywhere {ρ' : Env Γ} {v' : Val a} (hw : Multipliers w) (hv : w.scope = .noResult ∨ Total v) (hv' : w.scope = .noResult ∨ Total v')
    (h : refusal? tbl ρ e v w = some r) (hr : ¬ Last r) : refusal? tbl ρ' e v' w = some r := by
  cases he : early? tbl e w with
  | none => exact absurd (only_last hw hv he h) hr
  | some q => rw [refusal?_early hv he] at h; exact h ▸ refusal?_early hv' he

end Refusals

end Cleap.Bridge.M117Early
