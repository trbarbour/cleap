import Cleap.Bridge.M101Prune
import Cleap.Bridge.M108Support

/-!
# Cleap.Bridge.M126Order: unused lines left out, before or after the support is read (step M126, an experiment)

doc/TASK-LEAN-AFTER-976.md M126; doc/reports/REPORT-M126.md. `compact` of step M101 leaves out the lines that a derivation doesn't need. `support` of step M108 collects the guards of the rows that it names, in every line. Do
they commute? Three questions, and each has its own answer.

* **The exact lists.** `support_compact`: the support of the compact derivation is that of the needed lines, `neededSupport`. `support_ext`: two supports are equal as lists where they have the same members.
* **The members.** `compact_less`: none is new. `support_split`: what is lost stands in unused lines only. `support_same_iff`: so nothing is lost exactly where every origin in an unused line is in a needed one too.
* **Whether they are enough.** `both_enough`, `both_enough_value`: for accepted evidence each of the two excludes by itself, and so does every larger set (`enough_guards`, `enough_value`).

`move_compact` says that new row numbers commute with leaving out lines, `trim_prune` that dropping zero multipliers does for a fixed choice of lines. `trim_compact_less`: but the needed lines can get fewer.

**All this but the third question holds for refused evidence too, so it shows nothing about acceptance.** `readSupport` checks the original first. No rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M126Order

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M88Plan (named ruleRows rowOf)
open Cleap.Bridge.M98Source Cleap.Bridge.M101Prune Cleap.Bridge.M108Support

/-! ## The members of a support -/

/-- **What a support has**: the origins of the rows that are named. The side of an equation isn't told. -/
theorem guard_mem {os : List Origin} {D : Derivation} {g : Nat} : g ∈ (support os D).guards ↔ ∃ i ∈ named D, ∃ s, os[i]? = some (.guard g s) := by
  constructor
  · intro h
    obtain ⟨s, h⟩ := gather_from.1 g h
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp h
    exact ⟨i, hi, s, h⟩
  · rintro ⟨i, hi, s, h⟩
    exact of_decide_eq_true (gather_has (List.mem_filterMap.mpr ⟨i, hi, h⟩))

theorem value_mem {os : List Origin} {D : Derivation} : (support os D).value = true ↔ ∃ i ∈ named D, ∃ s, os[i]? = some (.result s) := by
  constructor
  · intro h
    obtain ⟨s, h⟩ := gather_from.2 h
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp h
    exact ⟨i, hi, s, h⟩
  · rintro ⟨i, hi, s, h⟩
    exact gather_has (o := .result s) (List.mem_filterMap.mpr ⟨i, hi, h⟩)

/-- Rising lists with the same members are the same list. -/
theorem rises_ext : ∀ {xs ys : List Nat}, xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ x, x ∈ xs ↔ x ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => nomatch (h y).mpr (.head _)
  | x :: _, [], _, _, h => nomatch (h x).mp (.head _)
  | x :: xs, y :: ys, .cons hx hxs, .cons hy hys, h => by
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp (.head _)) with e | h1
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr (.head _)) with e | h2
        · exact e.symm
        · exact absurd (Nat.lt_trans (hy x h1) (hx y h2)) (Nat.lt_irrefl _)
    subst e
    refine congrArg _ (rises_ext hxs hys fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · rcases List.mem_cons.mp ((h z).mp (.tail _ hz)) with rfl | h1
      · exact absurd (hx z hz) (Nat.lt_irrefl _)
      · exact h1
    · rcases List.mem_cons.mp ((h z).mpr (.tail _ hz)) with rfl | h1
      · exact absurd (hy z hz) (Nat.lt_irrefl _)
      · exact h1

/-- Every member of one is in the other. -/
def Less (S T : Support) : Prop := (∀ g ∈ S.guards, g ∈ T.guards) ∧ (S.value = true → T.value = true)

theorem Less.trans {S T U : Support} (h : Less S T) (h' : Less T U) : Less S U := ⟨fun g hg => h'.1 g (h.1 g hg), fun hv => h'.2 (h.2 hv)⟩

/-- **For supports the exact list says no more than the members.** Their guards rise. -/
theorem support_ext {os os' : List Origin} {D D' : Derivation} (h : Less (support os D) (support os' D')) (h' : Less (support os' D') (support os D)) : support os D = support os' D' := by
  have hg := rises_ext (gather_rises (os := (named D).filterMap (os[·]?))) (gather_rises (os := (named D').filterMap (os'[·]?))) fun x => ⟨h.1 x, h'.1 x⟩
  have hv : (support os D).value = (support os' D').value := by
    cases h1 : (support os D).value with
    | true => exact (h.2 h1).symm
    | false => cases h2 : (support os' D').value with
      | true => exact (h1.symm.trans (h'.2 h2))
      | false => rfl
  show Support.mk _ _ = Support.mk _ _
  exact congr (congrArg Support.mk hg) hv

theorem less_of {os : List Origin} {D D' : Derivation} (h : ∀ i ∈ named D', i ∈ named D) : Less (support os D') (support os D) :=
  ⟨fun _ hg => let ⟨i, hi, s⟩ := guard_mem.mp hg; guard_mem.mpr ⟨i, h i hi, s⟩, fun hv => let ⟨i, hi, s⟩ := value_mem.mp hv; value_mem.mpr ⟨i, h i hi, s⟩⟩

/-! ## The exact list -/

section Lines

variable {keep : Nat → Bool} {D : Derivation}

/-- The rows that the kept lines name, in their order and as often as they are named. -/
def rowsFrom (keep : Nat → Bool) : Nat → List Line → List Nat
  | _, [] => []
  | i, l :: ls => if keep i then ruleRows l.how ++ rowsFrom keep (i + 1) ls else rowsFrom keep (i + 1) ls

theorem rowOf_renumber {s : Src} : rowOf (renumber keep s) = rowOf s := by cases s <;> rfl

theorem ruleRows_renumber : ∀ {R : Rule}, ruleRows (renumberRule keep R) = ruleRows R
  | .div _ _ => rowOf_renumber
  | .sum ps => by
    show (ps.map _).flatMap _ = ps.flatMap _
    rw [List.flatMap_map]
    exact congrArg (List.flatMap · ps) (funext fun _ => rowOf_renumber)

theorem pick_rows : ∀ {ls : List Line} {i : Nat}, (pick keep i ls).flatMap (fun l => ruleRows l.how) = rowsFrom keep i ls
  | [], _ => rfl
  | l :: ls, i => by
    unfold rowsFrom
    cases hk : keep i with
    | true => rw [pick_yes hk, List.flatMap_cons, ruleRows_renumber, pick_rows]; rfl
    | false => rw [pick_no hk, pick_rows]; rfl

/-- **The rows named after lines were left out**, for any choice of lines and any derivation. -/
theorem named_prune : named (prune keep D) = rowsFrom keep 0 D.lines ++ rowOf D.last := by
  show (pick keep 0 D.lines).flatMap _ ++ rowOf (renumber keep D.last) = _
  rw [pick_rows, rowOf_renumber]

theorem mem_rowsFrom {r : Nat} : ∀ {ls : List Line} {i : Nat}, r ∈ rowsFrom keep i ls ↔ ∃ k l, ls[k]? = some l ∧ keep (i + k) = true ∧ r ∈ ruleRows l.how
  | [], _ => ⟨nofun, nofun⟩
  | l :: ls, i => by
    have hs : (∃ k l', (l :: ls)[k]? = some l' ∧ keep (i + k) = true ∧ r ∈ ruleRows l'.how) ↔ (keep i = true ∧ r ∈ ruleRows l.how) ∨ r ∈ rowsFrom keep (i + 1) ls := by
      rw [mem_rowsFrom]
      constructor
      · rintro ⟨k, l', h1, h2, h3⟩
        cases k with
        | zero => cases h1; exact .inl ⟨h2, h3⟩
        | succ k => exact .inr ⟨k, l', h1, by rwa [Nat.add_assoc, Nat.add_comm 1 k], h3⟩
      · rintro (⟨h2, h3⟩ | ⟨k, l', h1, h2, h3⟩)
        · exact ⟨0, l, rfl, h2, h3⟩
        · exact ⟨k + 1, l', h1, by rwa [Nat.add_assoc, Nat.add_comm 1 k] at h2, h3⟩
    rw [hs]
    show r ∈ (if keep i then ruleRows l.how ++ rowsFrom keep (i + 1) ls else rowsFrom keep (i + 1) ls) ↔ _
    cases hk : keep i with
    | true => rw [ite_eq_left rfl, List.mem_append]; exact ⟨Or.imp_left fun h => ⟨rfl, h⟩, Or.imp_left (·.2)⟩
    | false => rw [ite_eq_right Bool.false_ne_true]; exact ⟨.inr, fun h => h.elim (fun h => nomatch h.1) id⟩

theorem mem_named {r : Nat} : r ∈ named D ↔ (∃ (k : Nat) (l : Line), D.lines[k]? = some l ∧ r ∈ ruleRows l.how) ∨ r ∈ rowOf D.last := by
  show r ∈ _ ++ _ ↔ _
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr_left ⟨fun ⟨l, hl, hr⟩ => ?_, fun ⟨k, l, hl, hr⟩ => ⟨l, List.mem_of_getElem? hl, hr⟩⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
  exact ⟨k, l, hk, hr⟩

theorem mem_named_prune {r : Nat} : r ∈ named (prune keep D) ↔ (∃ (k : Nat) (l : Line), D.lines[k]? = some l ∧ keep k = true ∧ r ∈ ruleRows l.how) ∨ r ∈ rowOf D.last := by
  rw [named_prune, List.mem_append, mem_rowsFrom]
  simp only [Nat.zero_add]

/-- **The support of the needed lines**, read from the original derivation. -/
def neededSupport (os : List Origin) (D : Derivation) : Support := gather ((rowsFrom (needed D) 0 D.lines ++ rowOf D.last).filterMap (os[·]?))

/-- **The exact answer**: leaving out the unused lines and then reading the support is reading it from the needed lines. -/
theorem support_compact {os : List Origin} : support os (compact D) = neededSupport os D := by
  show gather ((named (prune (needed D) D)).filterMap _) = _
  rw [named_prune]; rfl

/-! ## The members -/

/-- **Nothing new**, for any lines that are left out. -/
theorem prune_less {os : List Origin} : Less (support os (prune keep D)) (support os D) :=
  less_of fun _ h => mem_named.mpr ((mem_named_prune.mp h).imp_left fun ⟨k, l, h1, _, h3⟩ => ⟨k, l, h1, h3⟩)

theorem compact_less {os : List Origin} : Less (support os (compact D)) (support os D) := prune_less

/-- An origin that stands in an unused line. -/
def Unused (os : List Origin) (D : Derivation) (o : Origin) : Prop := ∃ (k : Nat) (l : Line), D.lines[k]? = some l ∧ needed D k = false ∧ ∃ i ∈ ruleRows l.how, os[i]? = some o

theorem named_split {r : Nat} : r ∈ named D ↔ r ∈ named (compact D) ∨ ∃ (k : Nat) (l : Line), D.lines[k]? = some l ∧ needed D k = false ∧ r ∈ ruleRows l.how := by
  show _ ↔ r ∈ named (prune (needed D) D) ∨ _
  rw [mem_named, mem_named_prune]
  constructor
  · rintro (⟨k, l, h1, h2⟩ | h)
    · cases hk : needed D k with
      | true => exact .inl (.inl ⟨k, l, h1, hk, h2⟩)
      | false => exact .inr ⟨k, l, h1, hk, h2⟩
    · exact .inl (.inr h)
  · rintro ((⟨k, l, h1, _, h2⟩ | h) | ⟨k, l, h1, _, h2⟩)
    · exact .inl ⟨k, l, h1, h2⟩
    · exact .inr h
    · exact .inl ⟨k, l, h1, h2⟩

/-- **What is lost stood in unused lines only.** -/
theorem support_split {os : List Origin} {g : Nat} : g ∈ (support os D).guards ↔ g ∈ (support os (compact D)).guards ∨ ∃ s, Unused os D (.guard g s) := by
  rw [guard_mem, guard_mem]
  constructor
  · rintro ⟨i, hi, s, h⟩
    rcases named_split.mp hi with hi | ⟨k, l, h1, h2, h3⟩
    · exact .inl ⟨i, hi, s, h⟩
    · exact .inr ⟨s, k, l, h1, h2, i, h3, h⟩
  · rintro (⟨i, hi, s, h⟩ | ⟨s, k, l, h1, h2, i, h3, h⟩)
    · exact ⟨i, named_split.mpr (.inl hi), s, h⟩
    · exact ⟨i, named_split.mpr (.inr ⟨k, l, h1, h2, h3⟩), s, h⟩

/-- **When the two orders agree**, exactly: every origin in an unused line is behind a needed one too, up to its side. -/
theorem support_same_iff {os : List Origin} : support os (compact D) = support os D ↔ ∀ o, Unused os D o → (support os (compact D)).has o = true := by
  constructor
  · rintro e o ⟨k, l, h1, h2, i, h3, h⟩
    rw [e]
    exact gather_has (List.mem_filterMap.mpr ⟨i, named_split.mpr (.inr ⟨k, l, h1, h2, h3⟩), h⟩)
  · intro h
    refine support_ext compact_less ⟨fun g hg => ?_, fun hv => ?_⟩
    · rcases support_split.mp hg with hg | ⟨s, hs⟩
      · exact hg
      · exact of_decide_eq_true (h _ hs)
    · obtain ⟨i, hi, s, ho⟩ := value_mem.mp hv
      rcases named_split.mp hi with hi | ⟨k, l, h1, h2, h3⟩
      · exact value_mem.mpr ⟨i, hi, s, ho⟩
      · exact h (.result s) ⟨k, l, h1, h2, i, h3, ho⟩

/-! ## New row numbers and zero multipliers -/

theorem lineOf_move {f : Nat → Nat} {s : Src} : lineOf (moveSrc f s) = lineOf s := by cases s <;> rfl

theorem ruleLines_move {f : Nat → Nat} : ∀ {R : Rule}, ruleLines (moveRule f R) = ruleLines R
  | .div _ _ => lineOf_move
  | .sum ps => by
    show (ps.map _).flatMap _ = ps.flatMap _
    rw [List.flatMap_map]
    exact congrArg (List.flatMap · ps) (funext fun _ => lineOf_move)

theorem collect_map {h : Line → Line} (hh : ∀ l, ruleLines (h l).how = ruleLines l.how) {acc : List Nat} : ∀ {ls : List Line} {i : Nat}, collect i (ls.map h) acc = collect i ls acc
  | [], _ => rfl
  | l :: ls, i => by
    rw [List.map_cons]
    unfold collect
    rw [collect_map hh (ls := ls), hh]

theorem needed_move {f : Nat → Nat} : needed (move f D) = needed D := funext fun i => by
  show decide (i ∈ collect 0 (D.lines.map _) (lineOf (moveSrc f D.last))) = _
  rw [collect_map fun _ => ruleLines_move, lineOf_move]; rfl

/-- What changes a line without looking at its number commutes with leaving out lines. -/
theorem pick_map {h : Line → Line} (hh : ∀ l, h ⟨renumberRule keep l.how, l.says⟩ = ⟨renumberRule keep (h l).how, (h l).says⟩) : ∀ {ls : List Line} {i : Nat}, (pick keep i ls).map h = pick keep i (ls.map h)
  | [], _ => rfl
  | l :: ls, i => by
    rw [List.map_cons]
    cases hk : keep i with
    | true => rw [pick_yes hk, pick_yes hk, List.map_cons, hh, pick_map hh]
    | false => rw [pick_no hk, pick_no hk, pick_map hh]

theorem moveSrc_renumber {f : Nat → Nat} {s : Src} : moveSrc f (renumber keep s) = renumber keep (moveSrc f s) := by cases s <;> rfl

theorem moveRule_renumber {f : Nat → Nat} : ∀ {R : Rule}, moveRule f (renumberRule keep R) = renumberRule keep (moveRule f R)
  | .div d _ => congrArg (Rule.div d) moveSrc_renumber
  | .sum ps => by
    show Rule.sum ((ps.map _).map _) = Rule.sum ((ps.map _).map _)
    rw [List.map_map, List.map_map]
    exact congrArg (fun k => Rule.sum (ps.map k)) (funext fun p => congrArg (Prod.mk p.1) moveSrc_renumber)

/-- **New row numbers commute with leaving out unused lines**, as derivations. So a derivation may be moved to other guards before or after (step M108). -/
theorem move_compact {f : Nat → Nat} : compact (move f D) = move f (compact D) := by
  show prune (needed (move f D)) (move f D) = move f (prune (needed D) D)
  rw [needed_move]
  show Derivation.mk (pick _ 0 (D.lines.map _)) _ = Derivation.mk ((pick _ 0 D.lines).map _) _
  rw [pick_map fun l => congrArg (Line.mk · l.says) moveRule_renumber]
  exact congrArg (Derivation.mk _) moveSrc_renumber.symm

theorem trimRule_renumber : ∀ {R : Rule}, trimRule (renumberRule keep R) = renumberRule keep (trimRule R)
  | .div _ _ => rfl
  | .sum ps => by
    show Rule.sum ((ps.map _).filter _) = Rule.sum ((ps.filter _).map _)
    rw [List.filter_map]; rfl

/-- **Dropping zero multipliers commutes with leaving out any fixed lines.** -/
theorem trim_prune : trim (prune keep D) = prune keep (trim D) := by
  show Derivation.mk ((pick _ 0 D.lines).map _) _ = Derivation.mk (pick _ 0 (D.lines.map _)) _
  rw [pick_map fun l => congrArg (Line.mk · l.says) trimRule_renumber]; rfl

theorem ruleLines_trim : ∀ {R : Rule}, ∀ j ∈ ruleLines (trimRule R), j ∈ ruleLines R
  | .div _ _, _, h => h
  | .sum _, _, h => let ⟨p, hp, h⟩ := List.mem_flatMap.mp h; List.mem_flatMap.mpr ⟨p, (List.mem_filter.mp hp).1, h⟩

/-- Fewer lines can be needed once the zero multipliers are gone, and never more. -/
theorem needed_trim {i : Nat} (hi : i < D.lines.length) (h : needed (trim D) i = true) : needed D i = true := by
  have hl : (trim D).lines.length = D.lines.length := List.length_map _
  refine needed_least (keep := needed D) (D := trim D) ⟨fun i l hl hk j hj hlt => ?_, fun j hj hlt => needed_closed.last j hj (hl ▸ hlt)⟩ (hl.symm ▸ hi) h
  obtain ⟨l', hl', rfl⟩ : ∃ l', D.lines[i]? = some l' ∧ _ = l := Option.map_eq_some_iff.mp (List.getElem?_map ▸ hl)
  exact needed_closed.lines i l' hl' hk j (ruleLines_trim j hj) hlt

/-- **So zero multipliers go first**: that order gives a support that is the same or smaller. -/
theorem trim_compact_less {os : List Origin} : Less (support os (compact (trim D))) (support os (trim (compact D))) := by
  show Less (support os (prune (needed (trim D)) (trim D))) (support os (trim (prune (needed D) D)))
  rw [trim_prune]
  refine less_of fun r h => mem_named_prune.mpr ((mem_named_prune.mp h).imp_left fun ⟨k, l, h1, h2, h3⟩ => ⟨k, l, h1, ?_, h3⟩)
  have hk := (List.getElem?_eq_some_iff.mp h1).1
  rw [show (trim D).lines.length = D.lines.length from List.length_map _] at hk
  exact needed_trim hk h2

end Lines

/-! ## Whether they are enough -/

section Requests

variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {D : Derivation} {keep : Nat → Bool}

/-- **These guards exclude every value by themselves**, whatever stands in the place of the others. -/
def Enough (ρ : Env Γ) (e : Tm Γ c) (S : Support) : Prop := ∀ w, AbsRules.Excl ρ (others S w e)

/-- The same about one value. The equation of the value is always there. -/
def EnoughFor (ρ : Env Γ) (e : Tm Γ c) (v : Val c) (S : Support) : Prop := ∀ w, ¬ Derives ρ (others S w e) v

theorem holds_of {os : List Origin} {S : Support} (hS : ∀ g ∈ (support os D).guards, g ∈ S.guards) {i : Nat} (hi : i ∈ named D) :
    ∀ o, os[i]? = some o → ∀ g s, o = .guard g s → S.holds g = true := fun o ho g s h =>
  decide_eq_true (hS g (of_decide_eq_true (support_keeps hi o ho g s h)))

/-- **Every set of guards that has the support is enough.** Step M108 says it for the support itself. -/
theorem enough_guards (h : checkGuards ρ e D = none) {S : Support} (hS : ∀ g ∈ (guardSupport e D).guards, g ∈ S.guards) : Enough ρ e S := fun w => by
  refine guards_excl (D := moveGuards e (others S w e) D) ?_
  unfold checkGuards at h ⊢
  have hn : (system (numIx ρ) 0 (others S w e)).1 = (system (numIx ρ) 0 e).1 := replace_count
  rw [hn]
  have row : ∀ {e : Tm Γ c} (i : Nat) (r : Con), (system (numIx ρ) 0 e).2[i]? = some r → ∃ o, (guardOrigins e)[i]? = some o ∧ rowAt ρ e .bot o = some r :=
    fun i r h => let ⟨g, s, h1, h2⟩ := guard_row h; ⟨.guard g s, h1, h2⟩
  refine move_check h fun i hi r hr => (follow_row guardOrigins_length row row (fun o ho => ?_) hr).1
  have hk := holds_of hS hi o ho
  refine ⟨replace_at hk, ?_⟩
  obtain ⟨g, s, h1, -⟩ := guard_row hr
  rw [h1] at ho; cases ho
  exact replace_mem (hk g s rfl) (List.mem_of_getElem? h1)

theorem enough_value (h : checkValue ρ e v D = none) (hv : Total v) {S : Support} (hS : ∀ g ∈ (valueSupport ρ e v D).guards, g ∈ S.guards) : EnoughFor ρ e v S := fun w => by
  refine value_excl (D := moveValue ρ e (others S w e) v D) ?_ hv
  unfold checkValue at h ⊢
  have hn : (valueSystem ρ (others S w e) v).1 = (valueSystem ρ e v).1 := replace_count
  rw [hn]
  exact move_check h fun i hi r hr => (follow_row origins_length (fun _ _ => origin_row) (fun _ _ => origin_row)
    (fun o ho => ⟨replace_at (holds_of hS hi o ho), replace_origin (holds_of hS hi o ho) (List.mem_of_getElem? ho)⟩) hr).1

/-- **Both orders give enough guards**, for accepted evidence about every value. The compact one has no more of them. -/
theorem both_enough (h : checkGuards ρ e D = none) : Enough ρ e (guardSupport e D) ∧ Enough ρ e (guardSupport e (compact D)) :=
  ⟨enough_guards h fun _ hg => hg, enough_guards (compact_check h) fun _ hg => hg⟩

theorem both_enough_value (h : checkValue ρ e v D = none) (hv : Total v) : EnoughFor ρ e v (valueSupport ρ e v D) ∧ EnoughFor ρ e v (valueSupport ρ e v (compact D)) :=
  ⟨enough_value h hv fun _ hg => hg, enough_value (compact_check h) hv fun _ hg => hg⟩

/-- **Only the compact one may show that the value plays no part.** Then the evidence is about every value. -/
theorem compact_any (h : checkValue ρ e v D = none) (hs : (valueSupport ρ e v (compact D)).value = false) : checkGuards ρ e (compact D) = none := without_equation (compact_check h) hs

end Requests

/-! ## The original first -/

/-- **The support of the needed lines, for accepted evidence only.** The original is checked before anything is left out. -/
def readSupport (n : Nat) (gs : List Con) (os : List Origin) (D : Derivation) : Except Refused Support := match check n gs D with
  | some r => .error r
  | none => .ok (support os (compact D))

section Read

variable {n : Nat} {gs : List Con} {os : List Origin} {D : Derivation}

/-- A refusal is the original's own, with its own line numbers. -/
theorem read_error {r : Refused} : readSupport n gs os D = .error r ↔ check n gs D = some r := by
  unfold readSupport
  cases check n gs D with
  | none => exact ⟨nofun, nofun⟩
  | some r' => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

theorem read_ok {S : Support} : readSupport n gs os D = .ok S ↔ check n gs D = none ∧ support os (compact D) = S := by
  unfold readSupport
  cases check n gs D with
  | none => exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun h => congrArg _ h.2⟩
  | some r' => exact ⟨nofun, fun h => nomatch h.1⟩

end Read

end Cleap.Bridge.M126Order
