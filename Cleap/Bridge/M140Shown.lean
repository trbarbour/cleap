import Cleap.Bridge.M122Source
import Cleap.Bridge.M126Order

/-!
# Cleap.Bridge.M140Shown: the guards behind a refusal, as numbers of the original term (step M140, an experiment)

doc/TASK-LEAN-AFTER-1033.md M140; doc/reports/REPORT-M140.md. From accepted evidence comes a short list of guards, and the term with only those guards. Three things have to fit together: the numbers that are shown,
the shorter term, and the evidence, whose references change when guards go.

* `explain`: the original is checked first. Then zero multipliers and unused lines go (step M126), and the support is read. A refusal is the original's own.
* `shorter`: the term without the guards that aren't shown (step M122). `carried`: the evidence with its references changed.
* `clear_settled`: **the condition of step M122 always holds here.** A choice that lets a private number move to the front would leave no row at all, and no evidence is accepted then.
* `carried_check`: **the carried evidence is accepted for the shorter term.** So the guards that are shown, with the value's equation if it is, are enough (`shown_excludes`). `shown_enough`: also with the other guards replaced
  (step M108), where the numbers are the original's.
* `places_shown`: **guard `j` of the shorter term is the `j`-th number that is shown.** `carried_source`: each row that the carried evidence names comes from the same row of the original. `carried_support`: and it needs each
  of the shorter term's guards.

A list that is shown is enough. It isn't claimed to be smallest. No rule, table, command or message reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M140Shown

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx afterLead sumView?)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M88Plan (named ruleRows rowOf)
open Cleap.Bridge.M98Source Cleap.Bridge.M101Prune Cleap.Bridge.M108Support Cleap.Bridge.M126Order
open Cleap.Bridge.M122Source hiding keepFrom

/-! ## Origins of the rows of a request -/

section Terms

variable {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c} {v? : Option (Val c)}

/-- The origins of a request's rows: those of steps M98 and M108. -/
def requestOrigins (ρ : Env Γ) (e : Tm Γ c) : Option (Val c) → List Origin
  | none => guardOrigins e
  | some v => origins ρ e v

theorem guardRows_origins {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} : (guardRows pub n e).map (·.1) = guardOrigins e :=
  List.map_fst_zip (by rw [List.length_map, guardOrigins_length (pub := pub) (n := n)]; exact Nat.le_refl _)

theorem tagged_origins : (tagged ρ e v?).map (·.1) = requestOrigins ρ e v? := by
  cases v? with
  | none => exact guardRows_origins
  | some v =>
    show List.map _ (_ ++ _) = _ ++ _
    rw [List.map_append, guardRows_origins]
    refine congrArg (_ ++ ·) ?_
    unfold valueRows
    rw [valueCons_eq]
    unfold equationRows
    split
    · split
      · split <;> rfl
      · rfl
    · rfl

theorem atom_origin {Δ : Ctx} : ∀ {as : List (Atom Δ)} {b : Nat}, ∀ o ∈ atomOrigins b as, ∃ g s, o = .guard g s ∧ g < b + as.length
  | [], _, _, h => nomatch h
  | a :: as, b, o, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact ⟨b, s, rfl, by rw [List.length_cons]; omega⟩
    · obtain ⟨g, s, rfl, hg⟩ := atom_origin o h
      exact ⟨g, s, rfl, by rw [List.length_cons]; omega⟩

/-- A guard's row has the number of a leading guard. -/
theorem guard_origin {Δ : Ctx} {c : Ty} {e : Tm Δ c} : ∀ o ∈ guardOrigins e, ∃ g s, o = .guard g s ∧ g < guardCount e := by
  fun_induction guardCount e with
  | case1 _ _ _ ih => exact ih
  | case2 _ _ e hne =>
    rw [origins_flat hne]
    intro o ho
    obtain ⟨g, s, h, hg⟩ := atom_origin o ho
    exact ⟨g, s, h, by rwa [Nat.zero_add] at hg⟩

/-- Where a private number is bound right after the guards, no equation is read. -/
theorem equation_none {pub : Nat → Int} {n : Nat} {Δ : Ctx} {c : Ty} {e : Tm Δ c} {body : Tm (.nat :: (after e).1) c} (h : (after e).2 = .let_ .free body) : equation pub n e = none := by
  fun_induction equation pub n e with
  | case1 _ _ _ _ ih => exact ih h
  | case2 n Δ c e hne =>
    have ha : after e = ⟨Δ, afterLead e⟩ := by
      unfold after
      split
      · exact (hne _ rfl).elim
      · rfl
    revert body
    rw [ha]
    intro body h
    have h : afterLead e = .let_ .free body := h
    rw [h, show sumView? (.let_ .free body) = none by cases c <;> rfl]; rfl

/-- The rows of a request come from its guards, or from an equation that is read. -/
theorem request_origin {o : Origin} (h : o ∈ requestOrigins ρ e v?) : (∃ g s, o = .guard g s ∧ g < guardCount e) ∨ (v? ≠ none ∧ equation (numIx ρ) 0 e ≠ none) := by
  cases v? with
  | none => exact .inl (guard_origin o h)
  | some v =>
    rcases List.mem_append.mp h with h | h
    · exact .inl (guard_origin o h)
    · refine .inr ⟨nofun, fun he => ?_⟩
      rw [valueCons_eq, he] at h
      cases h

/-! ## What is shown -/

/-- The evidence without what it doesn't need: first the zero multipliers, then the unused lines (step M126). -/
def settle (D : Derivation) : Derivation := compact (trim D)

/-- **The guards to show**, by their numbers in the term, and whether the requested value plays a part. -/
def shown (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Support := support (requestOrigins ρ e v?) (settle D)

/-- The term with the shown guards only. -/
def shorter (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Tm Γ c := drop (shown ρ e v? D).holds e

/-- What is still asked: nothing about the value where it plays no part. -/
def asked (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Option (Val c) := if (shown ρ e v? D).value then v? else none

/-- The new number of a row that is kept. -/
def rowTo (keep : Nat → Bool) (value : Bool) (ts : List (Origin × Row)) : Nat → Nat := before fun i => ts[i]?.any fun t => kept keep value t.1

/-- **The evidence for the shorter term**: each row by its new number. -/
def carried (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Derivation :=
  move (rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?)) (settle D)

variable {D : Derivation}

/-- The check of a request. -/
def checkRequest (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Option Refused := check (request ρ e v?).1 (request ρ e v?).2 D

theorem settle_check (h : checkRequest ρ e v? D = none) : checkRequest ρ e v? (settle D) = none := compact_check (trim_check h)

/-- Nothing is shown that the evidence doesn't name. -/
theorem shown_less : Less (shown ρ e v? D) (support (requestOrigins ρ e v?) D) := compact_less.trans trim_support

/-- A row that accepted evidence names, with its origin. -/
theorem named_row (h : checkRequest ρ e v? D = none) {i : Nat} (hi : i ∈ named D) : ∃ t, (tagged ρ e v?)[i]? = some t := by
  obtain ⟨r, hr⟩ := named_there h i hi
  have : ((tagged ρ e v?).map (·.2))[i]? = ((request ρ e v?).2.map bare)[i]? := congrArg (·[i]?) (tagged_rows v?)
  rw [List.getElem?_map, List.getElem?_map, hr] at this
  exact let ⟨t, ht, _⟩ := Option.map_eq_some_iff.mp this; ⟨t, ht⟩

theorem origin_at {i : Nat} {t : Origin × Row} (h : (tagged ρ e v?)[i]? = some t) : (requestOrigins ρ e v?)[i]? = some t.1 := by
  rw [← tagged_origins, List.getElem?_map, h]; rfl

/-- **What the evidence names is kept.** -/
theorem named_kept {i : Nat} (hi : i ∈ named (settle D)) {t : Origin × Row} (ht : (tagged ρ e v?)[i]? = some t) : kept (shown ρ e v? D).holds (shown ρ e v? D).value t.1 = true := by
  have h := origin_at ht
  cases ho : t.1 with
  | guard g s => exact decide_eq_true (guard_mem.mpr ⟨i, hi, s, ho ▸ h⟩)
  | result s => exact value_mem.mpr ⟨i, hi, s, ho ▸ h⟩

theorem shown_bound {g : Nat} (h : g ∈ (shown ρ e v? D).guards) : g < guardCount e := by
  obtain ⟨i, _, s, hi⟩ := guard_mem.mp h
  have : ∀ {o : Origin}, o ∈ requestOrigins ρ e v? → o = .guard g s → g < guardCount e := by
    intro o ho e'
    subst e'
    cases v? with
    | none => obtain ⟨_, _, h, hg⟩ := guard_origin _ ho; cases h; exact hg
    | some v =>
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨_, _, h, hg⟩ := guard_origin _ ho; cases h; exact hg
      · have := List.mem_of_mem_take ho
        rcases List.mem_cons.mp this with h | h
        · cases h
        · cases List.mem_singleton.mp h
  exact this (List.mem_of_getElem? hi) rfl

/-- **No private number moves to the front**, for accepted evidence. With no guard shown and such a number behind the guards there is no equation either. Then the evidence would name no row, and nothing follows from none. -/
theorem clear_settled (h : checkRequest ρ e v? D = none) : Clear (shown ρ e v? D).holds e := by
  cases hg : (shown ρ e v? D).guards with
  | cons g gs =>
    have hm : g ∈ (shown ρ e v? D).guards := by rw [hg]; exact .head _
    exact clear_of_kept (shown_bound hm) (decide_eq_true hm)
  | nil =>
    refine clear_of_after fun body hb => ?_
    refine named_sound (y := []) (settle_check h) fun i hi => ?_
    obtain ⟨t, ht⟩ := named_row (settle_check h) hi
    have hk := named_kept hi ht
    rcases request_origin (List.mem_of_getElem? (origin_at ht)) with ⟨g, s, e', _⟩ | ⟨_, he⟩
    · rw [e'] at hk
      have : g ∈ (shown ρ e v? D).guards := of_decide_eq_true hk
      rw [hg] at this; cases this
    · exact absurd (equation_none hb) he

/-! ## The evidence for the shorter term -/

/-- The kept rows, with or without the value's equation. -/
theorem tagged_shown {keep : Nat → Bool} {value : Bool} (hc : Clear keep e) : (tagged ρ (drop keep e) (if value then v? else none)).map (fun t => (back (places keep e) t.1, t.2)) =
    ((tagged ρ e v?).filter fun t => kept keep value t.1).map fun t => (some t.1, t.2) := by
  cases value with
  | true => exact tagged_drop hc v?
  | false => cases v? with
    | none => exact guardRows_drop hc
    | some v => exact tagged_drop_value hc

/-- **Each row that the evidence names is there again**, with the same coefficients and constant, and it traces back to the same origin. -/
theorem carried_source (h : checkRequest ρ e v? D = none) {i : Nat} (hi : i ∈ named (settle D)) : ∃ t t', (tagged ρ e v?)[i]? = some t ∧
    (tagged ρ (shorter ρ e v? D) (asked ρ e v? D))[rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?) i]? = some t' ∧
      t'.2 = t.2 ∧ back (places (shown ρ e v? D).holds e) t'.1 = some t.1 := by
  obtain ⟨t, ht⟩ := named_row (settle_check h) hi
  have hk := named_kept hi ht
  have hp : (rowPlaces (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?))[rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?) i]? = some i := by
    refine ahead_back (List.getElem?_eq_some_iff.mp ht).1 ?_
    exact ite_eq_left (show (tagged ρ e v?)[i]?.any _ = true by rw [ht]; exact hk)
  have hl := lookup_of (tagged_shown (v? := v?) (clear_settled h) (ρ := ρ) (value := (shown ρ e v? D).value)) (rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?) i)
  rw [hp] at hl
  have hl : _ = ((tagged ρ e v?)[i]?).map _ := hl
  rw [ht] at hl
  obtain ⟨t', h1, h2⟩ := Option.map_eq_some_iff.mp hl
  have h3 := congrArg Prod.snd h2
  have h4 := congrArg Prod.fst h2
  exact ⟨t, t', ht, h1, h3, h4⟩

/-- Step M108's `move_check` for rows without their guards' numbers, which change when guards go. -/
theorem move_bare {n : Nat} {gs gs' : List Con} {f : Nat → Nat} (h : check n gs D = none) (hs : ∀ i ∈ named D, ∀ r, gs[i]?.map bare = some r → gs'[f i]?.map bare = some r) : check n gs' (move f D) = none := by
  obtain ⟨hf, r, hr, he⟩ := check_none.mp h
  have hm : ∀ {b : Nat} {s : Src} {r : Row}, (∀ i ∈ rowOf s, i ∈ named D) → find n gs D.lines b s = .ok r → find n gs' (D.lines.map fun l => { l with how := moveRule f l.how }) b (moveSrc f s) = .ok r := by
    intro b s r hi e
    rw [find_says (f := fun l => { l with how := moveRule f l.how }) fun _ => rfl]
    cases s with
    | line _ | unknown _ => exact e
    | row i =>
      obtain ⟨h1, h2⟩ := find_row.mp e
      exact find_row.mpr ⟨hs i (hi i (.head _)) r h1, h2⟩
  refine check_none.mpr ⟨firstWrong_map (all := D.lines) fun k l e => wrong_of ?_, r, ?_, he⟩
  · refine derive_move (fun s hi r hr => hm (fun i hm => ?_) hr) (wrong_none (firstWrong_none hf k l e))
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_of_getElem? e, hi i hm⟩)
  · show find n gs' (D.lines.map _) (D.lines.map _).length (moveSrc f D.last) = _
    rw [List.length_map]
    exact hm (fun i hm => List.mem_append_right _ hm) hr

theorem row_at {i : Nat} : (request ρ e v?).2[i]?.map bare = (tagged ρ e v?)[i]?.map (·.2) := by
  rw [← List.getElem?_map, ← List.getElem?_map, tagged_rows]

theorem asked_count {b : Bool} : (request ρ e (if b then v? else none)).1 = (request ρ e v?).1 := by cases b <;> cases v? <;> rfl

/-- **The carried evidence is accepted for the shorter term.** -/
theorem carried_check (h : checkRequest ρ e v? D = none) : checkRequest ρ (shorter ρ e v? D) (asked ρ e v? D) (carried ρ e v? D) = none := by
  have hn : (request ρ (shorter ρ e v? D) (asked ρ e v? D)).1 = (request ρ e v?).1 := asked_count.trans (request_drop (clear_settled h) v?)
  unfold checkRequest
  rw [hn]
  refine move_bare (settle_check h) fun i hi r hr => ?_
  obtain ⟨t, t', h1, h2, h3, -⟩ := carried_source h hi
  rw [row_at, h1] at hr
  cases hr
  rw [row_at, h2]
  exact congrArg some h3

/-! ## What it means -/

/-- There is no result, or the requested value is none. -/
def Excluded (ρ : Env Γ) (e : Tm Γ c) : Option (Val c) → Prop
  | none => AbsRules.Excl ρ e
  | some v => Total v → ¬ Derives ρ e v

theorem check_excluded (h : checkRequest ρ e v? D = none) : Excluded ρ e v? := by
  cases v? with
  | none => exact guards_excl h
  | some v => exact fun hv => value_excl h hv

/-- **What is shown is enough**: the term with these guards alone has no result, or not the requested one if the value is shown. -/
theorem shown_excludes (h : checkRequest ρ e v? D = none) : Excluded ρ (shorter ρ e v? D) (asked ρ e v? D) := check_excluded (carried_check h)

theorem settle_any (h : checkRequest ρ e v? D = none) (hv : (shown ρ e v? D).value = false) : checkGuards ρ e (settle D) = none := by
  cases v? with
  | none => exact settle_check h
  | some v => exact without_equation (settle_check (v? := some v) h) hv

/-- **The same on the original term**: whatever stands in the place of the guards that aren't shown. No number changes there. -/
theorem shown_enough (h : checkRequest ρ e v? D = none) (w : Other) : Excluded ρ (others (shown ρ e v? D) w e) (asked ρ e v? D) := by
  cases hv : (shown ρ e v? D).value with
  | false =>
    unfold asked
    rw [hv]
    refine enough_guards (settle_any h hv) (fun g hg => ?_) w
    obtain ⟨i, hi, s, ho⟩ := guard_mem.mp hg
    refine guard_mem.mpr ⟨i, hi, s, ?_⟩
    cases v? with
    | none => exact ho
    | some v => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1).trans ho
  | true =>
    unfold asked
    rw [hv]
    cases v? with
    | none => exact enough_guards (settle_check (v? := none) h) (fun _ hg => hg) w
    | some v => exact fun ht => enough_value (settle_check (v? := some v) h) ht (fun _ hg => hg) w

/-- **The numbers that are shown are the way back**: guard `j` of the shorter term is the `j`-th of them. -/
theorem places_shown : places (shown ρ e v? D).holds e = (shown ρ e v? D).guards :=
  rises_ext placesFrom_rises gather_rises fun _ => mem_placesFrom.trans
    ⟨fun ⟨_, _, h⟩ => of_decide_eq_true h, fun h => ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact shown_bound h, decide_eq_true h⟩⟩

theorem keepFrom_length {α : Type} {keep : Nat → Bool} : ∀ {as : List α} {g : Nat}, (M122Source.keepFrom keep g as).length = (placesFrom keep g as.length).length
  | [], _ => rfl
  | a :: as, g => by
    show (if keep g then a :: M122Source.keepFrom keep (g + 1) as else M122Source.keepFrom keep (g + 1) as).length = (if keep g then g :: placesFrom keep (g + 1) as.length else placesFrom keep (g + 1) as.length).length
    split
    · exact congrArg (· + 1) keepFrom_length
    · exact keepFrom_length

theorem drop_count {keep : Nat → Bool} {Δ : Ctx} {c : Ty} {e : Tm Δ c} (hc : Clear keep e) : guardCount (drop keep e) = (places keep e).length := by
  unfold places
  fun_induction guardCount e with
  | case1 _ _ _ ih => exact ih hc
  | case2 _ _ e hne =>
    unfold Clear at hc
    unfold drop
    split at hc
    · exact (hne _ rfl).elim
    · unfold guardCount
      split
      · rename_i h; exact (hc _ h).elim
      · rw [dropFrom_atoms, keepFrom_length]

/-- The shorter term has exactly the shown guards. -/
theorem shorter_count (h : checkRequest ρ e v? D = none) : guardCount (shorter ρ e v? D) = (shown ρ e v? D).guards.length := by
  rw [← places_shown]; exact drop_count (clear_settled h)

/-- (Core's `List.pairwise_lt_range` uses the axiom of choice.) -/
theorem range_rises : ∀ {n : Nat}, (List.range n).Pairwise (· < ·)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    exact ⟨range_rises, .cons nofun .nil, fun a ha b hb => List.mem_singleton.mp hb ▸ List.mem_range.mp ha⟩

/-- **The carried evidence rests on every guard that is left**, and on the value where it is shown. -/
theorem carried_support (h : checkRequest ρ e v? D = none) : support (requestOrigins ρ (shorter ρ e v? D) (asked ρ e v? D)) (carried ρ e v? D) =
    ⟨List.range (shown ρ e v? D).guards.length, (shown ρ e v? D).value⟩ := by
  have hg : ∀ j, j ∈ (support (requestOrigins ρ (shorter ρ e v? D) (asked ρ e v? D)) (carried ρ e v? D)).guards ↔ j ∈ List.range (shown ρ e v? D).guards.length := by
    intro j
    rw [List.mem_range, guard_mem]
    constructor
    · rintro ⟨k, hk, s, ho⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (named_move (f := rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?)) (D := settle D) ▸ hk)
      obtain ⟨t, t', _, h2, _, h4⟩ := carried_source h hi
      rw [show t'.1 = Origin.guard j s from Option.some.inj ((origin_at h2).symm.trans ho), places_shown] at h4
      obtain ⟨g, hg, _⟩ := Option.map_eq_some_iff.mp h4
      exact (List.getElem?_eq_some_iff.mp hg).1
    · intro hj
      obtain ⟨i, hi, s, ho⟩ := guard_mem.mp (List.getElem_mem hj)
      obtain ⟨t, t', h1, h2, _, h4⟩ := carried_source h hi
      refine ⟨_, by rw [carried, named_move]; exact List.mem_map.mpr ⟨i, hi, rfl⟩, s, (origin_at h2).trans (congrArg some ?_)⟩
      have ht : t.1 = .guard _ s := Option.some.inj ((origin_at h1).symm.trans ho)
      rw [ht, places_shown] at h4
      cases ho' : t'.1 with
      | result _ => rw [ho'] at h4; cases h4
      | guard j' s' =>
        rw [ho'] at h4
        obtain ⟨g, hg, h5⟩ := Option.map_eq_some_iff.mp h4
        cases h5
        obtain ⟨hj', hg⟩ := List.getElem?_eq_some_iff.mp hg
        have hp : (shown ρ e v? D).guards.Pairwise (· < ·) := gather_rises
        have : j' = j := by
          rcases Nat.lt_trichotomy j' j with hl | he | hl
          · exact absurd (List.pairwise_iff_getElem.mp hp j' j hj' hj hl) (by omega)
          · exact he
          · exact absurd (List.pairwise_iff_getElem.mp hp j j' hj hj' hl) (by omega)
        rw [this]
  have hv : (support (requestOrigins ρ (shorter ρ e v? D) (asked ρ e v? D)) (carried ρ e v? D)).value = true ↔ (shown ρ e v? D).value = true := by
    rw [value_mem]
    constructor
    · rintro ⟨k, hk, s, ho⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (named_move (f := rowTo (shown ρ e v? D).holds (shown ρ e v? D).value (tagged ρ e v?)) (D := settle D) ▸ hk)
      obtain ⟨t, t', h1, h2, _, h4⟩ := carried_source h hi
      rw [show t'.1 = Origin.result s from Option.some.inj ((origin_at h2).symm.trans ho)] at h4
      exact value_mem.mpr ⟨i, hi, s, (origin_at h1).trans h4.symm⟩
    · intro hv
      obtain ⟨i, hi, s, ho⟩ := value_mem.mp hv
      obtain ⟨t, t', h1, h2, _, h4⟩ := carried_source h hi
      refine ⟨_, by rw [carried, named_move]; exact List.mem_map.mpr ⟨i, hi, rfl⟩, s, (origin_at h2).trans (congrArg some ?_)⟩
      rw [show t.1 = Origin.result s from Option.some.inj ((origin_at h1).symm.trans ho)] at h4
      cases ho' : t'.1 with
      | guard _ _ => rw [ho'] at h4; obtain ⟨_, _, h5⟩ := Option.map_eq_some_iff.mp h4; cases h5
      | result _ => rw [ho'] at h4; exact Option.some.inj h4
  have e1 := rises_ext gather_rises range_rises hg
  have e2 := Bool.eq_iff_iff.mpr hv
  exact congr (congrArg Support.mk e1) e2

/-! ## The original first -/

/-- An explanation: the shown guards, and the evidence for the term with only these. -/
structure Explained where
  shown : Support
  evidence : Derivation
  deriving DecidableEq, Repr

/-- **The original evidence is checked before anything is left out.** -/
def explain (ρ : Env Γ) (e : Tm Γ c) (v? : Option (Val c)) (D : Derivation) : Except Refused Explained := match checkRequest ρ e v? D with
  | some r => .error r
  | none => .ok ⟨shown ρ e v? D, carried ρ e v? D⟩

/-- A refusal is the original's, with its own line. -/
theorem explain_error {r : Refused} : explain ρ e v? D = .error r ↔ checkRequest ρ e v? D = some r := by
  unfold explain
  cases checkRequest ρ e v? D with
  | none => exact ⟨nofun, nofun⟩
  | some r' => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- **An explanation is right**: its evidence is accepted for the term with the shown guards, and that term is excluded. -/
theorem explain_ok {x : Explained} (h : explain ρ e v? D = .ok x) : checkRequest ρ (drop x.shown.holds e) (if x.shown.value then v? else none) x.evidence = none ∧
    Excluded ρ (drop x.shown.holds e) (if x.shown.value then v? else none) ∧ ∀ w, Excluded ρ (others x.shown w e) (if x.shown.value then v? else none) := by
  unfold explain at h
  cases hc : checkRequest ρ e v? D with
  | some r => rw [hc] at h; cases h
  | none =>
    rw [hc] at h
    cases h
    exact ⟨carried_check hc, shown_excludes hc, shown_enough hc⟩

end Terms

end Cleap.Bridge.M140Shown
