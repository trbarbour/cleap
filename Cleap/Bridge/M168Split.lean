import Cleap.Bridge.M158Value
import Cleap.Bridge.M34Split

/-!
# Cleap.Bridge.M168Split: what evidence with one case split excludes, and the guards behind it (step M168, an experiment)

doc/TASK-LEAN-AFTER-1258.md M168; doc/reports/REPORT-M168.md. Step M158 reads one sum of rows. Such a sum excludes everything on one side of the requested value as well, so it never excludes a value between two results. **Here
an unknown is at most `k` or at least `k + 1`, and each case has its own sum.** It has a multiplier for each row of the request, in M158's order, and one for the assumption of its case.

* `Split`, `splitOk`: the evidence, with both cases always there. The check builds the assumptions from one unknown and one `k`.
* `case_beyond`: what one case says of the numbers that keep to its assumption.
* `Joint`: what both cases exclude: every value, all up to the requested one, all from it on, or **only this value** (`join`). `shorter_split`, `others_split`: that much is excluded, on the term with the shown guards alone, and
  with any others beside them.
* `between_only`: evidence for a value between two results always has the scope `only`. `value_kept`: as soon as the query has a result, the value is shown.
* `idle_below`, `idle_above`: a case that doesn't use its assumption is a sum of step M158 for all numbers, so no split is needed. `explain` says so.
* `shorter_accepts`: the multipliers that are left are accepted on the shorter term, by the same check.

Only one split at the top is read, with one sum in each case. No rule, table, command or message reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M168Split

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M13Sum (combine sumOk)
open Cleap.Bridge.M15Sum (valueSumOk valueCons_rows)
open Cleap.Bridge.M34Split (atMost atLeast atMost_iff atLeast_iff)
open Cleap.Bridge.M98Source (Origin guardOrigins)
open Cleap.Bridge.M108Support (Support Other others gather gather_has gather_from)
open Cleap.Bridge.M122Source
open Cleap.Bridge.M140Shown (requestOrigins tagged_origins guard_origin equation_none)
open Cleap.Bridge.M149Multipliers (taken guards mem_guards)
open Cleap.Bridge.M158Value

/-! ## The evidence -/

/-- The sum of one case: a multiplier for each row of the request, and one for the case's assumption. -/
structure Case where
  rows : List Int
  assumed : Int
  deriving DecidableEq, Repr

/-- **The unknown at position `unknown` is at most `k`, or at least `k + 1`.** There is no form for a case that is left open. -/
structure Split where
  unknown : Nat
  k : Nat
  below : Case
  above : Case
  deriving DecidableEq, Repr

/-- Whether the sum contradicts itself, for the rows `gs` and the assumption `c`. -/
def caseOk (n : Nat) (gs : List Con) (c : Con) (x : Case) : Bool := sumOk (gs ++ [c]) (List.replicate n 0) (x.rows ++ [x.assumed])

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {s : Split} {x : Case}

/-- **The check**, for one requested value. -/
def splitOk (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Bool :=
  let r := valueSystem ρ e v
  !(valueCons ρ e v).isEmpty && decide (s.unknown < r.1) && caseOk r.1 r.2 (atMost r.1 s.unknown s.k) s.below && caseOk r.1 r.2 (atLeast r.1 s.unknown s.k) s.above

/-- The parts of the check. -/
structure Accepted (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Prop where
  read : (valueCons ρ e v).isEmpty = false
  unknown : s.unknown < (system (numIx ρ) 0 e).1
  below : caseOk (system (numIx ρ) 0 e).1 (valueSystem ρ e v).2 (atMost (system (numIx ρ) 0 e).1 s.unknown s.k) s.below = true
  above : caseOk (system (numIx ρ) 0 e).1 (valueSystem ρ e v).2 (atLeast (system (numIx ρ) 0 e).1 s.unknown s.k) s.above = true

theorem splitOk_iff : splitOk ρ e v s = true ↔ Accepted ρ e v s := by
  unfold splitOk
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun h => ⟨⟨⟨h.read, h.unknown⟩, h.below⟩, h.above⟩⟩

/-! ## Multipliers and rows -/

theorem combine_some_length {n : Nat} : ∀ {cs : List Con} {ls : List Int} {p : List Int × Int}, combine n cs ls = some p → ls.length = cs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
  | c :: cs, l :: ls, _, h => by
    unfold combine at h
    split at h
    · cases h
    · rename_i hq; exact congrArg (· + 1) (combine_some_length hq)

/-- An accepted case has one multiplier for each row of the request. -/
theorem case_length {n : Nat} {gs : List Con} {c : Con} (h : caseOk n gs c x = true) : x.rows.length = gs.length := by
  obtain ⟨q, hq⟩ := combine_none h
  have := combine_some_length hq
  rw [List.length_append, List.length_append] at this
  exact Nat.succ.inj this

/-- **What a case shows**: numbers that satisfy its assumption and all the rows that it takes can't be. -/
theorem case_refutes {n : Nat} {gs : List Con} {c : Con} (h : caseOk n gs c x = true) {y : List Nat} (hl : y.length = n) (hc : c.holds y = true)
    (hy : ∀ i g, gs[i]? = some g → taken x.rows i = true → g.holds y = true) : False := by
  refine taken_refutes h hl fun i g hg ht => ?_
  by_cases hi : i < gs.length
  · rw [List.getElem?_append_left hi] at hg
    refine hy i g hg ?_
    unfold taken at ht ⊢
    rwa [List.getElem?_append_left (by rw [case_length h]; exact hi)] at ht
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hg
    cases List.mem_singleton.mp (List.mem_of_getElem? hg)
    exact hc

/-! ## What is shown -/

/-- The guards with a multiplier in one of the cases, and whether the requested value has one. The assumption isn't among them. -/
def shownBy (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Support :=
  gather ((guards s.below.rows ++ guards s.above.rows).filterMap ((requestOrigins ρ e (some v))[·]?))

/-- A case of the split. -/
def Split.Has (s : Split) (x : Case) : Prop := x = s.below ∨ x = s.above

theorem taken_shown (hx : s.Has x) {i : Nat} (hi : taken x.rows i = true) {o : Origin} (ho : (requestOrigins ρ e (some v))[i]? = some o) :
    (shownBy ρ e v s).has o = true :=
  gather_has (List.mem_filterMap.mpr ⟨i, by
    rcases hx with rfl | rfl
    · exact List.mem_append_left _ (mem_guards.mpr hi)
    · exact List.mem_append_right _ (mem_guards.mpr hi), ho⟩)

theorem shownBy_guard {g : Nat} (hg : g ∈ (shownBy ρ e v s).guards) : g < guardCount e := by
  obtain ⟨d, hs⟩ := gather_from.1 g hg
  obtain ⟨i, -, ho⟩ := List.mem_filterMap.mp hs
  rcases List.mem_append.mp (List.mem_of_getElem? ho) with ho | ho
  · obtain ⟨_, _, h, hb⟩ := guard_origin _ ho; cases h; exact hb
  · rcases List.mem_cons.mp (List.mem_of_mem_take ho) with h | h
    · cases h
    · cases List.mem_singleton.mp h

theorem clear_shownBy (h : (valueCons ρ e v).isEmpty = false) : Clear (shownBy ρ e v s).holds e := by
  cases hg : (shownBy ρ e v s).guards with
  | cons g gs =>
    have hm : g ∈ (shownBy ρ e v s).guards := by rw [hg]; exact .head _
    exact clear_of_kept (shownBy_guard hm) (decide_eq_true hm)
  | nil =>
    refine clear_of_after fun body hb => ?_
    obtain ⟨cs, k, m, he, -⟩ := valueCons_rows h
    rw [equation_none hb] at he; cases he

/-- **The row of a guard that is kept** is a row of the term without the others. -/
theorem kept_row {keep : Nat → Bool} (hc : Clear keep e) {i : Nat} {c : Con} (hi : (system (numIx ρ) 0 e).2[i]? = some c) (hk : ∀ g d, (guardOrigins e)[i]? = some (.guard g d) → keep g = true) :
    ∃ c' ∈ (system (numIx ρ) 0 (drop keep e)).2, bare c' = bare c := by
  have hr : ((guardRows (numIx ρ) 0 e).map (·.2))[i]? = some (bare c) := by rw [guardRows_bare, List.getElem?_map, hi]; rfl
  rw [List.getElem?_map] at hr
  obtain ⟨t, ht, htc⟩ := Option.map_eq_some_iff.mp hr
  have ho : (guardOrigins e)[i]? = some t.1 := by rw [← M140Shown.guardRows_origins (pub := numIx ρ) (n := 0), List.getElem?_map, ht]; rfl
  have hk' : kept keep false t.1 = true := by
    obtain ⟨g, d, hg, -⟩ := guard_origin _ (List.mem_of_getElem? ho)
    rw [hg] at ho ⊢; exact hk g d ho
  have hm : (some t.1, t.2) ∈ ((guardRows (numIx ρ) 0 e).filter fun t => kept keep false t.1).map fun t => (some t.1, t.2) :=
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_of_getElem? ht, hk'⟩, rfl⟩
  rw [← guardRows_drop hc] at hm
  obtain ⟨t', ht', e'⟩ := List.mem_map.mp hm
  have : t'.2 ∈ (guardRows (numIx ρ) 0 (drop keep e)).map (·.2) := List.mem_map.mpr ⟨t', ht', rfl⟩
  rw [guardRows_bare] at this
  obtain ⟨c', hc', e2⟩ := List.mem_map.mp this
  exact ⟨c', hc', e2.trans ((congrArg Prod.snd e').trans htc)⟩

/-! ## What is excluded -/

/-- The first row of the requested value, "at most". The next one is "at least". -/
def valueRow (ρ : Env Γ) (e : Tm Γ a) : Nat := (system (numIx ρ) 0 e).2.length

/-- **What one case says**: a result `m'` with numbers that keep to the case's assumption is on the other side of a row of the value that the case takes. -/
theorem case_beyond {keep : Nat → Bool} (hc : Clear keep e) {n : Nat} {c : Con} (h : caseOk n (valueSystem ρ e v).2 c x = true)
    (hk : ∀ i g d, taken x.rows i = true → (guardOrigins e)[i]? = some (.guard g d) → keep g = true) {cs : List Int} {k : Int} {m m' : Nat} {y : List Nat}
    (hr : valueCons ρ e v = [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩]) (hl : y.length = n) (hy : Sol (system (numIx ρ) 0 (drop keep e)).2 y) (he : dot cs y + k = m') (hs : c.holds y = true) :
    ¬ ((taken x.rows (valueRow ρ e) = true → m' ≤ m) ∧ (taken x.rows (valueRow ρ e + 1) = true → m ≤ m')) := fun ⟨hlo, hhi⟩ => by
  refine case_refutes h hl hs fun i g hi ht => ?_
  have hi : ((system (numIx ρ) 0 e).2 ++ valueCons ρ e v)[i]? = some g := hi
  unfold valueRow at hlo hhi
  by_cases hlt : i < (system (numIx ρ) 0 e).2.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨c', hm', hb⟩ := kept_row hc hi fun g d => hk i g d ht
    obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
    have := hy c' hm'
    unfold Con.holds at this ⊢
    rwa [show c'.cs = g.cs from hb1, show c'.k = g.k from hb2] at this
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), hr] at hi
    match hj : i - (system (numIx ρ) 0 e).2.length with
    | 0 =>
      rw [hj] at hi; cases hi
      have := hlo (by rw [show (system (numIx ρ) 0 e).2.length = i by omega]; exact ht)
      exact decide_eq_true (by show dot cs y + (k - m) ≤ 0; omega)
    | 1 =>
      rw [hj] at hi; cases hi
      have := hhi (by rw [show (system (numIx ρ) 0 e).2.length + 1 = i by omega]; exact ht)
      exact decide_eq_true (by show dot (cs.map (-·)) y + (m - k) ≤ 0; rw [dot_neg]; omega)
    | j + 2 => rw [hj] at hi; cases hi

/-- **What both cases exclude together.** -/
inductive Joint where
  /-- There is no result at all. -/
  | every
  /-- The requested value and all below it. -/
  | upTo
  /-- The requested value and all above it. -/
  | from
  /-- The requested value. The cases exclude different sides, so nothing is said about any other value. -/
  | only
  deriving DecidableEq, Repr

/-- **A side is excluded only if both cases exclude it.** -/
def join : Scope → Scope → Joint
  | .every, .every => .every
  | .every, .upTo | .upTo, .every | .upTo, .upTo => .upTo
  | .every, .from | .from, .every | .from, .from => .from
  | .upTo, .from | .from, .upTo => .only

/-- Whether the result `m'` is excluded, where `m` is requested. -/
def Joint.Out (m m' : Nat) : Joint → Prop
  | .every => True
  | .upTo => m' ≤ m
  | .from => m ≤ m'
  | .only => m' = m

/-- The same for one case. -/
def Out (m m' : Nat) : Scope → Prop
  | .every => True
  | .upTo => m' ≤ m
  | .from => m ≤ m'

/-- **Exactly what both exclude**, no more and no less. -/
theorem join_iff {m m' : Nat} : ∀ {s t : Scope}, (join s t).Out m m' ↔ Out m m' s ∧ Out m m' t
  | .every, .every => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | .every, .upTo | .every, .from => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | .upTo, .every | .from, .every => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | .upTo, .upTo | .from, .from => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  | .upTo, .from => ⟨fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩, fun h => Nat.le_antisymm h.1 h.2⟩
  | .from, .upTo => ⟨fun h => ⟨Nat.le_of_eq h.symm, Nat.le_of_eq h⟩, fun h => Nat.le_antisymm h.2 h.1⟩

/-- What it says about the term `e`, asked for `v`. -/
def Joint.Means (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (j : Joint) : Prop :=
  ∀ {v' : Val a} {m m' : Nat}, Total v' → v.num? = some m → v'.num? = some m' → j.Out m m' → ¬ Derives ρ e v'

/-- What the split says, from the value's two rows in each case. -/
def Split.joint (ρ : Env Γ) (e : Tm Γ a) (s : Split) : Joint := join (scope ρ e s.below.rows) (scope ρ e s.above.rows)

/-- Neither case takes both rows of the value. -/
def Split.Apart (ρ : Env Γ) (e : Tm Γ a) (s : Split) : Prop := M158Value.Apart ρ e s.below.rows ∧ M158Value.Apart ρ e s.above.rows

/-- The scope of a case, read as in step M158. -/
theorem out_rows {ls : List Int} (hn : M158Value.Apart ρ e ls) {m m' : Nat} (h : Out m m' (scope ρ e ls)) :
    (taken ls (valueRow ρ e) = true → m' ≤ m) ∧ (taken ls (valueRow ρ e + 1) = true → m ≤ m') := by
  unfold valueRow
  unfold scope at h
  dsimp only at h
  split at h
  · rename_i h1 h2
    exact ⟨fun h => absurd (h1.symm.trans h) nofun, fun h => absurd (h2.symm.trans h) nofun⟩
  · rename_i h1
    exact ⟨fun _ => h, fun h2 => absurd ⟨h1, h2⟩ hn⟩
  · rename_i h1 h2
    exact ⟨fun h => absurd (h1.symm.trans h) nofun, fun _ => h⟩

/-- **The scope is right on the term with the shown guards alone.** The case distinction is about one of its private numbers. -/
theorem shorter_split (h : Accepted ρ e v s) (hn : s.Apart ρ e) : (s.joint ρ e).Means ρ (drop (shownBy ρ e v s).holds e) v := by
  intro v' m m' hv hm hm' ho hd
  obtain ⟨cs, k, m₀, he, hm₀, hr, -⟩ := valueCons_rows h.read
  cases hm.symm.trans hm₀
  have hc : Clear (shownBy ρ e v s).holds e := clear_shownBy h.read
  obtain ⟨y, m₁, h1, h2, -, h4, h5⟩ := equation_sol (Under.zero ρ) hv hd ((drop_equation hc).trans he)
  cases hm'.symm.trans h4
  have hl := h1.trans (drop_system hc)
  obtain ⟨o1, o2⟩ := join_iff.mp ho
  have hk {x : Case} (hx : s.Has x) (i g : Nat) (d) (ht : taken x.rows i = true) (hg : (guardOrigins e)[i]? = some (.guard g d)) : (shownBy ρ e v s).holds g = true := by
    refine taken_shown (o := .guard g d) hx ht ?_
    show (guardOrigins e ++ _)[i]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1, hg]
  rcases Nat.lt_or_ge s.k (y.getD s.unknown 0) with hy | hy
  · exact case_beyond hc h.above (hk (.inr rfl)) hr hl h2 h5 ((atLeast_iff h.unknown).mpr hy) (out_rows hn.2 o2)
  · exact case_beyond hc h.below (hk (.inl rfl)) hr hl h2 h5 ((atMost_iff h.unknown).mpr hy) (out_rows hn.1 o1)

theorem Joint.Means.of_drop {keep : Nat → Bool} {j : Joint} (h : j.Means ρ (drop keep e) v) : j.Means ρ e v := fun hv hm hm' ho hd => h hv hm hm' ho (drop_derives hd)

theorem original_split (h : Accepted ρ e v s) (hn : s.Apart ρ e) : (s.joint ρ e).Means ρ e v := Joint.Means.of_drop (shorter_split h hn)

/-- **And with any other guards beside the shown ones.** -/
theorem others_split (h : Accepted ρ e v s) (hn : s.Apart ρ e) (w : Other) : (s.joint ρ e).Means ρ (others (shownBy ρ e v s) w e) v := by
  refine Joint.Means.of_drop (keep := (shownBy ρ e v s).holds) ?_
  unfold others
  rw [drop_replace]
  exact shorter_split h hn

/-- **The requested value is excluded**, whatever the scope is. -/
theorem split_excl (h : Accepted ρ e v s) (hn : s.Apart ρ e) (hv : Total v) : ¬ Derives ρ e v := by
  obtain ⟨-, -, m, -, hm, -⟩ := valueCons_rows h.read
  exact original_split h hn hv hm hm (join_iff.mpr (by constructor <;> (cases scope ρ e _ <;> first | trivial | exact Nat.le_refl m)))

/-! ## Between two results -/

/-- **A result below and one above leave only the value itself.** Evidence for such a value never says more. -/
theorem between_only (h : Accepted ρ e v s) (hn : s.Apart ρ e) {v₁ v₂ : Val a} {m m₁ m₂ : Nat} (hm : v.num? = some m) (h₁ : v₁.num? = some m₁) (h₂ : v₂.num? = some m₂) (hl : m₁ ≤ m) (hr : m ≤ m₂)
    (t₁ : Total v₁) (t₂ : Total v₂) (d₁ : Derives ρ e v₁) (d₂ : Derives ρ e v₂) : s.joint ρ e = .only := by
  have this : (s.joint ρ e).Means ρ e v := original_split h hn
  cases hj : s.joint ρ e <;> rw [hj] at this
  · exact absurd d₁ (this t₁ hm h₁ trivial)
  · exact absurd d₁ (this t₁ hm h₁ hl)
  · exact absurd d₂ (this t₂ hm h₂ hr)

/-! ## The value, and the assumptions -/

theorem value_taken_by (h : Accepted ρ e v s) : (shownBy ρ e v s).value = true ↔ ∃ x, s.Has x ∧ (taken x.rows (valueRow ρ e) = true ∨ taken x.rows (valueRow ρ e + 1) = true) := by
  obtain ⟨cs, k, m, -, -, hr, -⟩ := valueCons_rows h.read
  have hl : (guardOrigins e).length = valueRow ρ e := M98Source.guardOrigins_length
  have ho : requestOrigins ρ e (some v) = guardOrigins e ++ [.result .atMost, .result .atLeast] := by
    show M98Source.origins ρ e v = _
    unfold M98Source.origins; rw [hr]; rfl
  constructor
  · intro hs
    obtain ⟨d, hs⟩ := gather_from.2 hs
    obtain ⟨i, hi, hd⟩ := List.mem_filterMap.mp hs
    have hi' : i = valueRow ρ e ∨ i = valueRow ρ e + 1 := by
      rw [ho] at hd
      by_cases hb : i < (guardOrigins e).length
      · rw [List.getElem?_append_left hb] at hd
        obtain ⟨_, _, h', -⟩ := guard_origin _ (List.mem_of_getElem? hd); cases h'
      · have := (List.getElem?_eq_some_iff.mp hd).1
        rw [List.length_append] at this
        have : i < (guardOrigins e).length + 2 := this
        omega
    have key : ∀ {x : Case}, taken x.rows i = true → taken x.rows (valueRow ρ e) = true ∨ taken x.rows (valueRow ρ e + 1) = true := fun ht => hi'.imp (fun h => by rwa [h] at ht) fun h => by rwa [h] at ht
    rcases List.mem_append.mp hi with hi | hi
    · exact ⟨_, .inl rfl, key (mem_guards.mp hi)⟩
    · exact ⟨_, .inr rfl, key (mem_guards.mp hi)⟩
  · rintro ⟨x, hx, ht | ht⟩
    · refine taken_shown (o := .result .atMost) hx ht ?_
      rw [ho, List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self]; rfl
    · refine taken_shown (o := .result .atLeast) hx ht ?_
      rw [ho, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]; rfl

theorem scope_every {ls : List Int} : scope ρ e ls = .every ↔ ¬ (taken ls (valueRow ρ e) = true ∨ taken ls (valueRow ρ e + 1) = true) := by
  unfold scope valueRow
  dsimp only
  cases taken ls (system (numIx ρ) 0 e).2.length <;> cases taken ls ((system (numIx ρ) 0 e).2.length + 1) <;> simp

theorem join_every : ∀ {s t : Scope}, join s t = .every ↔ s = .every ∧ t = .every
  | .every, .every => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | .every, .upTo | .every, .from | .upTo, .every | .from, .every | .upTo, .upTo | .from, .from | .upTo, .from | .from, .upTo => ⟨nofun, nofun⟩

/-- **The value isn't shown exactly where both cases exclude everything.** One such case isn't enough. -/
theorem joint_every (h : Accepted ρ e v s) : (shownBy ρ e v s).value = false ↔ s.joint ρ e = .every := by
  rw [← Bool.not_eq_true, value_taken_by h]
  unfold Split.joint
  rw [join_every, scope_every, scope_every]
  exact ⟨fun hn => ⟨fun ht => hn ⟨_, .inl rfl, ht⟩, fun ht => hn ⟨_, .inr rfl, ht⟩⟩, fun ⟨h1, h2⟩ ⟨x, hx, ht⟩ => by
    rcases hx with rfl | rfl
    · exact h1 ht
    · exact h2 ht⟩

/-- **As soon as the query has a result, the value is shown.** An excluded value never becomes "no result". -/
theorem value_kept (h : Accepted ρ e v s) (hn : s.Apart ρ e) {v' : Val a} {m' : Nat} (hm' : v'.num? = some m') (hv : Total v') (hd : Derives ρ e v') : (shownBy ρ e v s).value = true := by
  cases hs : (shownBy ρ e v s).value with
  | true => rfl
  | false =>
    obtain ⟨-, -, m, -, hm, -⟩ := valueCons_rows h.read
    have this : (s.joint ρ e).Means ρ e v := original_split h hn
    rw [(joint_every h).mp hs] at this
    exact absurd hd (this hv hm hm' trivial)

theorem combine_last {n : Nat} {c : Con} : ∀ {gs : List Con} {ls : List Int}, ls.length = gs.length → combine n (gs ++ [c]) (ls ++ [0]) = combine n gs ls
  | [], [], _ => by
    show (match combine n [] [] with | none => none | some (A, K) => if (0 : Int) = 0 then some (A, K) else _) = _
    rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | g :: gs, l :: ls, h => by
    show combine n (g :: (gs ++ [c])) (l :: (ls ++ [0])) = _
    unfold combine
    rw [combine_last (Nat.succ.inj h)]

/-- A case that doesn't use its assumption is a sum about all numbers. -/
theorem case_idle {n : Nat} {gs : List Con} {c : Con} (h : caseOk n gs c x = true) (h0 : x.assumed = 0) : sumOk gs (List.replicate n 0) x.rows = true := by
  have hl := case_length h
  unfold caseOk at h
  rw [h0] at h
  rwa [sumOk_same (combine_last hl)] at h

/-- **Then step M158 reads this case alone**, and the split can go. -/
theorem idle_below (h : Accepted ρ e v s) (h0 : s.below.assumed = 0) : valueSumOk ρ e v s.below.rows = true :=
  Bool.and_eq_true_iff.mpr ⟨by rw [h.read]; rfl, case_idle h.below h0⟩

theorem idle_above (h : Accepted ρ e v s) (h0 : s.above.assumed = 0) : valueSumOk ρ e v s.above.rows = true :=
  Bool.and_eq_true_iff.mpr ⟨by rw [h.read]; rfl, case_idle h.above h0⟩

/-- **For a value between two results both cases use their assumption.** -/
theorem between_uses (h : Accepted ρ e v s) {v₁ v₂ : Val a} {m m₁ m₂ : Nat} (hm : v.num? = some m) (h₁ : v₁.num? = some m₁) (h₂ : v₂.num? = some m₂) (hl : m₁ ≤ m) (hr : m ≤ m₂)
    (t₁ : Total v₁) (t₂ : Total v₂) (d₁ : Derives ρ e v₁) (d₂ : Derives ρ e v₂) : s.below.assumed ≠ 0 ∧ s.above.assumed ≠ 0 :=
  have no (ls : List Int) : valueSumOk ρ e v ls = false := between_none hm h₁ h₂ hl hr t₁ t₂ d₁ d₂ ls
  ⟨fun h0 => absurd ((no _).symm.trans (idle_below h h0)) nofun, fun h0 => absurd ((no _).symm.trans (idle_above h h0)) nofun⟩

/-! ## Rows that undo each other -/

theorem cancelAt_length : ∀ {j : Nat} {ms : List Int}, (cancelAt j ms).length = ms.length
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | _ + 1, _ :: _ => congrArg (· + 1) cancelAt_length

theorem cancelAt_last {t : Int} : ∀ {i : Nat} {ls : List Int}, i + 1 < ls.length → cancelAt i (ls ++ [t]) = cancelAt i ls ++ [t]
  | 0, _ :: _ :: _, _ => rfl
  | 0, [], h => nomatch h
  | 0, [_], h => absurd h (Nat.lt_irrefl _)
  | _ + 1, [], h => nomatch h
  | _ + 1, l :: _, h => congrArg (l :: ·) (cancelAt_last (Nat.lt_of_succ_lt_succ h))

theorem facing_last {gs : List Con} {c : Con} {i : Nat} (h : i + 1 < gs.length) : facing (gs ++ [c]) i = facing gs i := by
  unfold facing
  rw [List.getElem?_append_left h, List.getElem?_append_left (Nat.lt_of_succ_lt h)]

theorem combine_net_last {n : Nat} {gs : List Con} {c : Con} {ls : List Int} {t : Int} {p : List Int × Int} (hl : ls.length = gs.length) (h : combine n (gs ++ [c]) (ls ++ [t]) = some p) :
    combine n (gs ++ [c]) (net gs ls ++ [t]) = some p := by
  unfold net
  have hi : ∀ i ∈ List.range (gs.length - 1), i + 1 < gs.length := fun i hi => by have := List.mem_range.mp hi; omega
  generalize List.range (gs.length - 1) = is at hi
  induction is generalizing ls with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons]
    have h0 := hi i (.head _)
    split
    · rename_i hf
      refine ih (cancelAt_length.trans hl) ?_ fun j hj => hi j (.tail _ hj)
      rw [← cancelAt_last (by rw [hl]; exact h0)]
      exact combine_cancel ((facing_last h0).trans hf) h
    · exact ih hl h fun j hj => hi j (.tail _ hj)

/-- A case without rows that undo each other. The assumption keeps its multiplier. -/
def Case.settle (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (x : Case) : Case := ⟨M158Value.settle ρ e v x.rows, x.assumed⟩

def Split.settle (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Split := { s with below := s.below.settle ρ e v, above := s.above.settle ρ e v }

theorem case_settle {n : Nat} {c : Con} (h : caseOk n (valueSystem ρ e v).2 c x = true) : caseOk n (valueSystem ρ e v).2 c (x.settle ρ e v) = true := by
  obtain ⟨q, hq⟩ := combine_none h
  exact (sumOk_same (hq.trans (combine_net_last (case_length h) hq).symm)).symm.trans h

/-- **It is accepted too**, and neither case takes both rows of the value. -/
theorem split_settle (h : Accepted ρ e v s) : Accepted ρ e v (s.settle ρ e v) ∧ (s.settle ρ e v).Apart ρ e := by
  obtain ⟨cs, k, m, -, -, hr, -⟩ := valueCons_rows h.read
  refine ⟨⟨h.read, h.unknown, case_settle h.below, case_settle h.above⟩, ?_⟩
  have apart (ls : List Int) : M158Value.Apart ρ e (M158Value.settle ρ e v ls) := by
    have hs : (valueSystem ρ e v).2 = (system (numIx ρ) 0 e).2 ++ [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] := congrArg (_ ++ ·) hr
    have hf : facing (valueSystem ρ e v).2 (system (numIx ρ) 0 e).2.length = true := by
      unfold facing
      rw [hs, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_add_right ..), Nat.sub_self, Nat.add_sub_cancel_left]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, decide_eq_true (by show (m : Int) - k = -(k - m); omega)⟩
    have hl : (valueSystem ρ e v).2.length - 1 = (system (numIx ρ) 0 e).2.length + 1 := by rw [hs, List.length_append]; rfl
    unfold M158Value.Apart M158Value.settle net
    rw [hl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_eq_left hf]
    exact cancelAt_apart
  exact ⟨apart _, apart _⟩

/-! ## The same check on the shorter term -/

/-- Whether a row of the request stays. The assumptions of the cases always do. -/
def staysBy (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) (i : Nat) : Bool := (tagged ρ e (some v))[i]?.any fun t => kept (shownBy ρ e v s).holds (shownBy ρ e v s).value t.1

def Case.rest (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) (x : Case) : Case := ⟨keepFrom (staysBy ρ e v s) 0 x.rows, x.assumed⟩

/-- The multipliers of the rows that stay, for the same unknown and the same `k`. -/
def Split.rest (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Split := { s with below := s.below.rest ρ e v s, above := s.above.rest ρ e v s }

/-- The check for what is left: about the value, or about the guards alone. -/
def acceptsSplit (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (value : Bool) (s : Split) : Bool :=
  if value then splitOk ρ e v s
  else let r := system (numIx ρ) 0 e; decide (s.unknown < r.1) && caseOk r.1 r.2 (atMost r.1 s.unknown s.k) s.below && caseOk r.1 r.2 (atLeast r.1 s.unknown s.k) s.above

theorem keepFrom_last {α : Type} {keep keep' : Nat → Bool} {b : α} : ∀ {as : List α} {g : Nat}, (∀ i, i < as.length → keep' (g + i) = keep (g + i)) → keep' (g + as.length) = true →
    keepFrom keep' g (as ++ [b]) = keepFrom keep g as ++ [b]
  | [], g, _, h => by
    show (if keep' g then [b] else []) = [b]
    exact ite_eq_left h
  | a :: as, g, hk, h => by
    have ih := keepFrom_last (keep := keep) (keep' := keep') (as := as) (g := g + 1) (b := b) (fun i hi => by have := hk (i + 1) (Nat.succ_lt_succ hi); rwa [← Nat.add_assoc, Nat.add_right_comm] at this)
      (by have h : keep' (g + (as.length + 1)) = true := h; rwa [← Nat.add_assoc, Nat.add_right_comm] at h)
    show (if keep' g then a :: keepFrom keep' (g + 1) (as ++ [b]) else keepFrom keep' (g + 1) (as ++ [b])) = _
    rw [ih, show keep' g = keep g from hk 0 (Nat.succ_pos _)]
    show _ = (if keep g then a :: keepFrom keep (g + 1) as else keepFrom keep (g + 1) as) ++ [b]
    split <;> rfl

theorem case_rest (hr : (valueCons ρ e v).isEmpty = false) (hx : s.Has x) {n : Nat} {c : Con} (h : caseOk n (valueSystem ρ e v).2 c x = true) :
    caseOk n (request ρ (drop (shownBy ρ e v s).holds e) (if (shownBy ρ e v s).value then some v else none)).2 c (x.rest ρ e v s) = true := by
  have hc : Clear (shownBy ρ e v s).holds e := clear_shownBy hr
  have hrows : (request ρ (drop (shownBy ρ e v s).holds e) (if (shownBy ρ e v s).value then some v else none)).2.map bare = (keepFrom (staysBy ρ e v s) 0 (valueSystem ρ e v).2).map bare := by
    have ht := congrArg (List.map Prod.snd) (M140Shown.tagged_shown (v? := some v) (value := (shownBy ρ e v s).value) hc (ρ := ρ))
    rw [List.map_map, List.map_map] at ht
    have ht : (tagged ρ (drop (shownBy ρ e v s).holds e) _).map Prod.snd = ((tagged ρ e (some v)).filter _).map Prod.snd := ht
    rw [← tagged_rows, ht, filter_keepFrom (keep := staysBy ρ e v s) (g := 0) fun i _ => by rw [Nat.zero_add]; rfl, ← keepFrom_map, tagged_rows, keepFrom_map]
    rfl
  have hl := case_length h
  let keep (i : Nat) : Bool := staysBy ρ e v s i || decide (i = x.rows.length)
  have hstays (i : Nat) (ht : taken (x.rows ++ [x.assumed]) i = true) : keep i = true := by
    have hb := taken_bound ht
    rw [List.length_append] at hb
    by_cases hi : i < x.rows.length
    · have ht : taken x.rows i = true := by
        unfold taken at ht ⊢; rwa [List.getElem?_append_left hi] at ht
      have hb : i < (tagged ρ e (some v)).length := by rw [rows_count, ← hl]; exact hi
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      unfold staysBy
      rw [List.getElem?_eq_getElem hb]
      have := taken_shown (ρ := ρ) (e := e) (v := v) hx ht (o := (tagged ρ e (some v))[i].1) (by rw [← tagged_origins, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some])
      show kept _ _ (tagged ρ e (some v))[i].1 = true
      cases ho : (tagged ρ e (some v))[i].1 <;> rw [ho] at this <;> exact this
    · refine Bool.or_eq_true_iff.mpr (.inr (decide_eq_true ?_))
      have hb : i < x.rows.length + 1 := hb
      omega
  have := sumOk_keep (keep := keep) hstays h
  have last {α : Type} {as : List α} {b : α} (ha : as.length = x.rows.length) : keepFrom keep 0 (as ++ [b]) = keepFrom (staysBy ρ e v s) 0 as ++ [b] :=
    keepFrom_last (fun i hi => by
      show (_ || decide _) = _
      rw [decide_eq_false (by omega), Bool.or_false]) (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (by omega))))
  rw [last hl.symm, last rfl] at this
  unfold caseOk
  rw [sumOk_same (combine_bare (cs' := keepFrom (staysBy ρ e v s) 0 (valueSystem ρ e v).2 ++ [c]) (by rw [List.map_append, List.map_append, hrows]))]
  exact this

/-- **What is left is accepted for the shorter term**, with the same split. -/
theorem shorter_accepts (h : Accepted ρ e v s) : acceptsSplit ρ (drop (shownBy ρ e v s).holds e) v (shownBy ρ e v s).value (s.rest ρ e v) = true := by
  have hc : Clear (shownBy ρ e v s).holds e := clear_shownBy h.read
  have hn : (system (numIx ρ) 0 (drop (shownBy ρ e v s).holds e)).1 = (system (numIx ρ) 0 e).1 := drop_system hc
  have hb := case_rest h.read (.inl rfl) h.below
  have ha := case_rest h.read (.inr rfl) h.above
  unfold acceptsSplit
  cases hv : (shownBy ρ e v s).value with
  | false =>
    rw [hv] at hb ha
    dsimp only
    rw [ite_eq_right (by nofun), hn]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.unknown, hb⟩, ha⟩
  | true =>
    rw [hv] at hb ha
    rw [ite_eq_left rfl]
    refine splitOk_iff.mpr ⟨?_, hn ▸ h.unknown, hn.symm ▸ hb, hn.symm ▸ ha⟩
    rw [M98Source.valueCons_eq, drop_equation hc, ← M98Source.valueCons_eq]; exact h.read

/-! ## The original first -/

/-- Why a split is refused. -/
inductive Refused where
  /-- The result isn't read as one private number and a constant, or the value isn't a number. -/
  | unread
  /-- The split isn't at one of the private unknowns. -/
  | noUnknown (j : Nat)
  /-- The case below has this sum, `Σ c · x + k ≤ 0`, which some numbers satisfy, or none with the right length and signs. -/
  | below (sum : Option (List Int × Int))
  | above (sum : Option (List Int × Int))
  deriving DecidableEq, Repr

/-- The guards and the value, the split with the multipliers that are left, and what each case excludes and both together. -/
structure Explained where
  shown : Support
  split : Split
  cases : Scope × Scope
  scope : Joint
  deriving DecidableEq, Repr

inductive Answer where
  | split (x : Explained)
  /-- One case doesn't use its assumption. It holds for all numbers, and it is step M158's evidence without a split. -/
  | plain (ls : List Int) (x : M158Value.Explained)
  deriving DecidableEq, Repr

/-- **The original is checked before anything is left out.** -/
def explain (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Split) : Except Refused Answer :=
  let r := valueSystem ρ e v
  let sum (c : Con) (x : Case) := combine r.1 (r.2 ++ [c]) (x.rows ++ [x.assumed])
  if (valueCons ρ e v).isEmpty then .error .unread
  else if ¬ s.unknown < r.1 then .error (.noUnknown s.unknown)
  else if ¬ caseOk r.1 r.2 (atMost r.1 s.unknown s.k) s.below then .error (.below (sum (atMost r.1 s.unknown s.k) s.below))
  else if ¬ caseOk r.1 r.2 (atLeast r.1 s.unknown s.k) s.above then .error (.above (sum (atLeast r.1 s.unknown s.k) s.above))
  else
    let one (ls : List Int) : Except Refused Answer := match M158Value.explain ρ e v ls with
      | .ok x => .ok (.plain ls x)
      -- `idle_below` and `idle_above` say that this doesn't happen.
      | .error _ => .error .unread
    if s.below.assumed = 0 then one s.below.rows
    else if s.above.assumed = 0 then one s.above.rows
    else
      let s := s.settle ρ e v
      .ok (.split ⟨shownBy ρ e v s, s.rest ρ e v, (scope ρ e s.below.rows, scope ρ e s.above.rows), s.joint ρ e⟩)

/-- What an explanation establishes. -/
structure Explained.Right (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (x : Explained) : Prop where
  accepted : acceptsSplit ρ (drop x.shown.holds e) v x.shown.value x.split = true
  joined : x.scope = join x.cases.1 x.cases.2
  shorter : x.scope.Means ρ (drop x.shown.holds e) v
  original : x.scope.Means ρ e v
  others : ∀ w, x.scope.Means ρ (others x.shown w e) v
  value : x.shown.value = false ↔ x.scope = .every

def Answer.Right (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Answer → Prop
  | .split x => x.Right ρ e v
  | .plain ls x => M158Value.explain ρ e v ls = .ok x

/-- **An explanation is right**, and where no split is needed it is step M158's (`M158Value.explain_ok`). -/
theorem explain_ok {x : Answer} (h : explain ρ e v s = .ok x) : x.Right ρ e v := by
  unfold explain at h
  dsimp only at h
  have plain {ls : List Int} (h : (match M158Value.explain ρ e v ls with | .ok x => Except.ok (Answer.plain ls x) | .error _ => .error Refused.unread) = .ok x) : x.Right ρ e v := by
    split at h
    · rename_i hx; cases h; exact hx
    · cases h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · exact plain h
  split at h; · exact plain h
  have ha : Accepted ρ e v s := ⟨Bool.not_eq_true _ ▸ h1, Decidable.not_not.mp h2, Decidable.not_not.mp h3, Decidable.not_not.mp h4⟩
  obtain ⟨hs, hn⟩ := split_settle ha
  cases h
  exact ⟨shorter_accepts hs, rfl, shorter_split hs hn, original_split hs hn, others_split hs hn, joint_every hs⟩

/-- **An accepted split always gets an explanation.** -/
theorem explain_all (h : splitOk ρ e v s = true) : ∃ x, explain ρ e v s = .ok x := by
  have h := splitOk_iff.mp h
  have plain {ls : List Int} (h : valueSumOk ρ e v ls = true) : ∃ x, (match M158Value.explain ρ e v ls with | .ok x => Except.ok (Answer.plain ls x) | .error _ => .error Refused.unread) = .ok x := by
    unfold M158Value.explain
    rw [M15Sum.why?_none.mpr h]
    exact ⟨_, rfl⟩
  unfold explain
  dsimp only
  rw [ite_eq_right (by rw [h.read]; nofun), ite_eq_right (not_not_intro (show s.unknown < (valueSystem ρ e v).1 from h.unknown)), ite_eq_right (not_not_intro (show caseOk (valueSystem ρ e v).1 _ (atMost (valueSystem ρ e v).1 _ _) _ = true from h.below)),
    ite_eq_right (not_not_intro (show caseOk (valueSystem ρ e v).1 _ (atLeast (valueSystem ρ e v).1 _ _) _ = true from h.above))]
  split
  · rename_i h0; exact plain (idle_below h h0)
  · split
    · rename_i h0; exact plain (idle_above h h0)
    · exact ⟨_, rfl⟩

end Request

end Cleap.Bridge.M168Split
