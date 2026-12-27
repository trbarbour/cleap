import Cleap.Bridge.M88Size
import Cleap.Bridge.M89Stop

/-!
# Cleap.Bridge.M109Parents: the guards behind a row that can't hold, with any coefficients (step M109, an experiment)

doc/TASK-LEAN-AFTER-928.md M109; doc/reports/REPORT-M109.md. Step M53 takes hidden unknowns out of rows, whatever their coefficients are. When it is left with a row that no natural
numbers satisfy, the original rows have no solution. Here is a program that says which of them are to blame. **No rule of the library and no table reads this module.**

* `columns`, `Columns.parents`: from the number of a row after a link to the one or two rows before it. This is arithmetic with three lists of numbers, and no row is made again.
  `parents_need`: **where these hold, so does what comes from them**, a row or a condition on remainders, also after the tightening of an integer bound.
* `back`: the same through a whole chain. `back_holds`: the named original rows are enough for the named last ones. `back_length`: there are at most `2 ^ links` for each.
* `Support`: numbers of rows that have no solution by themselves. `support`: the ones behind the first row of an outcome of step M53 that can't hold, also where it stands beside a condition
  on remainders. `support_iff`: it answers exactly if there is such a row.
* `Support.elsewhere`: **any other system with the same rows at these numbers has no solution either.** `Support.excl_term`: on the original term.
-/

namespace Cleap.Bridge.M109Parents

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value without insertAt_without dot_insertAt length_without)
open Cleap.Bridge.M36Even (Need join join_iff parity_iff needs AllHold)
open Cleap.Bridge.M44Scale (common common_pos dvd_common factor factor_pos scaleRow value_scale Left takeOutAny takeOutAny_ok)
open Cleap.Bridge.M53Mixed (Chain End Outcome rowsOnly rowsOnly_some place_lt)
open Cleap.Bridge.M88Plan (distinct mem_distinct Entry coef cut split_entries scaled_sign scaleRow_at)
open Cleap.Bridge.M89Stop (never never_out)

variable {n m d i k : Nat} {rows out : List Row}

/-! ## Rows by their numbers -/

/-- The rows with these numbers, counted from 0. -/
def chosen (ks : List Nat) (rows : List Row) : List Row := ks.filterMap (rows[·]?)

theorem mem_chosen {ks : List Nat} {r : Row} : r ∈ chosen ks rows ↔ ∃ k ∈ ks, rows[k]? = some r := List.mem_filterMap

theorem chosen_same {rows' : List Row} {ks : List Nat} (h : ∀ k ∈ ks, rows'[k]? = rows[k]?) : chosen ks rows' = chosen ks rows := by
  unfold chosen
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hh := List.forall_mem_cons.mp h
    rw [List.filterMap_cons, List.filterMap_cons, hh.1, ih hh.2]

/-! ## One link -/

/-- The numbers of the rows without the unknown, of its lower bounds and of its upper bounds. -/
structure Columns where
  free : List Nat
  lowers : List Nat
  uppers : List Nat

def columns (i : Nat) (rows : List Row) : Columns :=
  let xs := rows.zipIdx
  ⟨(xs.filter fun x => decide (coef i x = 0)).map (·.2), (xs.filter fun x => decide (coef i x < 0)).map (·.2), (xs.filter fun x => decide (0 < coef i x)).map (·.2)⟩

/-- **From which rows the row `k` after the link comes.** Step M44 puts the rows without the unknown first, then the upper bounds against zero, and then for each lower bound all upper ones. -/
def Columns.parents (c : Columns) (k : Nat) : List Nat :=
  if k < c.free.length then c.free[k]?.toList
  else
    let k := k - c.free.length
    if k < c.uppers.length then c.uppers[k]?.toList
    else
      let k := k - c.uppers.length
      c.lowers[k / c.uppers.length]?.toList ++ c.uppers[k % c.uppers.length]?.toList

theorem toList_length {α : Type} : ∀ o : Option α, o.toList.length ≤ 1
  | none => Nat.zero_le _
  | some _ => Nat.le_refl _

/-- **One or two rows.** -/
theorem parents_length (c : Columns) (k : Nat) : (c.parents k).length ≤ 2 := by
  unfold Columns.parents
  dsimp only
  split
  · exact Nat.le_succ_of_le (toList_length _)
  · split
    · exact Nat.le_succ_of_le (toList_length _)
    · rw [List.length_append]; exact Nat.add_le_add (toList_length _) (toList_length _)

/-- Where a pair stands in the list of all pairs. -/
theorem pair_at {α β γ : Type} (f : α → β → γ) (us : List β) {q : γ} : ∀ {ls : List α} {j : Nat}, (ls.flatMap fun l => us.map (f l))[j]? = some q →
    ∃ l u, ls[j / us.length]? = some l ∧ us[j % us.length]? = some u ∧ f l u = q
  | [], _, h => nomatch h
  | l :: ls, j, h => by
    rw [List.flatMap_cons] at h
    by_cases hj : j < us.length
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact hj), List.getElem?_map] at h
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h
      rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      exact ⟨l, u, rfl, hu, e⟩
    · have hj := Nat.not_lt.mp hj
      rw [List.getElem?_append_right (by rw [List.length_map]; exact hj), List.length_map] at h
      obtain ⟨l', u, hl, hu, e⟩ := pair_at f us h
      have h0 : 0 < us.length := by
        rcases Nat.eq_zero_or_pos us.length with e0 | h0
        · rw [List.length_eq_zero_iff.mp e0] at hu; cases hu
        · exact h0
      refine ⟨l', u, ?_, ?_, e⟩
      · rw [Nat.div_eq_sub_div h0 hj]; exact hl
      · rw [Nat.mod_eq_sub_mod hj]; exact hu

/-- A scaled row without the unknown, at the others' numbers. -/
theorem value_cut {z : List Nat} (hi : i < z.length) (r : Row) : value (cut d i r) (without i z) + cAt (scaleRow d i r).1 i * at0 z i = factor d (cAt r.1 i) * value r z := by
  have h := dot_insertAt i (at0 z i) (scaleRow d i r).1 (without i z)
  rw [insertAt_without hi] at h
  have hs : value (scaleRow d i r) z = factor d (cAt r.1 i) * value r z := value_scale ..
  rw [← hs]
  show dot (without i (scaleRow d i r).1) (without i z) + (scaleRow d i r).2 + _ = dot (scaleRow d i r).1 z + (scaleRow d i r).2
  omega

/-- **Where the parents hold, so does what comes from them**: a row, or a condition on remainders. The lower bound may have been rounded up to a multiple of the magnitude for it. -/
theorem parents_need {l : Left} (h : takeOutAny n i rows = .ok l) {q : Need} (hq : l.needs[k]? = some q) {z : List Nat} (hi : i < z.length)
    (hz : Holds (chosen ((columns i rows).parents k) rows) z) : q.Holds l.magnitude (without i z) := by
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  rw [← hd] at hs
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  have hdv : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l.magnitude := hd ▸ dvd_common
  obtain ⟨h1, h2, h3⟩ := split_entries (k := 0) hp hdv hs
  -- the row with this number among those of one kind
  have at_ : ∀ {p : Entry → Bool} {j : Nat} {s : Row}, ((rows.zipIdx.filter p).map fun x => cut l.magnitude i x.1)[j]? = some s →
      ∃ a r, ((rows.zipIdx.filter p).map (·.2))[j]? = some a ∧ rows[a]? = some r ∧ p (r, a) = true ∧ s = cut l.magnitude i r := fun {p j s} hj => by
    rw [List.getElem?_map] at hj
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨m1, m2⟩ := List.mem_filter.mp (List.mem_of_getElem? hx)
    exact ⟨x.2, x.1, by rw [List.getElem?_map, hx]; rfl, List.mem_zipIdx_iff_getElem?.mp m1, m2, rfl⟩
  have holds : ∀ {r : Row}, value r z ≤ 0 → value (cut l.magnitude i r) (without i z) + cAt (scaleRow l.magnitude i r).1 i * at0 z i ≤ 0 := fun {r} hr => by
    rw [value_cut hi]; exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hr
  have hz : ∀ a ∈ (columns i rows).parents k, ∀ r, rows[a]? = some r → value r z ≤ 0 := fun a ha r hr => hz r (mem_chosen.mpr ⟨a, ha, hr⟩)
  have lenF : (columns i rows).free.length = l.parts.free.length := by rw [h1]; unfold columns; rw [List.length_map, List.length_map]
  have lenU : (columns i rows).uppers.length = l.parts.uppers.length := by rw [h3]; unfold columns; rw [List.length_map, List.length_map]
  unfold Columns.parents at hz
  dsimp only at hz
  rw [lenF, lenU] at hz
  unfold Left.needs needs at hq
  by_cases hk : k < l.parts.free.length
  · rw [ite_eq_left hk] at hz
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_append]; omega), List.getElem?_map, List.getElem?_append_left hk] at hq
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    rw [h1] at hs
    obtain ⟨a, r, ha, hr, hc, rfl⟩ := at_ hs
    have := holds (hz a (by unfold columns; dsimp only; rw [ha]; exact .head _) r hr)
    rw [(scaled_sign hp (hdv r (List.mem_of_getElem? hr))).1 (of_decide_eq_true hc)] at this
    show value _ _ ≤ 0
    omega
  · rw [ite_eq_right hk] at hz
    have hk := Nat.not_lt.mp hk
    by_cases hu : k - l.parts.free.length < l.parts.uppers.length
    · rw [ite_eq_left hu] at hz
      rw [List.getElem?_append_left (by rw [List.length_map, List.length_append]; omega), List.getElem?_map, List.getElem?_append_right hk] at hq
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [h3] at hs
      obtain ⟨a, r, ha, hr, hc, rfl⟩ := at_ hs
      have := holds (hz a (by unfold columns; dsimp only; rw [ha]; exact .head _) r hr)
      rw [(scaled_sign hp (hdv r (List.mem_of_getElem? hr))).2.2 (of_decide_eq_true hc)] at this
      have h0 : (0 : Int) ≤ l.magnitude * at0 z i := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      show value _ _ ≤ 0
      omega
    · rw [ite_eq_right hu] at hz
      have hu := Nat.not_lt.mp hu
      rw [List.getElem?_append_right (by rw [List.length_map, List.length_append]; omega), List.length_map, List.length_append, Nat.sub_add_eq] at hq
      obtain ⟨s, t, hs, ht, rfl⟩ := pair_at _ _ hq
      rw [h2] at hs
      conv at ht => lhs; rw [h3]
      obtain ⟨a, r, ha, hr, hc, rfl⟩ := at_ hs
      obtain ⟨b, r', hb, hr', hc', rfl⟩ := at_ ht
      rw [← h3] at hb
      have va := holds (hz a (List.mem_append_left _ (by unfold columns; dsimp only; rw [ha]; exact .head _)) r hr)
      have vb := holds (hz b (List.mem_append_right _ (by unfold columns; dsimp only; rw [hb]; exact .head _)) r' hr')
      rw [(scaled_sign hp (hdv r (List.mem_of_getElem? hr))).2.1 (of_decide_eq_true hc), Int.neg_mul] at va
      rw [(scaled_sign hp (hdv r' (List.mem_of_getElem? hr'))).2.2 (of_decide_eq_true hc')] at vb
      exact (join_iff hp _ _ _).mpr ((parity_iff hp).mpr ⟨at0 z i, by omega, by omega⟩)

/-! ## A chain -/

/-- **From numbers of last rows to numbers of first ones.** -/
def back : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat → List Nat
  | _, _, _, _, .done, ks => ks
  | _, _, rows, _, .take i _ _ _ rest, ks => let c := columns i rows; distinct ((back rest ks).flatMap c.parents)

/-- The number of links. -/
def links : {n m : Nat} → {rows out : List Row} → Chain n rows m out → Nat
  | _, _, _, _, .done => 0
  | _, _, _, _, .take _ _ _ _ rest => links rest + 1

/-- **The named first rows are enough for the named last ones.** -/
theorem back_holds : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {ks : List Nat} {z : List Nat}, z.length = n → Holds (chosen (back c ks) rows) z →
    Holds (chosen ks out) (c.forget z)
  | _, _, _, _, .done, _, _, _, h => h
  | _, _, rows, _, .take i l ok suffice rest, ks, z, hl, h => by
    have hi : i < z.length := hl ▸ place_lt ok
    refine back_holds rest (by have := length_without hi; omega) fun s hs => ?_
    obtain ⟨k, hk, hs⟩ := mem_chosen.mp hs
    refine parents_need ok (q := .row s) (k := k) (by rw [rowsOnly_some suffice, List.getElem?_map, hs]; rfl) hi fun r hr => h r ?_
    obtain ⟨a, ha, hr⟩ := mem_chosen.mp hr
    exact mem_chosen.mpr ⟨a, mem_distinct.mpr (List.mem_flatMap.mpr ⟨k, hk, ha⟩), hr⟩

theorem flatMap_length (c : Columns) : ∀ ks : List Nat, (ks.flatMap c.parents).length ≤ ks.length * 2
  | [] => Nat.le_refl _
  | k :: ks => by
    have h1 := parents_length c k
    have h2 := flatMap_length c ks
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- **Each link at most doubles them**, however many rows it makes. -/
theorem back_length : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (ks : List Nat), (back c ks).length ≤ ks.length * 2 ^ links c
  | _, _, _, _, .done, ks => Nat.le_of_eq (Nat.mul_one _).symm
  | _, _, rows, _, .take i _ _ _ rest, ks => by
    refine Nat.le_trans (M88Size.distinct_length _) (Nat.le_trans (flatMap_length _ _) ?_)
    have := Nat.mul_le_mul_right 2 (back_length rest ks)
    show _ ≤ _ * 2 ^ (links rest + 1)
    rw [Nat.pow_succ, ← Nat.mul_assoc]; exact this

/-! ## The rows that are to blame -/

/-- **Rows, by their numbers, that have no solution by themselves.** -/
structure Support (n : Nat) (rows : List Row) where
  named : List Nat
  empty : ∀ z : List Nat, z.length = n → ¬ Holds (chosen named rows) z

theorem Support.excl (s : Support n rows) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := fun h => s.empty z hl fun r hr =>
  let ⟨_, _, hr⟩ := mem_chosen.mp hr
  h r (List.mem_of_getElem? hr)

/-- **The other rows may be anything.** They can change, and there can be more of them after the old ones. -/
def Support.elsewhere {rows' : List Row} (s : Support n rows) (h : ∀ k ∈ s.named, rows'[k]? = rows[k]?) : Support n rows' := ⟨s.named, by rw [chosen_same h]; exact s.empty⟩

/-- The number of the first row that can't hold. -/
def firstRow (rows : List Row) : Option Nat := rows.findIdx? never

/-- Whether a need is such a row. -/
def refused : Need → Bool
  | .row r => never r
  | .parity .. => false

theorem at_first {α : Type} {p : α → Bool} : ∀ {xs : List α} {k : Nat}, xs.findIdx? p = some k → ∃ x, xs[k]? = some x ∧ p x = true
  | [], _, h => nomatch h
  | x :: xs, k, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · rename_i hp; cases h; exact ⟨x, rfl, hp⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨y, hy, hn⟩ := at_first hj
      exact ⟨y, hy, hn⟩

theorem chosen_one {r : Row} (h : rows[k]? = some r) : r ∈ chosen [k] rows := mem_chosen.mpr ⟨k, .head _, h⟩

/-- For one of the last rows. -/
def ofLast (c : Chain n rows m out) (k : Nat) (h : firstRow out = some k) : Support n rows := ⟨back c [k], fun _ hl hz =>
  let ⟨_, hr, hn⟩ := at_first h
  never_out hn _ (back_holds c hl hz _ (chosen_one hr))⟩

/-- For a row after one more link, where a condition on remainders is left too. -/
def ofResidual (c : Chain n rows m out) {l : Left} (ok : takeOutAny m i out = .ok l) (k : Nat) (h : l.needs.findIdx? refused = some k) : Support n rows :=
  ⟨back c (distinct ((columns i out).parents k)), fun z hl hz => by
    obtain ⟨q, hq, hn⟩ := at_first h
    have hm := c.forget_length hl
    have := parents_need ok hq (z := c.forget z) (by rw [hm]; exact place_lt ok) fun r hr => back_holds c hl hz r (by
      obtain ⟨a, ha, hr⟩ := mem_chosen.mp hr
      exact mem_chosen.mpr ⟨a, mem_distinct.mpr ha, hr⟩)
    cases q with
    | row r => exact never_out hn _ this
    | parity _ _ => cases hn⟩

/-- **The rows behind the first row that can't hold**, if the outcome has one. -/
def support (o : Outcome n rows) : Option (Support n rows) :=
  match h : firstRow o.out with
  | some k => some (ofLast o.chain k h)
  | none => match o.fin with
    | .residual _ _ l ok _ => match h : l.needs.findIdx? refused with
      | some k => some (ofResidual o.chain ok k h)
      | none => none
    | _ => none

/-- What is left has a row that can't hold. -/
def Shows (o : Outcome n rows) : Prop := (∃ r ∈ o.out, never r = true) ∨ ∃ x j l ok why, o.fin = .residual x j l ok why ∧ ∃ r, Need.row r ∈ l.needs ∧ never r = true

theorem first_none {α : Type} {p : α → Bool} : ∀ {xs : List α}, xs.findIdx? p = none → ∀ x ∈ xs, p x = false
  | x :: xs, h, y, hy => by
    rw [List.findIdx?_cons] at h
    split at h
    · cases h
    · rename_i hp
      cases hy with
      | head => exact Bool.eq_false_iff.mpr hp
      | tail _ hy => exact first_none (Option.map_eq_none_iff.mp h) y hy

/-- **It answers exactly where there is such a row**, so a complete elimination and an ordinary stop are never blamed on anything. -/
theorem support_iff (o : Outcome n rows) : (support o).isSome = true ↔ Shows o := by
  unfold support Shows
  split
  · rename_i k h
    obtain ⟨r, hr, hn⟩ := at_first h
    exact ⟨fun _ => .inl ⟨r, List.mem_of_getElem? hr, hn⟩, fun _ => rfl⟩
  · rename_i h
    have h0 : ¬ ∃ r ∈ o.out, never r = true := fun ⟨r, hr, hn⟩ => by rw [first_none h r hr] at hn; cases hn
    split
    · rename_i x j l ok why hf
      split
      · rename_i k h
        obtain ⟨q, hq, hn⟩ := at_first h
        cases q with
        | parity _ _ => cases hn
        | row r => exact ⟨fun _ => .inr ⟨_, _, _, ok, why, hf, r, List.mem_of_getElem? hq, hn⟩, fun _ => rfl⟩
      · rename_i h
        refine ⟨nofun, fun hs => ?_⟩
        rcases hs with hs | ⟨_, _, _, _, _, e, r, hr, hn⟩
        · exact absurd hs h0
        · rw [hf] at e; cases e
          have := first_none h _ hr
          rw [show refused (.row r) = never r from rfl, hn] at this; cases this
    · rename_i hf
      refine ⟨nofun, fun hs => ?_⟩
      rcases hs with hs | ⟨_, _, _, _, _, e, -⟩
      · exact absurd hs h0
      · exact (hf _ _ _ _ _ e).elim

/-- **There are at most `2 ^ (links + 1)` of them**, and `2 ^ links` unless the row stands beside a condition on remainders. -/
theorem support_length {o : Outcome n rows} {s : Support n rows} (h : support o = some s) : s.named.length ≤ 2 ^ (links o.chain + 1) := by
  unfold support at h
  split at h
  · cases h
    refine Nat.le_trans (back_length _ _) ?_
    rw [List.length_singleton, Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  · split at h
    · split at h
      · cases h
        refine Nat.le_trans (back_length _ _) ?_
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (M88Size.distinct_length _) (parents_length _ _))
      · cases h
    · cases h

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The term has no total value**, because of the named guards. -/
theorem Support.excl_term (s : Support (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)) : Cleap.Bridge.AbsRules.Excl ρ e := M89Stop.excl_of_rows s.excl

end Request

end Cleap.Bridge.M109Parents
