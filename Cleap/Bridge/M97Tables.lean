import Cleap.Bridge.M97Facts

/-!
# Cleap.Bridge.M97Tables: what the equations of a round's tables say about the facts (step M97)

doc/TASK-LEAN-AFTER-867.md M97; doc/reports/REPORT-M97.md. Each name of a table stands for a row: a fact, an earlier line, or `0 ≤ y`. The equations of every table of a
round are true of these rows, taken as vectors. So a sum that the finder reads off a table is not just any sum: it is the table's own equation.

* `Says`: the equations are true. `Clean`: no name is in two columns, and an equation whose owner is also a column says nothing. `Real`: both, and the names are known.
* `Real.start`, `Real.pivot`, `Real.drop`, `Real.objective`: the tables of a round have this.
* `Real.made`: **a new fact that comes from a table has no number above that table's**: its coefficients come from the denominator, and its constant from the equation's.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M97Tables

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (numbers Wide)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M97Facts
open Cleap.Bridge.AbsCases (unit)

variable {n : Nat} {gs : List Con} {st : State} {ρ : Src → Vec} {t : Tab}

/-! ## True equations -/

/-- The constant's vector. -/
def e0 : Vec := fun i => if i = 0 then 1 else 0

def zero : Vec := fun _ => 0

/-- The vectors of a table's columns, with the constant's in front. -/
def col (ρ : Src → Vec) (cols : List Src) : Nat → Vec
  | 0 => e0
  | c + 1 => (cols.map ρ).getD c zero

/-- **Each equation is true**: the denominator times the owner, the constant, and the entries times the columns are 0 together. A slack is minus its row, so all has one sign. -/
def Says (ρ : Src → Vec) (t : Tab) : Prop := ∀ r ∈ t.eqns, ∀ i, t.den * ρ r.owner i + view (col ρ t.columns) (numbers r) i = 0

/-- No name twice in the columns. If an equation's owner is a column as well, then the equation only says that the two are equal. -/
structure Clean (t : Tab) : Prop where
  nodup : t.columns.Nodup
  own : ∀ r ∈ t.eqns, ∀ c, t.columns[c]? = some r.owner → ∀ k, (numbers r).getD k 0 = if k = c + 1 then -t.den else 0

theorem getD_set (v : Int) : ∀ (xs : List Int) (q k : Nat), q < xs.length → (xs.set q v).getD k 0 = if k = q then v else xs.getD k 0
  | [], _, _, h => nomatch h
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, k + 1, _ => (ite_eq_right (Nat.succ_ne_zero k)).symm
  | _ :: _, q + 1, 0, _ => (ite_eq_right (Nat.succ_ne_zero q).symm).symm
  | _ :: xs, q + 1, k + 1, h => by
    show (xs.set q v).getD k 0 = _
    rw [getD_set v xs q k (Nat.lt_of_succ_lt_succ h)]; simp only [Nat.succ_inj]; rfl

theorem col_set (ρ : Src → Vec) (s : Src) {cols : List Src} {q : Nat} (hq : q < cols.length) (c : Nat) :
    col ρ (cols.set q s) c = if c = q + 1 then ρ s else col ρ cols c := by
  cases c with
  | zero => rw [ite_eq_right (Nat.succ_ne_zero q).symm]; rfl
  | succ c =>
    show ((cols.set q s).map ρ).getD c zero = if c + 1 = q + 1 then ρ s else (cols.map ρ).getD c zero
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases e : q = c
    · rw [ite_eq_left e, ite_eq_left (e ▸ hq), ite_eq_left (congrArg (· + 1) e.symm)]; rfl
    · rw [ite_eq_right e, ite_eq_right fun h => e (Nat.succ.inj h).symm]

theorem view_change (w : Vec) (i : Nat) : ∀ (z : List Int) (C D : Nat → Vec) (q : Nat), (∀ c, D c = if c = q then w else C c) →
    view D z i = view C z i + z.getD q 0 * (w i - C q i)
  | [], _, _, _, _ => by show 0 = 0 + 0 * _; omega
  | x :: xs, C, D, q, h => by
    show x * D 0 i + view (fun c => D (c + 1)) xs i = x * C 0 i + view (fun c => C (c + 1)) xs i + _
    cases q with
    | zero =>
      have e : (fun c => D (c + 1)) = fun c => C (c + 1) := funext fun c => (h (c + 1)).trans (ite_eq_right (Nat.succ_ne_zero c))
      rw [e, h 0, ite_eq_left rfl]
      show _ = _ + x * _
      rw [Int.mul_sub]; omega
    | succ q =>
      rw [view_change w i xs (fun c => C (c + 1)) (fun c => D (c + 1)) q fun c => by rw [h (c + 1)]; simp only [Nat.succ_inj],
        h 0, ite_eq_right (Nat.succ_ne_zero q).symm]
      show _ = _ + xs.getD q 0 * _
      omega

/-! ## A pivot -/

/-- The new equations of a pivot, one by one: the pivot's own row for every equation of its owner, and the others eliminated. All times one sign. -/
theorem pivot_row {p : Eqn} {q : Nat} {r : Eqn} (h : r ∈ (t.pivot p q).eqns) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ (t.pivot p q).den = s * p.entries.getD q 0 ∧ ((∃ u ∈ t.eqns, u.owner = p.owner ∧ r.owner = t.columns.getD q p.owner ∧
        numbers r = ((numbers p).set (q + 1) t.den).map (s * ·)) ∨
      ∃ u ∈ t.eqns, u.owner ≠ p.owner ∧ r.owner = u.owner ∧ numbers r = (elim t.den (numbers p) (q + 1) (numbers u)).map (s * ·)) := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  refine ⟨if p.entries.getD q 0 < 0 then -1 else 1, ?_, rfl, ?_⟩
  · split
    · exact .inr rfl
    · exact .inl rfl
  · by_cases c : u.owner = p.owner
    · dsimp only; rw [ite_eq_left c]; exact .inl ⟨u, hu, c, rfl, rfl⟩
    · dsimp only; rw [ite_eq_right c]; exact .inr ⟨u, hu, c, rfl, rfl⟩

theorem column_lt {p : Eqn} (g : Good t) (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : q < t.columns.length := by
  rw [← g.wide p hp]
  exact Nat.not_le.mp fun hq => ha (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]; rfl)

/-- **A pivot keeps the equations true.** -/
theorem Says.pivot (h : Says ρ t) (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Says ρ (t.pivot p q) := by
  intro r hr i
  have hq := column_lt g hp ha
  have hq' : q + 1 < (numbers p).length := by show _ < p.entries.length + 1; rw [g.wide p hp]; exact Nat.succ_lt_succ hq
  have hp' := h p hp i
  obtain ⟨s, _, hd, hr⟩ := pivot_row hr
  have hc : col ρ (t.pivot p q).columns = col ρ (t.columns.set q p.owner) := rfl
  have change := fun z => view_change (ρ p.owner) i z (col ρ t.columns) (col ρ (t.columns.set q p.owner)) (q + 1) (col_set ρ p.owner hq)
  have ea : (numbers p).getD (q + 1) 0 = p.entries.getD q 0 := rfl
  rw [hc, hd]
  rcases hr with ⟨u, hu, _, ho, hn⟩ | ⟨u, hu, _, ho, hn⟩
  · have eo : ρ r.owner = col ρ t.columns (q + 1) := by
      rw [ho]
      show _ = (t.columns.map ρ).getD q zero
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
    rw [hn, view_scale, eo, view_set _ _ _ _ _ hq', change, col_set ρ p.owner hq, ite_eq_left rfl, ea, Int.mul_assoc, ← Int.mul_add, Int.mul_sub, Int.sub_mul]
    exact Int.mul_eq_zero.mpr (.inr (by omega))
  · have hu' := h u hu i
    have h3 := view_elim g.whole (List.mem_map_of_mem hp) (List.mem_map_of_mem hu) (congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)) hq'
      (col ρ (t.columns.set q p.owner)) i
    rw [change (numbers p), change (numbers u), col_set ρ p.owner hq, ite_eq_left rfl, ea,
      show view (col ρ t.columns) (numbers p) i = -(t.den * ρ p.owner i) by omega, show view (col ρ t.columns) (numbers u) i = -(t.den * ρ u.owner i) by omega] at h3
    rw [hn, view_scale, ho, Int.mul_assoc, ← Int.mul_add]
    refine Int.mul_eq_zero.mpr (.inr ((Int.mul_eq_zero.mp ?_).resolve_left (Int.ne_of_gt g.pos)))
    rw [Int.mul_add, h3]
    generalize p.entries.getD q 0 = a, (numbers u).getD (q + 1) 0 = b
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_left_comm a b, Int.mul_left_comm a t.den, Int.mul_left_comm b t.den]
    omega

theorem columns_eq {cols : List Src} (h : cols.Nodup) {c c' : Nat} {s : Src} (h1 : cols[c]? = some s) (h2 : cols[c']? = some s) : c = c' := by
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  have i1 := h.idxOf_getElem c l1
  have i2 := h.idxOf_getElem c' l2
  rw [e1] at i1; rw [e2] at i2
  exact i1.symm.trans i2

theorem nodup_set {s : Src} : ∀ {cols : List Src} {q : Nat}, cols.Nodup → (∀ c, cols[c]? = some s → c = q) → (cols.set q s).Nodup
  | [], _, h, _ => h
  | x :: xs, 0, h, hs => by
    obtain ⟨_, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h2⟩
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hm
    exact absurd (hs (c + 1) hc) (Nat.succ_ne_zero c)
  | x :: xs, q + 1, h, hs => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_set h2 fun c hc => Nat.succ.inj (hs (c + 1) hc)⟩
    rcases List.mem_or_eq_of_mem_set hm with hm | e
    · exact h1 hm
    · exact absurd (hs 0 (congrArg some e)) (Nat.succ_ne_zero q).symm

/-- **A pivot keeps the names apart.** If the pivot's owner is a column already, then its equation is 0 in all other columns, so the pivot is in that one. -/
theorem Clean.pivot (h : Clean t) (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Clean (t.pivot p q) := by
  have hq := column_lt g hp ha
  have hq' : q + 1 < (numbers p).length := by show _ < p.entries.length + 1; rw [g.wide p hp]; exact Nat.succ_lt_succ hq
  have only : ∀ c, t.columns[c]? = some p.owner → c = q := by
    intro c hc
    have h1 := h.own p hp c hc (q + 1)
    by_cases e : c = q
    · exact e
    · rw [ite_eq_right fun h => e (Nat.succ.inj h).symm] at h1; exact absurd h1 ha
  refine ⟨nodup_set h.nodup only, fun r hr c hc k => ?_⟩
  obtain ⟨s, _, hd, hr⟩ := pivot_row hr
  have hc : (t.columns.set q p.owner)[c]? = some r.owner := hc
  rw [List.getElem?_set] at hc
  rw [hd]
  rcases hr with ⟨u, hu, _, ho, hn⟩ | ⟨u, hu, hne, ho, hn⟩
  · -- The new owner was the column `q`. It is a column again only if it is the old owner too.
    have hcol : t.columns[q]? = some r.owner := by rw [ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
    have hcq : c = q ∧ r.owner = p.owner := by
      split at hc
      · next e => exact ⟨e.symm, (Option.some.inj hc).symm⟩
      · next e => exact absurd (columns_eq h.nodup hcol hc) e
    obtain ⟨rfl, eo⟩ := hcq
    have hz := h.own p hp c (eo ▸ hcol)
    have ea : p.entries.getD c 0 = -t.den := (hz (c + 1)).trans (ite_eq_left rfl)
    rw [hn, getD_map (s * ·) (Int.mul_zero s), getD_set _ _ _ _ hq', ea]
    by_cases e : k = c + 1
    · rw [ite_eq_left e, ite_eq_left e, Int.mul_neg, Int.neg_neg]
    · rw [ite_eq_right e, ite_eq_right e, hz k, ite_eq_right e]; exact Int.mul_zero s
  · have hcq : c ≠ q ∧ t.columns[c]? = some u.owner := by
      split at hc
      · next e =>
        exact absurd ((Option.some.inj hc).trans ho).symm hne
      · next e => exact ⟨fun h => e h.symm, ho ▸ hc⟩
    have hz := h.own u hu c hcq.2
    have hb : (numbers u).getD (q + 1) 0 = 0 := (hz (q + 1)).trans (ite_eq_right fun e => hcq.1 (Nat.succ.inj e).symm)
    have hl : (numbers u).length = (numbers p).length := congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)
    rw [hn, getD_map (s * ·) (Int.mul_zero s)]
    unfold elim
    rw [getD_set _ _ _ _ (by rw [List.length_zipWith, hl, Nat.min_self]; exact hq'), hb]
    by_cases e : k = q + 1
    · rw [ite_eq_left e, ite_eq_right fun h => hcq.1 (Nat.succ.inj (h.symm.trans e))]; exact Int.mul_zero s
    · rw [ite_eq_right e, getD_zip (fun x y => (x * (numbers p).getD (q + 1) 0 - 0 * y) / t.den) (by rw [Int.zero_mul, Int.zero_mul]; exact Int.zero_ediv _) _ _ _ hl, hz k,
        Int.zero_mul, Int.sub_zero, show (numbers p).getD (q + 1) 0 = p.entries.getD q 0 from rfl]
      split
      · rw [Int.neg_mul, Int.neg_ediv_of_dvd (Int.dvd_mul_right ..), Int.mul_ediv_cancel_left _ (Int.ne_of_gt g.pos), Int.mul_neg]
      · rw [Int.zero_mul, Int.zero_ediv, Int.mul_zero]

/-! ## Known names -/

/-- The name stands for a row, and `ρ` is that row. -/
def Knows (n : Nat) (gs : List Con) (st : State) (ρ : Src → Vec) (s : Src) : Prop := ∃ r, say n gs st.lines s = .ok r ∧ vec r = ρ s

/-- The place `n` of step M41's sums is no known name. -/
theorem Knows.place (h : Knows n gs st ρ (.unknown n)) : False := by
  obtain ⟨r, h, _⟩ := h
  unfold say at h
  dsimp only [M23Round.find] at h
  rw [ite_eq_right (Nat.lt_irrefl n)] at h; cases h

/-- **What the tables of a round have.** All names are known, but for the place `n` of a sum. If two equations have that owner, they are the same. -/
structure Real (n : Nat) (gs : List Con) (st : State) (ρ : Src → Vec) (t : Tab) : Prop where
  good : Good t
  says : Says ρ t
  clean : Clean t
  columns : ∀ s ∈ t.columns, Knows n gs st ρ s
  owners : ∀ r ∈ t.eqns, r.owner = .unknown n ∨ Knows n gs st ρ r.owner
  lone : ∀ r ∈ t.eqns, ∀ r' ∈ t.eqns, r.owner = .unknown n → r'.owner = .unknown n → numbers r = numbers r'

theorem Real.longer (h : Real n gs st ρ t) {st' : State} (l : Longer st st') : Real n gs st' ρ t :=
  have up : ∀ s, Knows n gs st ρ s → Knows n gs st' ρ s := fun _ ⟨r, a, b⟩ => ⟨r, l.say a, b⟩
  { h with columns := fun s hs => up s (h.columns s hs), owners := fun r hr => (h.owners r hr).imp_right (up _) }

theorem Real.pivot (h : Real n gs st ρ t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) (hne : p.owner ≠ .unknown n) :
    Real n gs st ρ (t.pivot p q) := by
  have hq := column_lt h.good hp ha
  have hk : Knows n gs st ρ p.owner := (h.owners p hp).resolve_left hne
  have enters : Knows n gs st ρ (t.columns.getD q p.owner) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; exact h.columns _ (List.getElem_mem hq)
  refine ⟨h.good.pivot hp ha, h.says.pivot h.good hp ha, h.clean.pivot h.good hp ha, fun s hs => ?_, fun r hr => ?_, fun r hr r' hr' e e' => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hs with hs | rfl
    · exact h.columns s hs
    · exact hk
  · obtain ⟨_, _, _, hr⟩ := pivot_row hr
    rcases hr with ⟨_, _, _, ho, _⟩ | ⟨u, hu, _, ho, _⟩
    · rw [ho]; exact .inr enters
    · rw [ho]; exact h.owners u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hr'
    by_cases c : u.owner = p.owner
    · dsimp only at e; rw [ite_eq_left c] at e; exact ((e ▸ enters : Knows n gs st ρ (.unknown n))).place.elim
    · by_cases c' : u'.owner = p.owner
      · dsimp only at e'; rw [ite_eq_left c'] at e'; exact ((e' ▸ enters : Knows n gs st ρ (.unknown n))).place.elim
      · dsimp only at e e' ⊢
        rw [ite_eq_right c] at e ⊢
        rw [ite_eq_right c'] at e' ⊢
        have := h.lone u hu u' hu' e e'
        show (elim t.den (numbers p) (q + 1) (numbers u)).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·) =
          (elim t.den (numbers p) (q + 1) (numbers u')).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·)
        rw [this]

/-! ## The first table -/

/-- What the names stand for at the beginning of a round. -/
def meaning (n : Nat) (gs : List Con) (st : State) (s : Src) : Vec := match say n gs st.lines s with
  | .ok r => vec r
  | .error _ => zero

theorem meaning_eq {s : Src} {r : Row} (h : say n gs st.lines s = .ok r) : Knows n gs st (meaning n gs st) s := ⟨r, h, by unfold meaning; rw [h]⟩

theorem say_unknown {ls : List Line} {j : Nat} (h : j < n) : say n gs ls (.unknown j) = .ok (unit n j (-1), 0) := by
  unfold say; dsimp only [M23Round.find]; exact ite_eq_left h

theorem view_start (i : Nat) : ∀ (xs : List Int) (k : Nat) (C : Nat → Vec), (∀ c, c < xs.length → C c i = if i = c + k + 1 then -1 else 0) →
    view C xs i = if k < i then -xs.getD (i - k - 1) 0 else 0
  | [], k, _, _ => by show 0 = _; split <;> rfl
  | x :: xs, k, C, h => by
    show x * C 0 i + view (fun c => C (c + 1)) xs i = _
    rw [h 0 (Nat.succ_pos _), view_start i xs (k + 1) (fun c => C (c + 1)) fun c hc => by rw [h (c + 1) (Nat.succ_lt_succ hc), show c + 1 + k + 1 = c + (k + 1) + 1 by omega],
      Nat.zero_add]
    rcases Nat.lt_trichotomy i (k + 1) with h1 | h1 | h1
    · rw [ite_eq_right (Nat.ne_of_lt h1), ite_eq_right (by omega), ite_eq_right (by omega), Int.mul_zero]; rfl
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), show i - k - 1 = 0 by omega, List.getD_cons_zero]; omega
    · rw [ite_eq_right (Nat.ne_of_gt h1), ite_eq_left h1, ite_eq_left (by omega), show i - k - 1 = (i - (k + 1) - 1) + 1 by omega, List.getD_cons_succ, Int.mul_zero, Int.zero_add]

theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ_eq_map]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.pairwise_map.mpr ((range_nodup n).imp fun h e => h (Nat.succ.inj e))⟩
    obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e

/-- **A round's first table is true of the facts**, from which it is made. -/
theorem Real.start (h : Told n gs st) : Real n gs st (meaning n gs st) (M30Bound.start n st.facts) := by
  have hcol : ∀ c s, (M30Bound.start n st.facts).columns[c]? = some s → s = .unknown c ∧ c < n := by
    intro c s hc
    have hc : ((List.range n).map Src.unknown)[c]? = some s := hc
    rw [List.getElem?_map] at hc
    by_cases hn : c < n
    · rw [List.getElem?_range hn] at hc; cases hc; exact ⟨rfl, hn⟩
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at hc; cases hc
  refine ⟨start_good h.even.facts, fun r hr i => ?_, ⟨List.pairwise_map.mpr ((range_nodup n).imp fun h e => h (by cases e; rfl)), fun r hr c hc k => ?_⟩, fun s hs => ?_,
    fun r hr => ?_, fun r hr r' hr' e e' => ?_⟩
  · obtain ⟨⟨s, r⟩, hf, rfl⟩ := List.mem_map.mp hr
    have hs := h.facts _ hf
    have hn : r.1.length = n := h.even.facts _ hf
    have e : meaning n gs st s = vec r := by unfold meaning; rw [hs]
    show 1 * meaning n gs st s i + (-r.2 * e0 i + view (fun c => (((List.range n).map Src.unknown).map (meaning n gs st)).getD c zero) r.1 i) = 0
    rw [e, view_start i r.1 0 _ fun c hc => ?_]
    · cases i with
      | zero => show 1 * r.2 + (-r.2 * 1 + 0) = 0; omega
      | succ i => rw [ite_eq_left (Nat.succ_pos i)]; show 1 * r.1.getD i 0 + (-r.2 * 0 + -r.1.getD i 0) = 0; omega
    · have hc : c < n := hn ▸ hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hc]
      show meaning n gs st (.unknown c) i = _
      unfold meaning
      rw [say_unknown hc]
      show vec (unit n c (-1), 0) i = _
      rw [unit_vec]; simp only [hc, and_true, Nat.add_zero]
  · obtain ⟨⟨s, r⟩, hf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, hn⟩ := hcol c _ hc
    have e : s = .unknown c := e
    have hs := h.facts _ hf
    rw [show (s, r).1 = .unknown c from e, say_unknown hn] at hs
    cases (Except.ok.inj hs : _ = r)
    have := unit_vec n c k
    simp only [hn, and_true] at this
    show (-(0 : Int) :: unit n c (-1)).getD k 0 = _
    exact this
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    exact meaning_eq (say_unknown (List.mem_range.mp hj))
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    exact .inr (meaning_eq (h.facts f hf))
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    have e : f.1 = .unknown n := e
    have := meaning_eq (h.facts f hf)
    rw [e] at this
    exact this.place.elim

/-! ## A sum of step M41 -/

/-- `ρ`, and at the place `n` the sum. -/
def aim (n : Nat) (ρ : Src → Vec) (w : Vec) (s : Src) : Vec := if s = .unknown n then w else ρ s

theorem aim_known {w : Vec} {s : Src} (h : Knows n gs st ρ s) : aim n ρ w s = ρ s := ite_eq_right fun e => by rw [e] at h; exact h.place

/-- **An equation of the sum can be left out**, and then only known names are left. -/
theorem Real.drop {w : Vec} (h : Real n gs st (aim n ρ w) t) (hk : ∀ s, Knows n gs st (aim n ρ w) s → Knows n gs st ρ s) :
    Real n gs st ρ { t with eqns := t.eqns.filter (·.owner != .unknown n) } ∧ ∀ r ∈ t.eqns.filter (·.owner != .unknown n), r.owner ≠ .unknown n := by
  have old : ∀ r ∈ t.eqns.filter (·.owner != .unknown n), r ∈ t.eqns ∧ r.owner ≠ .unknown n := fun r hr => by
    obtain ⟨a, b⟩ := List.mem_filter.mp hr; exact ⟨a, bne_iff_ne.mp b⟩
  have ecol : t.columns.map (aim n ρ w) = t.columns.map ρ := List.map_congr_left fun s hs => aim_known (hk s (h.columns s hs))
  refine ⟨⟨h.good.sub rfl rfl fun r hr => (old r hr).1, fun r hr i => ?_, ⟨h.clean.nodup, fun r hr => h.clean.own r (old r hr).1⟩, fun s hs => hk s (h.columns s hs),
    fun r hr => .inr (hk _ ((h.owners r (old r hr).1).resolve_left (old r hr).2)), fun r hr _ _ e => absurd e (old r hr).2⟩, fun r hr => (old r hr).2⟩
  have := h.says r (old r hr).1 i
  have e : col (aim n ρ w) t.columns = col ρ t.columns := funext fun c => by
    cases c with
    | zero => rfl
    | succ c => show (t.columns.map _).getD c zero = (t.columns.map _).getD c zero; rw [ecol]
  rw [e, aim_known (hk _ ((h.owners r (old r hr).1).resolve_left (old r hr).2))] at this
  exact this

theorem view_mark_one (c : Int) (s : Src) (i : Nat) : ∀ (cols : List Src), cols.Nodup →
    view (fun k => (cols.map ρ).getD k zero) (cols.map fun t => if t == s then -c else 0) i = if s ∈ cols then -c * ρ s i else 0
  | [], _ => rfl
  | t :: ts, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    show (if t == s then -c else 0) * ρ t i + view (fun k => (ts.map ρ).getD k zero) (ts.map _) i = _
    rw [view_mark_one c s i ts h2]
    by_cases e : t = s
    · subst e
      rw [ite_eq_left (beq_self_eq_true t), ite_eq_right h1, ite_eq_left (.head _), Int.add_zero]
    · rw [ite_eq_right fun h => e (beq_iff_eq.mp h), Int.zero_mul, Int.zero_add]
      by_cases hs : s ∈ ts
      · rw [ite_eq_left hs, ite_eq_left (.tail _ hs)]
      · rw [ite_eq_right hs, ite_eq_right fun h => by
          cases h with
          | head => exact e rfl
          | tail _ h => exact hs h]

theorem constant_zero (n : Nat) : ∀ ds : M41Pair.Direction, (ds.map fun (c, j) => c * vec (unit n j (-1), 0) 0).sum = 0
  | [] => rfl
  | cj :: ds => by show cj.1 * 0 + (ds.map _).sum = 0; rw [constant_zero n ds, Int.mul_zero]; rfl

/-- **Step M41's sum as one more equation** is true too, with its own vector at the place `n`. -/
theorem Real.objective (h : Real n gs st ρ t) (hk : ∀ r ∈ t.eqns, r.owner ≠ .unknown n) (dir : M41Pair.Direction) (hd : ∀ cj ∈ dir, cj.2 < n) :
    ∃ w, w 0 = 0 ∧ (∀ i, ∃ ds : M41Pair.Direction, ds.Sublist dir ∧ w i = (ds.map fun (c, j) => c * vec (unit n j (-1), 0) i).sum) ∧
      Real n gs st (aim n ρ w) { t with eqns := t.eqns ++ [M41Pair.objective n t dir] } := by
  have hρ : ∀ j, j < n → ∀ s, s = Src.unknown j → Knows n gs st ρ s → ρ s = vec (unit n j (-1), 0) := by
    rintro j hj _ rfl ⟨r, a, b⟩
    rw [say_unknown hj] at a; cases a; exact b.symm
  have key : ∀ (dir : M41Pair.Direction) (z : Eqn) (w : Vec), (∀ cj ∈ dir, cj.2 < n) → z.entries.length = t.columns.length →
      (∀ i, t.den * w i + view (col ρ t.columns) (numbers z) i = 0) →
      let u := dir.foldl (init := z) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
        | some r => (⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ : Eqn)
        | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩
      u.owner = z.owner ∧ ∃ ds : M41Pair.Direction, ds.Sublist dir ∧
        ∀ i, t.den * (w i + (ds.map fun (c, j) => c * vec (unit n j (-1), 0) i).sum) + view (col ρ t.columns) (numbers u) i = 0 := by
    intro dir
    induction dir with
    | nil => intro z w _ _ h6; exact ⟨rfl, [], .slnil, fun i => by show t.den * (w i + 0) + _ = 0; rw [Int.add_zero]; exact h6 i⟩
    | cons cj dir ih =>
      obtain ⟨c, j⟩ := cj
      intro z w hs hl h6
      have hj : j < n := hs _ (.head _)
      dsimp only
      rw [List.foldl_cons]
      dsimp only
      cases e : t.eqns.find? (·.owner == .unknown j) with
      | some r =>
        have hr := List.mem_of_find?_eq_some e
        have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)
        have h7 := h.says r hr
        have hl' : z.entries.length = r.entries.length := hl.trans (h.good.wide r hr).symm
        have ev := hρ j hj r.owner ho ((h.owners r hr).resolve_left (hk r hr))
        obtain ⟨a, ds, b, d⟩ := ih ⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ (fun i => w i + c * ρ r.owner i)
          (fun cj h => hs cj (.tail _ h)) (by show (z.entries.zipWith _ r.entries).length = _; rw [List.length_zipWith, ← hl', Nat.min_self, hl]) fun i => by
            have h8 := view_zip 1 1 c (fun x y => x + c * y) i (col ρ t.columns) (numbers z) (numbers r) (congrArg (· + 1) hl') fun xy _ => by
              rw [Int.one_mul, Int.one_mul]
            rw [Int.one_mul, Int.one_mul] at h8
            show t.den * (w i + c * ρ r.owner i) + view _ ((numbers z).zipWith (fun x y => x + c * y) (numbers r)) i = 0
            rw [h8, Int.mul_add, Int.mul_left_comm t.den c, show view (col ρ t.columns) (numbers z) i = -(t.den * w i) by have := h6 i; omega,
              show view (col ρ t.columns) (numbers r) i = -(t.den * ρ r.owner i) by have := h7 i; omega, Int.mul_neg]
            omega
        refine ⟨a, (c, j) :: ds, b.cons_cons _, fun i => ?_⟩
        have := d i
        dsimp only at this
        rw [ev, Int.add_assoc] at this
        exact this
      | none =>
        have h9 : ∀ i, t.den * (w i + c * (if Src.unknown j ∈ t.columns then ρ (.unknown j) else zero) i) +
            view (col ρ t.columns) (numbers ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩) i = 0 := by
          intro i
          have h8 := view_mark t.den c i (.unknown j) z.entries t.columns (fun k => (t.columns.map ρ).getD k zero) hl
          have h6 : t.den * w i + (z.const * e0 i + view (fun k => (t.columns.map ρ).getD k zero) z.entries i) = 0 := h6 i
          show t.den * (w i + c * _) + (z.const * e0 i + view (fun k => (t.columns.map ρ).getD k zero) (z.entries.zipWith _ t.columns) i) = 0
          rw [h8, view_mark_one c _ i _ h.clean.nodup, Int.mul_add]
          have e : c * (if Src.unknown j ∈ t.columns then ρ (.unknown j) else zero) i = -(if Src.unknown j ∈ t.columns then -c * ρ (.unknown j) i else 0) := by
            split
            · rw [Int.neg_mul, Int.neg_neg]
            · exact Int.mul_zero c
          rw [e, Int.mul_neg]; omega
        obtain ⟨a, ds, b, d⟩ := ih _ _ (fun cj h => hs cj (.tail _ h))
          (by show (z.entries.zipWith _ t.columns).length = _; rw [List.length_zipWith, hl, Nat.min_self]) h9
        by_cases hm : Src.unknown j ∈ t.columns
        · refine ⟨a, (c, j) :: ds, b.cons_cons _, fun i => ?_⟩
          have := d i
          rw [ite_eq_left hm, hρ j hj _ rfl (h.columns _ hm), Int.add_assoc] at this
          exact this
        · refine ⟨a, ds, b.cons _, fun i => ?_⟩
          have := d i
          rw [ite_eq_right hm, show c * zero i = 0 from Int.mul_zero c, Int.add_zero] at this
          exact this
  obtain ⟨ho, ds, hs, hw⟩ := key dir ⟨.unknown n, t.columns.map fun _ => 0, 0⟩ zero hd (List.length_map _) fun i => by
    show t.den * 0 + (0 * _ + view _ (t.columns.map fun _ => 0) i) = 0
    rw [view_zeros i _ _ fun x hx => by obtain ⟨_, _, e⟩ := List.mem_map.mp hx; exact e.symm]; omega
  have ho : (M41Pair.objective n t dir).owner = .unknown n := ho
  let w : Vec := fun i => (ds.map fun (c, j) => c * vec (unit n j (-1), 0) i).sum
  have known : ∀ s, Knows n gs st ρ s → Knows n gs st (aim n ρ w) s := fun s hs => by rw [Knows, aim_known hs]; exact hs
  have ecol : col (aim n ρ w) t.columns = col ρ t.columns := funext fun c => by
    cases c with
    | zero => rfl
    | succ c => show (t.columns.map _).getD c zero = (t.columns.map _).getD c zero; rw [List.map_congr_left fun s hs => aim_known (h.columns s hs)]
  refine ⟨w, ?_, fun i => ⟨ds, hs, rfl⟩, h.good.objective n dir, fun r hr i => ?_, ⟨h.clean.nodup, fun r hr c hc => ?_⟩, fun s hs => known s (h.columns s hs), fun r hr => ?_,
    fun r hr r' hr' e e' => ?_⟩
  · exact constant_zero n ds
  all_goals rcases List.mem_append.mp hr with hr | hr
  · show t.den * aim n ρ w r.owner i + view (col (aim n ρ w) t.columns) (numbers r) i = 0
    rw [ecol, aim_known ((h.owners r hr).resolve_left (hk r hr))]; exact h.says r hr i
  · rw [List.mem_singleton.mp hr]
    show t.den * aim n ρ w (M41Pair.objective n t dir).owner i + view (col (aim n ρ w) t.columns) (numbers (M41Pair.objective n t dir)) i = 0
    rw [ecol, ho, show aim n ρ w (.unknown n) = w from ite_eq_left rfl]
    have := hw i
    rw [show zero i = 0 from rfl, Int.zero_add] at this
    exact this
  · exact h.clean.own r hr c hc
  · rw [List.mem_singleton.mp hr, ho] at hc
    exact (h.columns _ (List.mem_of_getElem? hc)).place.elim
  · exact .inr (known _ ((h.owners r hr).resolve_left (hk r hr)))
  · rw [List.mem_singleton.mp hr]; exact .inl ho
  · exact absurd e (hk r hr)
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact absurd e' (hk r' hr')
    · rw [List.mem_singleton.mp hr, List.mem_singleton.mp hr']

/-! ## The sum that an equation gives -/

theorem combine_filter (ρ : Src → Vec) (i : Nat) : ∀ ps : List (Int × Src), combine ρ (ps.filter (·.1 ≠ 0)) i = combine ρ ps i
  | [] => rfl
  | (m, s) :: ps => by
    have ih := combine_filter ρ i ps
    rw [List.filter_cons]
    by_cases e : m = 0
    · rw [ite_eq_right (by simp only [e, ne_eq, not_true_eq_false, decide_false]; exact Bool.false_ne_true), ih]
      show _ = m * ρ s i + combine ρ ps i
      rw [e, Int.zero_mul, Int.zero_add]
    · rw [ite_eq_left (decide_eq_true e)]
      show m * ρ s i + combine ρ (ps.filter _) i = m * ρ s i + combine ρ ps i
      rw [ih]

theorem combine_zip (ρ : Src → Vec) (i : Nat) : ∀ (xs : List Int) (cols : List Src), xs.length = cols.length →
    combine ρ (xs.zip cols) i = view (fun k => (cols.map ρ).getD k zero) xs i
  | [], [], _ => rfl
  | x :: xs, s :: cols, h => by
    show x * ρ s i + combine ρ (xs.zip cols) i = x * ρ s i + view (fun k => (cols.map ρ).getD k zero) xs i
    rw [combine_zip ρ i xs cols (Nat.succ.inj h)]

/-- **The parts of an equation add up to the equation itself.** -/
theorem Says.parts (h : Says ρ t) (w : Wide t) {r : Eqn} (hr : r ∈ t.eqns) (i : Nat) : combine ρ (t.parts r) i = -(t.den * ρ r.owner i) - r.const * e0 i := by
  have h1 : t.den * ρ r.owner i + (r.const * e0 i + view (fun k => (t.columns.map ρ).getD k zero) r.entries i) = 0 := h r hr i
  unfold Tab.parts
  rw [combine_filter, combine_zip ρ i _ _ (w r hr)]; omega

theorem gcd_fold : ∀ (ps : List (Int × Src)) (g : Nat), ps.foldl (fun g p => g.gcd p.1.natAbs) g ∣ g ∧ ∀ p ∈ ps, ps.foldl (fun g p => g.gcd p.1.natAbs) g ∣ p.1.natAbs
  | [], g => ⟨Nat.dvd_refl g, nofun⟩
  | p :: ps, g => by
    obtain ⟨h1, h2⟩ := gcd_fold ps (g.gcd p.1.natAbs)
    refine ⟨Nat.dvd_trans h1 (Nat.gcd_dvd_left ..), fun q hq => ?_⟩
    cases hq with
    | head => exact Nat.dvd_trans h1 (Nat.gcd_dvd_right ..)
    | tail _ hq => exact h2 q hq

/-- `lowest` divides the sum by a whole number. -/
theorem lowest_combine (ps : List (Int × Src)) : ∃ g : Nat, 0 < g ∧ ∀ (ρ : Src → Vec) (i : Nat), (g : Int) * combine ρ (lowest ps) i = combine ρ ps i := by
  unfold lowest
  dsimp only
  by_cases c : ps.foldl (fun g p => g.gcd p.1.natAbs) 0 ≤ 1
  · rw [ite_eq_left c]; exact ⟨1, Nat.one_pos, fun ρ i => Int.one_mul _⟩
  · rw [ite_eq_right c]
    have hg := (gcd_fold ps 0).2
    revert c hg
    generalize ps.foldl (fun g p => g.gcd p.1.natAbs) 0 = g
    intro c hg
    refine ⟨g, by omega, fun ρ i => ?_⟩
    induction ps with
    | nil => exact Int.mul_zero _
    | cons p ps ih =>
      show (g : Int) * (p.1 / g * ρ p.2 i + combine ρ (ps.map _) i) = p.1 * ρ p.2 i + combine ρ ps i
      rw [Int.mul_add, ih fun q hq => hg q (.tail _ hq), ← Int.mul_assoc, Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (hg p (.head _)))]

theorem lowest_names (ps : List (Int × Src)) : ∀ p ∈ lowest ps, ∃ q ∈ ps, q.2 = p.2 := by
  intro p hp
  unfold lowest at hp
  dsimp only at hp
  split at hp
  · exact ⟨p, hp, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact ⟨q, hq, rfl⟩

/-- A name whose row has no constant, and coefficients of 1, 0 and -1. -/
def Light (w : Vec) : Prop := w 0 = 0 ∧ ∀ i, (w i).natAbs ≤ 1

theorem unit_light (n j : Nat) : Light (vec (unit n j (-1), 0)) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [unit_vec]; split
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

/-- **A new fact from a table is no larger than the table**, before and after its division. `r` is the equation that gives it, and its owner an unknown or a sum. -/
theorem Real.made (h : Real n gs st ρ t) (ht : Told n gs st) {r : Eqn} (hr : r ∈ t.eqns) (hl : Light (ρ r.owner)) {divisor : Row → Nat} {f : Row}
    (hm : Made n gs st.lines (lowest (t.parts r)) divisor f) : Below (max t.den.natAbs r.const.natAbs) f := by
  refine made_of_sum hm fun sum hs i => ?_
  have hp : ∀ p ∈ lowest (t.parts r), ∀ r, say n gs st.lines p.2 = .ok r → vec r = ρ p.2 := by
    intro p hp r' e
    obtain ⟨q, hq, e'⟩ := lowest_names _ p hp
    obtain ⟨r'', a, b⟩ := h.columns q.2 (List.of_mem_zip (List.mem_filter.mp hq).1).2
    rw [e'] at a b
    rw [a] at e; cases e; exact b
  obtain ⟨g, hg, h1⟩ := lowest_combine (t.parts r)
  have h2 : (g : Int) * vec sum i = -(t.den * ρ r.owner i) - r.const * e0 i := by
    rw [sum_vec ht hp hs i, h1, h.says.parts h.good.wide hr i]
  have h3 : (vec sum i).natAbs ≤ (-(t.den * ρ r.owner i) - r.const * e0 i).natAbs := by
    rw [← h2, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ hg
  refine Nat.le_trans h3 ?_
  cases i with
  | zero =>
    rw [hl.1, show e0 0 = 1 from rfl, Int.mul_zero, Int.mul_one]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_right ..)
    omega
  | succ i =>
    rw [show e0 (i + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero, Int.natAbs_neg, Int.natAbs_mul]
    refine Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left _ (hl.2 (i + 1))) (Nat.le_of_eq (Nat.mul_one _))) (Nat.le_max_left ..)

end Cleap.Bridge.M97Tables
