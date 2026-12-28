import Cleap.Bridge.M97Rounds
import Cleap.Bridge.M95Reach

/-!
# Cleap.Bridge.M162Corner: a corner that a round reaches satisfies every fact of the round (step M162)

doc/TASK-LEAN-AFTER-1258.md M162; doc/reports/REPORT-M162.md. A round of the finder makes a table from its facts, goes to a corner that satisfies them all, and then from corner to
corner for the bounds. Here it is proved that it does: **the divisions of the pivots are exact (step M87), so nothing is lost on the way back**.

* `At`: numbers for the names, with one denominator, that satisfy all equations of a table. `At.back`: numbers for the table after a pivot are numbers for the table before it.
* `Whole`: what every table of a round has. `Whole.start`, `Whole.settle`, `Whole.bound`, `Whole.sum`: all of them have it.
* `Whole.facts`: at a corner without a negative constant every fact holds, **in fractions**. `Whole.point`: if the corner's numbers are whole, then they satisfy every fact.
* `no_corner`: if the facts have a sum that says `1 ≤ 0`, then no round reaches a corner. It ends in a contradiction, or without steps, or at a table that is too large.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M162Corner

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits (numbers Tab.all)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M87Run (Even)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M97Rounds (Plain)

variable {n : Nat} {gs : List Con} {st : State} {ρ : Src → Vec} {t : Tab} {v : Src → Int} {h : Int}

/-! ## Numbers for the names of a table -/

/-- The numbers of the columns, with the denominator in front. -/
def level (v : Src → Int) (h : Int) (cols : List Src) : Nat → Vec
  | 0 => fun _ => h
  | c + 1 => fun _ => (cols.map v).getD c 0

/-- **The numbers `v s / h` satisfy every equation of the table.** As in step M97 a name stands for the left side of its row, which is 0 or less where the row holds. -/
def At (v : Src → Int) (h : Int) (t : Tab) : Prop := ∀ r ∈ t.eqns, t.den * v r.owner + view (level v h t.columns) (numbers r) 0 = 0

/-- Equations of one owner are the same. So a pivot, which writes its own row for each of them, forgets nothing. -/
def Same (t : Tab) : Prop := ∀ r ∈ t.eqns, ∀ r' ∈ t.eqns, r.owner = r'.owner → numbers r = numbers r'

theorem level_set (v : Src → Int) (h : Int) (s : Src) {cols : List Src} {q : Nat} (hq : q < cols.length) (c : Nat) :
    level v h (cols.set q s) c = if c = q + 1 then (fun _ => v s) else level v h cols c := by
  cases c with
  | zero => rw [ite_eq_right (Nat.succ_ne_zero q).symm]; rfl
  | succ c =>
    show (fun _ => ((cols.set q s).map v).getD c 0) = if c + 1 = q + 1 then (fun _ => v s) else fun _ => (cols.map v).getD c 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases e : q = c
    · rw [ite_eq_left e, ite_eq_left (e ▸ hq), ite_eq_left (congrArg (· + 1) e.symm)]; rfl
    · rw [ite_eq_right e, ite_eq_right fun h => e (Nat.succ.inj h).symm]

/-- **Back over a pivot.** Its row gives the old owner's number again, and with it every other row, because the divisions were exact. -/
theorem At.back (g : Good t) (hs : Same t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) (a : At v h (t.pivot p q)) : At v h t := by
  have hq := column_lt g hp ha
  have hq' : q + 1 < (numbers p).length := by show _ < p.entries.length + 1; rw [g.wide p hp]; exact Nat.succ_lt_succ hq
  have ea : (numbers p).getD (q + 1) 0 = p.entries.getD q 0 := rfl
  have change := fun z => view_change (fun _ => v p.owner) 0 z (level v h t.columns) (level v h (t.columns.set q p.owner)) (q + 1) (level_set v h p.owner hq)
  have new : ∀ u ∈ t.eqns, ∃ r ∈ (t.pivot p q).eqns, r = (if u.owner = p.owner then
      ⟨t.columns.getD q p.owner, (p.entries.set q t.den).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·), (if p.entries.getD q 0 < 0 then -1 else 1) * p.const⟩ else
      ⟨u.owner, ((u.entries.zipWith (fun x y => (x * p.entries.getD q 0 - u.entries.getD q 0 * y) / t.den) p.entries).set q (-u.entries.getD q 0)).map
        ((if p.entries.getD q 0 < 0 then -1 else 1) * ·), (if p.entries.getD q 0 < 0 then -1 else 1) * ((u.const * p.entries.getD q 0 - u.entries.getD q 0 * p.const) / t.den)⟩) :=
    fun u hu => ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
  have sign : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) ≠ 0 := by split <;> decide
  have hd : (t.pivot p q).den = (if p.entries.getD q 0 < 0 then -1 else 1) * p.entries.getD q 0 := rfl
  have hc : level v h (t.pivot p q).columns = level v h (t.columns.set q p.owner) := rfl
  have old : level v h t.columns (q + 1) 0 = v (t.columns.getD q p.owner) := by
    show (t.columns.map v).getD q 0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
  -- The pivot's own row.
  have own : t.den * v p.owner + view (level v h t.columns) (numbers p) 0 = 0 := by
    obtain ⟨r, hr, e⟩ := new p hp
    rw [ite_eq_left rfl] at e
    have := a r hr
    have en : numbers r = ((numbers p).set (q + 1) t.den).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·) := by rw [e]; rfl
    rw [hd, hc, en, show r.owner = t.columns.getD q p.owner by rw [e], view_scale, view_set _ _ _ _ _ hq', change, level_set v h p.owner hq, ite_eq_left rfl, ea, old,
      Int.mul_assoc, ← Int.mul_add] at this
    have := (Int.mul_eq_zero.mp this).resolve_left sign
    rw [Int.mul_sub, Int.sub_mul] at this
    omega
  intro u hu
  by_cases c : u.owner = p.owner
  · rw [c, hs u hu p hp c]; exact own
  · obtain ⟨r, hr, e⟩ := new u hu
    rw [ite_eq_right c] at e
    have := a r hr
    have en : numbers r = (elim t.den (numbers p) (q + 1) (numbers u)).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·) := by rw [e]; rfl
    have h3 := view_elim g.whole (List.mem_map_of_mem hp) (List.mem_map_of_mem hu) (congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)) hq'
      (level v h (t.columns.set q p.owner)) 0
    rw [hd, hc, en, show r.owner = u.owner by rw [e], view_scale, Int.mul_assoc, ← Int.mul_add] at this
    have := (Int.mul_eq_zero.mp this).resolve_left sign
    rw [change (numbers p), change (numbers u), level_set v h p.owner hq, ite_eq_left rfl, ea, old,
      show view (level v h (t.columns.set q p.owner)) (elim t.den (numbers p) (q + 1) (numbers u)) 0 = -(p.entries.getD q 0 * v u.owner) by omega,
      show view (level v h t.columns) (numbers p) 0 = -(t.den * v p.owner) by omega] at h3
    refine (Int.mul_eq_zero.mp (?_ : p.entries.getD q 0 * _ = 0)).resolve_left ha
    generalize p.entries.getD q 0 = a, (numbers u).getD (q + 1) 0 = b at h3 ⊢
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_left_comm a b, Int.mul_left_comm a t.den, Int.mul_left_comm b t.den] at h3 ⊢
    omega

/-- **A pivot keeps equations of one owner the same**, also where the owner that was a column has an equation already. -/
theorem Same.pivot (hs : Same t) (g : Good t) (c : Clean t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Same (t.pivot p q) := by
  have hq := column_lt g hp ha
  have hq' : q + 1 < (numbers p).length := by show _ < p.entries.length + 1; rw [g.wide p hp]; exact Nat.succ_lt_succ hq
  have col : t.columns[q]? = some (t.columns.getD q p.owner) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
  -- An equation of the column that leaves becomes the pivot's own row.
  have met : ∀ u ∈ t.eqns, u.owner = t.columns.getD q p.owner → elim t.den (numbers p) (q + 1) (numbers u) = (numbers p).set (q + 1) t.den := by
    intro u hu e
    have hz := c.own u hu q (by rw [e]; exact col)
    have hb : (numbers u).getD (q + 1) 0 = -t.den := (hz (q + 1)).trans (ite_eq_left rfl)
    have hl : (numbers u).length = (numbers p).length := congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)
    have len : (elim t.den (numbers p) (q + 1) (numbers u)).length = (numbers p).length := by unfold elim; rw [List.length_set, List.length_zipWith, hl, Nat.min_self]
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < (numbers p).length
    · have key : (elim t.den (numbers p) (q + 1) (numbers u)).getD k 0 = ((numbers p).set (q + 1) t.den).getD k 0 := by
        unfold elim
        rw [getD_set _ _ _ _ (by rw [List.length_zipWith, hl, Nat.min_self]; exact hq'), hb, getD_set _ _ _ _ hq']
        by_cases e : k = q + 1
        · rw [ite_eq_left e, ite_eq_left e, Int.neg_neg]
        · rw [ite_eq_right e, ite_eq_right e, getD_zip (fun x y => (x * (numbers p).getD (q + 1) 0 - -t.den * y) / t.den) (by rw [Int.zero_mul, Int.mul_zero]; exact Int.zero_ediv _) _ _ _ hl,
            hz k, ite_eq_right e, Int.zero_mul, Int.neg_mul, Int.sub_neg, Int.zero_add, Int.mul_ediv_cancel_left _ (Int.ne_of_gt g.pos)]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hk), List.getElem?_eq_getElem (by rw [List.length_set]; exact hk)] at key
      rw [List.getElem?_eq_getElem (len ▸ hk), List.getElem?_eq_getElem (by rw [List.length_set]; exact hk)]
      exact congrArg some key
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_set]; omega)]
  intro r hr r' hr' e
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hr'
  by_cases c1 : u.owner = p.owner <;> by_cases c2 : u'.owner = p.owner <;> dsimp only at e ⊢
  · rw [ite_eq_left c1, ite_eq_left c2]
  · rw [ite_eq_left c1, ite_eq_right c2] at e ⊢
    exact congrArg (List.map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·)) (met u' hu' e.symm).symm
  · rw [ite_eq_right c1, ite_eq_left c2] at e ⊢
    exact congrArg (List.map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·)) (met u hu e)
  · rw [ite_eq_right c1, ite_eq_right c2] at e ⊢
    exact congrArg (fun z => (elim t.den (numbers p) (q + 1) z).map ((if p.entries.getD q 0 < 0 then -1 else 1) * ·)) (hs u hu u' hu' e)

/-! ## What every table of a round has -/

/-- Numbers for the unknowns with the denominator in front, as a row's numbers need them. -/
def place (Y : Nat → Int) (h : Int) : Nat → Vec
  | 0 => fun _ => h
  | j + 1 => fun _ => Y j

/-- The left side of a row at `Y / h`, times `h`. The row holds there if this is 0 or less. -/
def side (Y : Nat → Int) (h : Int) (r : Row) : Int := view (place Y h) (r.2 :: r.1) 0

/-- **A table of a round.** Beside step M97's invariant: whatever numbers satisfy the table, they satisfy the equation of every fact that the round began with. -/
structure Fit (n : Nat) (gs : List Con) (st : State) (t : Tab) : Prop where
  real : Real n gs st (meaning n gs st) t
  plain : Plain n t
  same : Same t
  back : ∀ (v : Src → Int) (h : Int), At v h t → ∀ f ∈ st.facts, v f.1 = side (fun j => -v (.unknown j)) h f.2

/-- No fact is broken at the corner. -/
def Low (t : Tab) : Prop := ∀ r ∈ t.eqns, 0 ≤ r.const

theorem view_neg (i : Nat) : ∀ (xs : List Int) (C E : Nat → Vec), (∀ c, c < xs.length → E c i = -C c i) → view E xs i = -view C xs i
  | [], _, _, _ => rfl
  | x :: xs, C, E, h => by
    show x * E 0 i + view (fun c => E (c + 1)) xs i = -(x * C 0 i + view (fun c => C (c + 1)) xs i)
    rw [h 0 (Nat.succ_pos _), view_neg i xs (fun c => C (c + 1)) (fun c => E (c + 1)) fun c hc => h (c + 1) (Nat.succ_lt_succ hc), Int.mul_neg]; omega

theorem Fit.start (h : Told n gs st) : Fit n gs st (M30Bound.start n st.facts) := by
  refine ⟨.start h, M97Rounds.start_plain h, fun r hr r' hr' e => ?_, fun v d a f hf => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hr'
    have e : f.1 = f'.1 := e
    have h1 := h.facts f hf
    rw [e, h.facts f' hf'] at h1
    exact congrArg (fun x : Row => -x.2 :: x.1) (Except.ok.inj h1).symm
  · have hn : f.2.1.length = n := h.even.facts _ hf
    have := a _ (List.mem_map_of_mem hf)
    have e := view_neg 0 f.2.1 (fun c => level v d ((List.range n).map .unknown) (c + 1)) (fun c => place (fun j => -v (.unknown j)) d (c + 1)) fun c hc => by
      show -v (.unknown c) = -(((List.range n).map .unknown).map v).getD c 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range (hn ▸ hc)]; rfl
    have this : 1 * v f.1 + (-f.2.2 * d + view (fun c => level v d ((List.range n).map .unknown) (c + 1)) f.2.1 0) = 0 := this
    show v f.1 = f.2.2 * d + view (fun c => place (fun j => -v (.unknown j)) d (c + 1)) f.2.1 0
    rw [e]; rw [Int.neg_mul] at this; omega

theorem Fit.pivot (f : Fit n gs st t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : Fit n gs st (t.pivot p q) :=
  ⟨f.real.pivot hp ha (f.plain p hp), f.plain.pivot f.real hp ha, f.same.pivot f.real.good f.real.clean hp ha,
    fun v h a => f.back v h (a.back f.real.good f.same hp ha)⟩

/-- **The smallest ratio keeps the constants at 0 or more.** -/
theorem Low.pivot (l : Low t) (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : 0 < p.entries.getD q 0)
    (least : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0) : Low (t.pivot p q) := by
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  have sign : (if p.entries.getD q 0 < 0 then (-1 : Int) else 1) = 1 := ite_eq_right (Int.not_lt.mpr (Int.le_of_lt ha))
  by_cases c : u.owner = p.owner
  · dsimp only; rw [ite_eq_left c, sign, Int.one_mul]; exact l p hp
  · dsimp only; rw [ite_eq_right c, sign, Int.one_mul]
    refine Int.ediv_nonneg ?_ (Int.le_of_lt g.pos)
    have h1 := l p hp
    have h2 := l u hu
    rcases Int.lt_or_le 0 (u.entries.getD q 0) with b | b
    · have := least u hu b
      rw [Int.mul_comm (u.entries.getD q 0)]; omega
    · have h3 := Int.mul_nonneg h2 (Int.le_of_lt ha)
      have h4 := Int.mul_nonneg (Int.neg_nonneg_of_nonpos b) h1
      rw [Int.neg_mul] at h4; omega

/-! ## To the first corner -/

/-- A corner is reached only where no constant is negative. -/
theorem settle_low : ∀ (fuel : Nat) {t u : Tab} {k : Nat}, t.settle fuel = (.reached u, k) → Low u := by
  have key : ∀ {t : Tab} {f : Option Eqn → Eqn → Option Eqn}, (∀ b r, f b r = none → b = none ∧ 0 ≤ r.const) → t.eqns.foldl f none = none → Low t := by
    intro t f hf
    have : ∀ (es : List Eqn) (b : Option Eqn), es.foldl f b = none → b = none ∧ ∀ r ∈ es, 0 ≤ r.const := by
      intro es
      induction es with
      | nil => exact fun b h => ⟨h, nofun⟩
      | cons r es ih =>
        intro b h
        obtain ⟨h1, h2⟩ := ih _ h
        obtain ⟨h3, h4⟩ := hf b r h1
        exact ⟨h3, fun x hx => by cases hx with | head => exact h4 | tail _ hx => exact h2 x hx⟩
    exact fun h => (this _ _ h).2
  have none_of : ∀ (b : Option Eqn) (r : Eqn), (if 0 ≤ r.const then b else match b with
      | some b' => if Src.before r.owner b'.owner then some r else some b'
      | none => some r) = none → b = none ∧ 0 ≤ r.const := by
    intro b r h
    split at h
    · next c => exact ⟨h, c⟩
    · split at h
      · split at h <;> cases h
      · cases h
  intro fuel
  induction fuel with
  | zero =>
    intro t u k e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact key (fun b r h => none_of b r (by cases b <;> exact h)) e1
    | some r => dsimp only; cases t.enters r (· < 0) with
      | none => intro e; cases e
      | some q => intro e; cases e
  | succ fuel ih =>
    intro t u k e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e; exact key (fun b r h => none_of b r (by cases b <;> exact h)) e1
    | some r => dsimp only; cases t.enters r (· < 0) with
      | none => intro e; cases e
      | some q => intro e; exact ih e

/-- **The first corner of a round.** -/
theorem Fit.settle (h : Told n gs st) {fuel k : Nat} {u : Tab} (e : (M30Bound.start n st.facts).settle fuel = (.reached u, k)) : Fit n gs st u ∧ Low u :=
  ⟨M97Rounds.settle_keeps (fun _ _ _ f hp ha => f.pivot hp ha) fuel (.start h) e, settle_low fuel e⟩

/-! ## From corner to corner -/

/-- What a pivot of `Tab.bound` may be used to know: also that its ratio is the smallest. -/
def Kept (j : Nat) (P : Tab → Prop) : Prop := ∀ (t : Tab) (p : Eqn) (q : Nat), P t → p ∈ t.eqns → 0 < p.entries.getD q 0 →
  (∀ r, t.eqns.find? (·.owner == .unknown j) = some r → r.entries.getD q 0 < 0) →
  (∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0) → P (t.pivot p q)

/-- The equation that leaves has the smallest ratio. -/
theorem leaves_least {q : Nat} {f : Option Eqn → Eqn → Option Eqn} (h0 : ∀ b r, r.entries.getD q 0 ≤ 0 → f b r = b)
    (h1 : ∀ r, 0 < r.entries.getD q 0 → f none r = some r)
    (h2 : ∀ b r, 0 < r.entries.getD q 0 → (f (some b) r = some r ∧ r.const * b.entries.getD q 0 ≤ b.const * r.entries.getD q 0) ∨
      (f (some b) r = some b ∧ b.const * r.entries.getD q 0 ≤ r.const * b.entries.getD q 0)) {p : Eqn} {es : List Eqn} (h : es.foldl f none = some p) :
    p ∈ es ∧ 0 < p.entries.getD q 0 ∧ ∀ r ∈ es, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0 := by
  let Q : List Eqn → Option Eqn → Prop := fun seen o => match o with
    | none => ∀ r ∈ seen, r.entries.getD q 0 ≤ 0
    | some b => b ∈ seen ∧ 0 < b.entries.getD q 0 ∧ ∀ r ∈ seen, 0 < r.entries.getD q 0 → b.const * r.entries.getD q 0 ≤ r.const * b.entries.getD q 0
  have key : ∀ (es seen : List Eqn) (o : Option Eqn), Q seen o → Q (seen ++ es) (es.foldl f o) := by
    intro es
    induction es with
    | nil => intro seen o h; rw [List.append_nil]; exact h
    | cons r es ih =>
      intro seen o h
      rw [List.foldl_cons, show seen ++ r :: es = (seen ++ [r]) ++ es by rw [List.append_assoc]; rfl]
      refine ih _ _ ?_
      have grow : ∀ x ∈ seen ++ [r], x ∈ seen ∨ x = r := fun x hx => (List.mem_append.mp hx).imp_right List.mem_singleton.mp
      rcases Int.lt_or_le 0 (r.entries.getD q 0) with c | c
      · cases o with
        | none =>
          rw [h1 r c]
          refine ⟨List.mem_append_right _ (.head _), c, fun x hx hx' => ?_⟩
          rcases grow x hx with hx | rfl
          · exact absurd (h x hx) (Int.not_le.mpr hx')
          · exact Int.le_refl _
        | some b =>
          obtain ⟨m, pos, least⟩ := h
          rcases h2 b r c with ⟨e, le⟩ | ⟨e, le⟩ <;> rw [e]
          · refine ⟨List.mem_append_right _ (.head _), c, fun x hx hx' => ?_⟩
            rcases grow x hx with hx | rfl
            · have l1 := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt hx')
              have l2 := Int.mul_le_mul_of_nonneg_right (least x hx hx') (Int.le_of_lt c)
              refine Int.le_of_mul_le_mul_right (a := b.entries.getD q 0) ?_ pos
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at l1 l2 ⊢
              omega
            · exact Int.le_refl _
          · refine ⟨List.mem_append_left _ m, pos, fun x hx hx' => ?_⟩
            rcases grow x hx with hx | rfl
            · exact least x hx hx'
            · exact le
      · rw [h0 o r c]
        cases o with
        | none =>
          intro x hx
          rcases grow x hx with hx | rfl
          · exact h x hx
          · exact c
        | some b =>
          obtain ⟨m, pos, least⟩ := h
          refine ⟨List.mem_append_left _ m, pos, fun x hx hx' => ?_⟩
          rcases grow x hx with hx | rfl
          · exact least x hx hx'
          · exact absurd c (Int.not_le.mpr hx')
  have := key es [] none nofun
  rw [h, List.nil_append] at this
  exact this

theorem bound_keeps {j : Nat} {P : Tab → Prop} (step : Kept j P) : ∀ (fuel : Nat) {t : Tab}, P t → M97Rounds.Ends j P (t.bound j fuel).1 := by
  have found : ∀ {t : Tab} {r : Eqn}, t.eqns.find? (·.owner == .unknown j) = some r → r ∈ t.eqns ∧ r.owner = .unknown j := fun {t r} e =>
    ⟨List.mem_of_find?_eq_some e, beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)⟩
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    unfold Tab.bound
    dsimp only
    generalize e : t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => first | exact ⟨h, found e⟩ | exact h
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact h
        | some p => trivial
  | succ fuel ih =>
    intro t h
    unfold Tab.bound
    dsimp only
    generalize e : t.eqns.find? _ = owned
    have sign : ∀ {q : Nat}, (match owned with | some r => t.enters r (· < 0) | none => t.columns.findIdx? (· == Src.unknown j)) = some q →
        ∀ r, t.eqns.find? (·.owner == .unknown j) = some r → r.entries.getD q 0 < 0 := by
      intro q hq r hr
      rw [e] at hr
      cases hr
      exact of_decide_eq_true (M57Bits.enters_ok hq)
    revert sign
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      intro sign
      cases enters with
      | none => first | exact ⟨h, found e⟩ | exact h
      | some q =>
        dsimp only
        generalize e1 : t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact h
        | some p =>
          obtain ⟨hp, pos, least⟩ := leaves_least (q := q) (fun b r c => ite_eq_left c) (fun r c => ite_eq_right (Int.not_le.mpr c)) (fun b r c => by
            rw [ite_eq_right (Int.not_le.mpr c)]
            dsimp only
            split
            · next d =>
              refine .inl ⟨rfl, ?_⟩
              rcases Bool.or_eq_true_iff.mp d with d | d
              · exact Int.le_of_lt (of_decide_eq_true d)
              · exact Int.le_of_eq (beq_iff_eq.mp (Bool.and_eq_true_iff.mp d).1)
            · next d => exact .inr ⟨rfl, Int.not_lt.mp fun l => d (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true l)))⟩) e1
          exact ih (step t p q h hp pos (sign rfl) least)

theorem fit_kept (j : Nat) : Kept j fun t => Fit n gs st t ∧ Low t := fun _ _ _ ⟨f, l⟩ hp pos _ least =>
  ⟨f.pivot hp (Int.ne_of_gt pos), l.pivot f.real.good hp pos least⟩

/-- **The bound of an unknown** ends at such a corner again. -/
theorem Fit.bound (f : Fit n gs st t) (l : Low t) (j fuel : Nat) : M97Rounds.Ends j (fun t => Fit n gs st t ∧ Low t) (t.bound j fuel).1 :=
  bound_keeps (fit_kept j) fuel ⟨f, l⟩

/-! ## The bound of a sum -/

/-- The table without the row of the sum. -/
def Tab.known (n : Nat) (t : Tab) : Tab := { t with eqns := t.eqns.filter (·.owner != .unknown n) }

theorem known_mem {r : Eqn} : r ∈ (Tab.known n t).eqns ↔ r ∈ t.eqns ∧ r.owner ≠ .unknown n :=
  List.mem_filter.trans (and_congr_right fun _ => bne_iff_ne)

/-- **A pivot in a table with a sum's row is the same pivot without that row**, if the row isn't the pivot's own. -/
theorem known_pivot {p : Eqn} {q : Nat} (hp : p.owner ≠ .unknown n) (hc : t.columns.getD q p.owner ≠ .unknown n) : Tab.known n (t.pivot p q) = (Tab.known n t).pivot p q := by
  unfold Tab.known Tab.pivot
  dsimp only
  refine congrArg (Tab.mk _ _) ?_
  rw [List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun r _ => ?_)
  show (Eqn.owner (if r.owner = p.owner then _ else _) != _) = _
  by_cases c : r.owner = p.owner
  · rw [ite_eq_left c, c, bne_iff_ne.mpr hp]; exact bne_iff_ne.mpr hc
  · rw [ite_eq_right c]

/-- **The bound of a sum** ends at such a corner too, once its row is left out. -/
theorem Fit.sum (f : Fit n gs st t) (l : Low t) (dir : M41Pair.Direction) (hd : ∀ cj ∈ dir, cj.2 < n) (fuel : Nat) :
    M97Rounds.Ends n (fun u => Fit n gs st (Tab.known n u) ∧ Low (Tab.known n u)) (({ t with eqns := t.eqns ++ [M41Pair.objective n t dir] } : Tab).bound n fuel).1 := by
  obtain ⟨w, _, _, hr⟩ := f.real.objective f.plain dir hd
  have ho := M97Rounds.objective_owner n t dir
  have e0 : Tab.known n { t with eqns := t.eqns ++ [M41Pair.objective n t dir] } = t := by
    unfold Tab.known
    dsimp only
    rw [List.filter_append, List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (f.plain r hr), List.filter_cons_of_neg (by rw [ho, bne_self_eq_false]; exact Bool.false_ne_true),
      List.filter_nil, List.append_nil]
  have a := bound_keeps (j := n) (P := fun t => (Real n gs st (aim n (meaning n gs st) w) t ∧ ∃ r ∈ t.eqns, r.owner = .unknown n) ∧ Fit n gs st (Tab.known n t) ∧ Low (Tab.known n t))
    (fun t p q ⟨⟨a, r, hr, ho⟩, f, l⟩ hp pos neg least => by
      have ne : p.owner ≠ .unknown n := fun e => by
        cases f : t.eqns.find? (·.owner == .unknown n) with
        | none => exact absurd (beq_iff_eq.mpr ho) (List.find?_eq_none.mp f r hr)
        | some r' =>
          have := neg r' f
          have hr' := List.mem_of_find?_eq_some f
          have ho' : r'.owner = .unknown n := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown n) f)
          have same := congrArg (fun z : List Int => z.getD (q + 1) 0) (a.lone p hp r' hr' e ho')
          have same : p.entries.getD q 0 = r'.entries.getD q 0 := same
          omega
      have hc : t.columns.getD q p.owner ≠ .unknown n := fun e => by
        have hq := column_lt a.good hp (Int.ne_of_gt pos)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at e
        have := a.columns _ (List.getElem_mem hq)
        rw [show t.columns[q] = .unknown n from e] at this
        exact this.place
      have hp' : p ∈ (Tab.known n t).eqns := known_mem.mpr ⟨hp, ne⟩
      refine ⟨⟨a.pivot hp (Int.ne_of_gt pos) ne, _, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩, ?_⟩
      · rw [ite_eq_right fun e => ne (e.symm.trans ho)]; exact ho
      · rw [known_pivot ne hc]
        exact ⟨f.pivot hp' (Int.ne_of_gt pos), l.pivot f.real.good hp' pos fun r hr => least r (known_mem.mp hr).1⟩) fuel
    ⟨⟨hr, _, List.mem_append_right _ (.head _), ho⟩, by rw [e0]; exact ⟨f, l⟩⟩
  revert a
  generalize Tab.bound n fuel _ = b
  obtain ⟨b, k⟩ := b
  cases b with
  | spent => exact fun _ => trivial
  | unbounded u => exact fun a => a.2
  | bounded u r => exact fun a => ⟨a.1.2, a.2⟩

/-! ## What holds at a corner -/

/-- The numbers of the names at a table's corner: the columns are 0, and an owner is what its constant says. -/
def value (t : Tab) (s : Src) : Int := match t.eqns.find? (·.owner == s) with
  | some r => -r.const
  | none => 0

theorem value_owner (hs : Same t) {r : Eqn} (hr : r ∈ t.eqns) : value t r.owner = -r.const := by
  unfold value
  cases e : t.eqns.find? (·.owner == r.owner) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp e r hr)
  | some u =>
    have ho : u.owner = r.owner := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == r.owner) e)
    have := congrArg (fun z : List Int => z.getD 0 0) (hs u (List.mem_of_find?_eq_some e) r hr ho)
    exact congrArg (- ·) (this : u.const = r.const)

theorem value_column (c : Clean t) {s : Src} (hs : s ∈ t.columns) : value t s = 0 := by
  unfold value
  cases e : t.eqns.find? (·.owner == s) with
  | none => rfl
  | some u =>
    have ho : u.owner = s := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == s) e)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
    have := c.own u (List.mem_of_find?_eq_some e) i (by rw [ho]; exact hi) 0
    have : u.const = 0 := this.trans (ite_eq_right (Nat.succ_ne_zero i).symm)
    show -u.const = 0
    omega

/-- **The corner satisfies the table.** -/
theorem corner_at (c : Clean t) (hs : Same t) : At (value t) t.den t := by
  intro r hr
  have hz : view (fun k => level (value t) t.den t.columns (k + 1)) r.entries 0 = 0 := by
    have : ∀ (xs : List Int) (C : Nat → Vec), (∀ k, C k 0 = 0) → view C xs 0 = 0 := by
      intro xs
      induction xs with
      | nil => exact fun _ _ => rfl
      | cons x xs ih => intro C h; show x * C 0 0 + view (fun k => C (k + 1)) xs 0 = 0; rw [h 0, ih _ fun k => h (k + 1), Int.mul_zero]; rfl
    refine this _ _ fun k => ?_
    show (t.columns.map (value t)).getD k 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e : t.columns[k]? with
    | none => rfl
    | some s => exact value_column c (List.mem_of_getElem? e)
  show t.den * value t r.owner + (r.const * t.den + view (fun k => level (value t) t.den t.columns (k + 1)) r.entries 0) = 0
  rw [hz, value_owner hs hr, Int.mul_neg, Int.mul_comm]; omega

/-- **At a corner without a negative constant every fact of the round holds, in fractions**: with the unknown `j` at `-value t (.unknown j) / t.den`, which is 0 or more. -/
theorem Fit.facts (f : Fit n gs st t) (l : Low t) : (∀ s, value t s ≤ 0) ∧ ∀ x ∈ st.facts, side (fun j => -value t (.unknown j)) t.den x.2 ≤ 0 := by
  have low : ∀ s, value t s ≤ 0 := fun s => by
    unfold value
    split
    · next r e => have := l r (List.mem_of_find?_eq_some e); omega
    · exact Int.le_refl 0
  exact ⟨low, fun x hx => f.back _ _ (corner_at f.real.clean f.same) x hx ▸ low x.1⟩

theorem mapM_some {f : Nat → Option Nat} : ∀ {l y : List Nat}, l.mapM f = some y → y.length = l.length ∧ ∀ i j, l[i]? = some j → f j = some (y.getD i 0)
  | [], y, e => by cases e; exact ⟨rfl, fun _ _ h => by rw [List.getElem?_nil] at h; cases h⟩
  | a :: l, y, e => by
    rw [List.mapM_cons] at e
    cases e1 : f a with
    | none => rw [e1] at e; cases e
    | some b =>
      cases e2 : l.mapM f with
      | none => rw [e1, e2] at e; cases e
      | some bs =>
        rw [e1, e2] at e
        cases e
        obtain ⟨h1, h2⟩ := mapM_some e2
        refine ⟨congrArg (· + 1) h1, fun i j h => ?_⟩
        cases i with
        | zero => cases h; exact e1
        | succ i => exact h2 i j h

/-- A whole corner's numbers, with the denominator. -/
theorem corner_value (l : Low t) (g : Good t) {y : List Nat} (e : t.corner n = some y) : y.length = n ∧ ∀ j, j < n → t.den * (y.getD j 0 : Nat) = -value t (.unknown j) := by
  obtain ⟨h1, h2⟩ := mapM_some e
  refine ⟨h1.trans List.length_range, fun j hj => ?_⟩
  have := h2 j j (List.getElem?_range hj)
  unfold value
  revert this
  cases e : t.eqns.find? (·.owner == .unknown j) with
  | none => intro h; rw [← Option.some.inj h]; show t.den * 0 = -0; rw [Int.mul_zero]; rfl
  | some r =>
    dsimp only
    intro h
    split at h
    · next c =>
      have pos := l r (List.mem_of_find?_eq_some e)
      rw [← Option.some.inj h, Int.toNat_of_nonneg (Int.ediv_nonneg pos (Int.le_of_lt g.pos)), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero c), Int.neg_neg]
    · cases h

theorem side_dot (d : Int) (y : List Nat) (Y : Nat → Int) : ∀ (cs : List Int) (i : Nat), cs.length + i = y.length → (∀ j, j < y.length → d * (y.getD j 0 : Nat) = Y j) →
    view (fun c _ => Y (c + i)) cs 0 = d * dot cs (y.drop i)
  | [], i, _, _ => by show 0 = d * dot [] _; rw [show dot [] (y.drop i) = 0 by unfold dot; rfl, Int.mul_zero]
  | c :: cs, i, hl, h => by
    have hi : i < y.length := by rw [List.length_cons] at hl; omega
    have ih := side_dot d y Y cs (i + 1) (by rw [List.length_cons] at hl; omega) h
    have e : (fun (c : Nat) (_ : Nat) => Y (c + 1 + i)) = fun c _ => Y (c + (i + 1)) := funext fun c => funext fun _ => congrArg Y (by omega)
    have := h i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    have this : d * (y[i] : Nat) = Y i := this
    rw [List.drop_eq_getElem_cons hi]
    show c * Y (0 + i) + view (fun (c : Nat) (_ : Nat) => Y (c + 1 + i)) cs 0 = d * (c * (y[i] : Nat) + dot cs (y.drop (i + 1)))
    rw [e, ih, Nat.zero_add, ← this, Int.mul_add, Int.mul_left_comm d c]

/-- **A whole corner satisfies every fact of the round.** -/
theorem Fit.point (f : Fit n gs st t) (l : Low t) (told : Told n gs st) {y : List Nat} (e : t.corner n = some y) : y.length = n ∧ ∀ x ∈ st.facts, dot x.2.1 y + x.2.2 ≤ 0 := by
  obtain ⟨h1, h2⟩ := corner_value l f.real.good e
  refine ⟨h1, fun x hx => ?_⟩
  have h3 := (f.facts l).2 x hx
  have h4 := side_dot t.den y (fun j => -value t (.unknown j)) x.2.1 0 ((told.even.facts x hx).trans h1.symm) fun j hj => h2 j (h1 ▸ hj)
  have h3 : x.2.2 * t.den + view (fun c _ => -value t (.unknown (c + 0))) x.2.1 0 ≤ 0 := h3
  rw [h4, List.drop_zero, Int.mul_comm x.2.2, ← Int.mul_add] at h3
  exact Int.not_lt.mp fun c => by
    have := Int.mul_pos f.real.good.pos (by omega : 0 < dot x.2.1 y + x.2.2)
    rw [Int.mul_add] at this h3; omega

/-! ## Contradictions -/

/-- **No fractions of 0 or more satisfy these rows.** This is about the rows alone, not about a search. -/
def Against (rows : List Row) : Prop := ∀ (Y : Nat → Int) (h : Int), 0 < h → (∀ j, 0 ≤ Y j) → ¬ ∀ r ∈ rows, side Y h r ≤ 0

/-- **Then no round that has them among its facts reaches a corner.** -/
theorem no_corner (told : Told n gs st) (a : Against (st.facts.map (·.2))) {fuel k : Nat} {u : Tab} : (M30Bound.start n st.facts).settle fuel ≠ (.reached u, k) := by
  intro e
  obtain ⟨f, l⟩ := Fit.settle told e
  obtain ⟨h1, h2⟩ := f.facts l
  refine a (fun j => -value u (.unknown j)) _ f.real.good.pos (fun j => by have := h1 (.unknown j); omega) fun r hr => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact h2 x hx

end Cleap.Bridge.M162Corner
