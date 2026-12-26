import Cleap.Bridge.M70Before

/-!
# Cleap.Bridge.M88Plan: a contradiction carried back through a chain, line by line (step M88, an experiment)

doc/TASK-LEAN-AFTER-811.md M88; doc/reports/REPORT-M88.md. Step M70 proves that a derivation for the last rows of a chain gives one for the original rows. **Here is a
program that writes it.** No rule and no table reads this module.

* `Recipe`: how a row after a link comes from at most two rows before it. `made`: the recipes of a link, in the order of its rows, and `made_gives`: they are right.
* `plan`: from the end of the chain to its start, which rows are needed, and their recipes. With `share` each row of a link is planned once, however often it is used. Without
  it there is a copy for each use.
* `write`: the plan as lines about the original rows. A hidden unknown gets the coefficient 0 in them.
* `translate`: the plan, and then the lines of the derivation itself. **`translate_check`: step M23's check accepts the result for the original rows.**
-/

namespace Cleap.Bridge.M88Plan

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M29Range (without Parts map_ok consOf)
open Cleap.Bridge.M36Even (Need splitBy even join needs)
open Cleap.Bridge.M44Scale (common common_pos dvd_common factor scaled scaleRow scale Left takeOutAny takeOutAny_ok)
open Cleap.Bridge.M53Mixed (Chain rowsOnly rowsOnly_some)
open Cleap.Bridge.M70Before

/-! ## One link -/

/-- **How a row after a link comes from the rows before it.** These are counted from 0. `d` is the link's magnitude. -/
inductive Recipe where
  /-- The row doesn't name the unknown, and stays. -/
  | keep (k : Nat)
  /-- An upper bound for the unknown alone: `f` times the row and `d` times `0 ≤ t`. -/
  | raise (k f : Nat)
  /-- A bound of each kind, each times its number. -/
  | both (a fa b fb : Nat)
  /-- The row `a` is divided by `e` first, which gives `quotient`. Then `d` times that and `fb` times the row `b`. -/
  | meet (a e : Nat) (quotient : Row) (b fb : Nat)
  deriving DecidableEq, Repr

/-- The rows that it uses. **There are at most two.** -/
def Recipe.uses : Recipe → List Nat
  | .keep k => [k]
  | .raise k _ => [k]
  | .both a _ b _ => [a, b]
  | .meet a _ _ b _ => [a, b]

variable {n d i : Nat} {rows : List Row}

/-- **What a recipe says**: the row `s` about the others, with 0 for the unknown at `i`, is this combination of rows with `n + 1` unknowns. -/
def Recipe.Gives (n d i : Nat) (rows : List Row) (s : Row) : Recipe → Prop
  | .keep k => rows[k]? = some (putRow i s)
  | .raise k f => ∃ r, rows[k]? = some r ∧ plus d (unit (n + 1) i (-1), 0) (scale f r) = putRow i s
  | .both a fa b fb => ∃ ra rb, rows[a]? = some ra ∧ rows[b]? = some rb ∧ plus fa ra (scale fb rb) = putRow i s
  | .meet a e q b fb => ∃ ra rb, rows[a]? = some ra ∧ rows[b]? = some rb ∧ e ≠ 0 ∧ (∀ c ∈ ra.1, c % (e : Int) = 0) ∧ q = divide e ra ∧
      plus d q (scale fb rb) = putRow i s

/-- A row with its magnitude, without the unknown: what step M44's parts have. -/
def cut (d i : Nat) (r : Row) : Row := (without i (scaleRow d i r).1, (scaleRow d i r).2)

/-- A row and its number. -/
abbrev Entry : Type := Row × Nat

def coef (i : Nat) (x : Entry) : Int := cAt x.1.1 i

/-- The bound `x`, whose other coefficients are multiples of the magnitude, and a bound `y` of the other kind. Where the constant is a multiple as well there is
nothing to tighten. -/
def tighten (d i : Nat) (x y : Entry) : Recipe :=
  if x.1.2 % ((coef i x).natAbs : Int) = 0 then .both x.2 (factor d (coef i x)) y.2 (factor d (coef i y))
  else .meet x.2 (coef i x).natAbs (divide (coef i x).natAbs x.1) y.2 (factor d (coef i y))

/-- A lower and an upper bound. The choice is the one of step M36's `join`. -/
def joined (d i : Nat) (x y : Entry) : Recipe × Need :=
  (if even d (cut d i x.1) then tighten d i x y else tighten d i y x, join d (cut d i x.1) (cut d i y.1))

/-- **The recipes of a link**, each with what step M44 leaves for it, in the same order. -/
def made (d i : Nat) (rows : List Row) : List (Recipe × Need) :=
  let xs := rows.zipIdx
  let ups := xs.filter fun x => decide (0 < coef i x)
  (xs.filter fun x => decide (coef i x = 0)).map (fun x => (.keep x.2, .row (cut d i x.1))) ++ ups.map (fun x => (.raise x.2 (factor d (coef i x)), .row (cut d i x.1))) ++
    (xs.filter fun x => decide (coef i x < 0)).flatMap fun x => ups.map (joined d i x)

/-! ## The recipes are right -/

theorem scaleRow_at (r : Row) : cAt (scaleRow d i r).1 i = factor d (cAt r.1 i) * cAt r.1 i := M44Scale.cAt_scale ..

/-- The magnitude has the sign of the coefficient. -/
theorem scaled_sign (hd : 0 < d) {r : Row} (h : cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d) :
    (cAt r.1 i = 0 → cAt (scaleRow d i r).1 i = 0) ∧ (cAt r.1 i < 0 → cAt (scaleRow d i r).1 i = -d) ∧ (0 < cAt r.1 i → cAt (scaleRow d i r).1 i = d) := by
  rw [scaleRow_at]
  have hf := M44Scale.factor_pos hd h
  have hm := M44Scale.factor_mul h
  generalize (factor d (cAt r.1 i)) = f at hf hm ⊢
  generalize cAt r.1 i = c at hm ⊢
  have hf' : (0 : Int) < f := Int.ofNat_lt.mpr hf
  refine ⟨fun h0 => by rw [h0, Int.mul_zero], fun h0 => ?_, fun h0 => ?_⟩
  · have := Int.mul_neg_of_pos_of_neg hf' h0
    omega
  · have := Int.mul_pos hf' h0
    omega

/-- Step M36's three parts, as the rows of each sign. -/
theorem split_entries (hd : 0 < d) : ∀ {rows : List Row} {j k : Nat} {p : Parts}, (∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ d) →
    splitBy d i j (scaled d i rows) = .ok p →
    p.free = ((rows.zipIdx k).filter fun x => decide (coef i x = 0)).map (fun x => cut d i x.1) ∧
    p.lowers = ((rows.zipIdx k).filter fun x => decide (coef i x < 0)).map (fun x => cut d i x.1) ∧
    p.uppers = ((rows.zipIdx k).filter fun x => decide (0 < coef i x)).map (fun x => cut d i x.1)
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | r :: rows, j, k, p, hn, h => by
    obtain ⟨s0, s1, s2⟩ := scaled_sign hd (hn r (.head _))
    have ih := fun {q : Parts} (hq : splitBy d i (j + 1) (scaled d i rows) = .ok q) => split_entries hd (k := k + 1) (fun r hr => hn r (.tail _ hr)) hq
    have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
    unfold scaled at h
    rw [List.map_cons] at h
    unfold splitBy at h
    dsimp only at h
    rw [List.zipIdx_cons]
    have c0 : coef i (r, k) = cAt r.1 i := rfl
    rcases Int.lt_trichotomy (cAt r.1 i) 0 with hc | hc | hc
    · rw [s1 hc, ite_eq_right (by omega), ite_eq_left rfl] at h
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨h1, h2, h3⟩ := ih hq
      rw [List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega), List.filter_cons_of_pos (by rw [c0]; exact decide_eq_true hc),
        List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega)]
      exact ⟨h1, congrArg (cut d i r :: ·) h2, h3⟩
    · rw [s0 hc, ite_eq_left rfl] at h
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨h1, h2, h3⟩ := ih hq
      rw [List.filter_cons_of_pos (by rw [c0]; exact decide_eq_true hc), List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega)]
      exact ⟨congrArg (cut d i r :: ·) h1, h2, h3⟩
    · rw [s2 hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at h
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨h1, h2, h3⟩ := ih hq
      rw [List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega), List.filter_cons_of_neg (by rw [c0]; simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_pos (by rw [c0]; exact decide_eq_true hc)]
      exact ⟨h1, h2, congrArg (cut d i r :: ·) h3⟩

/-- **The recipes are in the order of the rows.** -/
theorem made_needs {n : Nat} {l : Left} (h : takeOutAny n i rows = .ok l) : (made l.magnitude i rows).map (·.2) = l.needs := by
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  rw [← hd] at hs
  obtain ⟨h1, h2, h3⟩ := split_entries (k := 0) (hd ▸ common_pos i rows) (hd ▸ dvd_common) hs
  unfold Left.needs needs
  rw [h1, h2, h3]
  unfold made
  dsimp only
  rw [List.map_append, List.map_append, List.map_append (f := Need.row), List.map_map, List.map_map, List.map_map, List.map_map, List.map_flatMap, List.flatMap_map]
  refine congrArg _ (congrArg (List.flatMap · _) (funext fun x => ?_))
  rw [List.map_map, List.map_map]; rfl

theorem lin2_eq (m : Int) : ∀ {xs ys : List Int}, xs.length = ys.length → lin2 m xs 1 ys = M29Range.plus (xs.map (m * ·)) ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by show (m * x + 1 * y) :: lin2 m xs 1 ys = (m * x + y) :: _; rw [lin2_eq m (Nat.succ.inj h), Int.one_mul]

theorem scaleRow_length (r : Row) : (scaleRow d i r).1.length = r.1.length := List.length_map _

/-- A scaled row, with its coefficient apart. -/
theorem scaleRow_put {r : Row} (hi : i < r.1.length) : (scaleRow d i r).1 = put i (cAt (scaleRow d i r).1 i) (cut d i r).1 :=
  (put_without (by unfold scaleRow scale; rw [List.length_map]; exact hi)).symm

theorem factor_split {c : Int} (h : c.natAbs ∣ d) (h0 : c ≠ 0) : d = factor d c * c.natAbs := by
  unfold factor
  rw [ite_eq_right h0, Nat.div_mul_cancel h]

/-- **Two bounds of different kinds**, the first with multiples of `d` for the others. -/
theorem tighten_gives (hd : 0 < d) {x y : Entry} (hx : rows[x.2]? = some x.1) (hy : rows[y.2]? = some y.1) (ix : i < x.1.1.length) (hl : x.1.1.length = y.1.1.length)
    (h0 : coef i x ≠ 0) (hdv : (coef i x).natAbs ∣ d) (hs : cAt (scaleRow d i x.1).1 i + cAt (scaleRow d i y.1).1 i = 0) (he : even d (cut d i x.1) = true) :
    (tighten d i x y).Gives n d i rows (M29Range.plus (cut d i x.1).1 (cut d i y.1).1, d * M36Even.ceil d (cut d i x.1).2 + (cut d i y.1).2) := by
  have hf := factor_split hdv h0
  have hfp : (0 : Int) < factor d (coef i x) := Int.ofNat_lt.mpr (M44Scale.factor_pos hd fun _ => hdv)
  have he0 : (coef i x).natAbs ≠ 0 := fun h => h0 (Int.natAbs_eq_zero.mp h)
  -- the coefficients of the sum
  have hc : M29Range.plus (scaleRow d i x.1).1 (scaleRow d i y.1).1 = put i 0 (M29Range.plus (cut d i x.1).1 (cut d i y.1).1) := by
    have e : ∀ {xs ys : List Int}, xs.length = ys.length → M29Range.plus xs ys = lin2 1 xs 1 ys := fun hl => by
      rw [lin2_eq _ hl]; congr 1; exact ((List.map_congr_left fun c _ => Int.one_mul c).trans (List.map_id _)).symm
    have len : ∀ r : Row, i < r.1.length → (cut d i r).1.length + 1 = r.1.length := fun r hr => by
      have := congrArg List.length (scaleRow_put (d := d) hr)
      rw [put_length] at this
      rw [← this]; unfold scaleRow scale; exact List.length_map _
    have hcut : (cut d i x.1).1.length = (cut d i y.1).1.length := by have := len _ ix; have := len y.1 (hl ▸ ix); omega
    rw [e (by rw [scaleRow_length, scaleRow_length]; exact hl)]
    conv => lhs; rw [scaleRow_put ix, scaleRow_put (r := y.1) (hl ▸ ix)]
    rw [lin2_put _ _ _ _ i hcut, Int.one_mul, Int.one_mul, hs, ← e hcut]
  have fe : (d : Int) = factor d (coef i x) * (coef i x).natAbs := by exact_mod_cast hf
  unfold tighten
  split
  · rename_i hk
    refine ⟨x.1, y.1, hx, hy, ?_⟩
    unfold plus putRow
    refine Prod.ext ((lin2_eq _ (by exact hl.trans (scaleRow_length y.1).symm)).trans hc) ?_
    show (factor d (coef i x) : Int) * x.1.2 + (scaleRow d i y.1).2 = d * M36Even.ceil d (factor d (coef i x) * x.1.2) + (scaleRow d i y.1).2
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hk
    have : (factor d (coef i x) : Int) * x.1.2 = d * q := by rw [hq, ← Int.mul_assoc, ← fe]
    have hd' : (d : Int) ≠ 0 := by omega
    rw [this]
    unfold M36Even.ceil
    rw [← Int.mul_neg, Int.mul_ediv_cancel_left _ hd', Int.neg_neg]
  · refine ⟨x.1, y.1, hx, hy, he0, ?_, rfl, ?_⟩
    · intro c hc
      rw [← put_without ix] at hc
      rcases mem_put hc with rfl | hc
      · exact Int.emod_eq_zero_of_dvd (Int.natAbs_dvd.mpr (Int.dvd_refl _))
      · have hm : (factor d (coef i x) : Int) * c ∈ (cut d i x.1).1 := by
          unfold cut scaleRow scale
          dsimp only
          rw [M35Chain.without_map]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
        have := beq_iff_eq.mp (List.all_eq_true.mp he _ hm)
        rw [fe] at this
        exact Int.emod_eq_zero_of_dvd (Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt hfp) (Int.dvd_of_emod_eq_zero this))
    · have hq : divide (coef i x).natAbs x.1 = divide d (scaleRow d i x.1) := by
        unfold divide scaleRow scale ceil Diff.ceilDiv
        rw [List.map_map]
        refine Prod.ext (List.map_congr_left fun c _ => ?_) ?_
        · show c / _ = (factor d (coef i x) * c) / (d : Int)
          conv => rhs; rw [fe]
          rw [Int.mul_ediv_mul_of_pos _ _ hfp]
        · show -(-x.1.2 / _) = -(-(factor d (coef i x) * x.1.2) / (d : Int))
          conv => rhs; rw [fe]
          rw [← Int.mul_neg, Int.mul_ediv_mul_of_pos _ _ hfp]
      rw [hq]
      unfold plus putRow
      refine Prod.ext ?_ rfl
      show lin2 d ((scaleRow d i x.1).1.map (· / (d : Int))) 1 (scaleRow d i y.1).1 = _
      rw [lin2_divided (by unfold scaleRow scale; rw [List.length_map, List.length_map]; exact hl), hc]
      intro c hc
      rw [scaleRow_put ix] at hc
      rcases mem_put hc with rfl | hc
      · rw [scaleRow_at, fe]
        exact Int.emod_eq_zero_of_dvd (Int.mul_dvd_mul_left _ (Int.natAbs_dvd.mpr (Int.dvd_refl _)))
      · exact beq_iff_eq.mp (List.all_eq_true.mp he _ hc)

/-- **Every recipe is right**, where what it is for is a row. -/
theorem made_gives (hn : ∀ r ∈ rows, r.1.length = n + 1) {l : Left} (h : takeOutAny (n + 1) i rows = .ok l) {rc : Recipe} {s : Row}
    (hm : (rc, Need.row s) ∈ made l.magnitude i rows) : rc.Gives n l.magnitude i rows s := by
  obtain ⟨hd, hi, -⟩ := takeOutAny_ok h
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  have hdv : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l.magnitude := hd ▸ dvd_common
  have entry : ∀ {x : Entry} {p : Entry → Bool}, x ∈ rows.zipIdx.filter p → rows[x.2]? = some x.1 ∧ x.1 ∈ rows ∧ p x = true := fun hx => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := List.mem_zipIdx_iff_getElem?.mp h1
    exact ⟨this, List.mem_of_getElem? this, h2⟩
  unfold made at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      cases e
      obtain ⟨h1, h2, h3⟩ := entry hx
      have h3 : cAt x.1.1 i = 0 := of_decide_eq_true h3
      show rows[x.2]? = some (putRow i (cut l.magnitude i x.1))
      rw [h1]
      unfold cut scaleRow factor putRow
      rw [ite_eq_left h3, M44Scale.scale_one, ← h3, put_without (hn _ h2 ▸ hi)]
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      cases e
      obtain ⟨h1, h2, h3⟩ := entry hx
      have h3 : 0 < cAt x.1.1 i := of_decide_eq_true h3
      refine ⟨x.1, h1, ?_⟩
      have ix : i < x.1.1.length := hn _ h2 ▸ hi
      have hc := (scaled_sign hp (hdv _ h2)).2.2 h3
      have e1 := scaleRow_put (d := l.magnitude) ix
      have hl : (cut l.magnitude i x.1).1.length = n := by
        have := congrArg List.length e1
        rw [put_length] at this
        have h4 : (scaleRow l.magnitude i x.1).1.length = n + 1 := (List.length_map _).trans (hn _ h2)
        omega
      show (lin2 l.magnitude (unit (n + 1) i (-1)) 1 (scaleRow l.magnitude i x.1).1, _) = putRow i (cut l.magnitude i x.1)
      rw [e1, hc, unit_self (-1) (Nat.le_of_lt_succ hi), lin2_put _ _ _ _ i (by rw [List.length_replicate]; exact hl.symm), lin2_zero_left _ hl,
        Int.mul_neg, Int.mul_one, Int.one_mul, Int.add_left_neg, Int.mul_zero, Int.zero_add]; rfl
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    obtain ⟨x1, x2, x3⟩ := entry hx
    obtain ⟨y1, y2, y3⟩ := entry hy
    have x3 : cAt x.1.1 i < 0 := of_decide_eq_true x3
    have y3 : 0 < cAt y.1.1 i := of_decide_eq_true y3
    have hxs := (scaled_sign hp (hdv _ x2)).2.1 x3
    have hys := (scaled_sign hp (hdv _ y2)).2.2 y3
    have hxl := hn _ x2
    have hyl := hn _ y2
    unfold joined at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    unfold join at e2
    split at e2
    · rename_i hev
      cases e2
      rw [ite_eq_left hev] at e1
      subst e1
      exact tighten_gives hp x1 y1 (hxl ▸ hi) (hxl.trans hyl.symm) (Int.ne_of_lt x3) (hdv _ x2 (Int.ne_of_lt x3)) (by omega) hev
    · rename_i hne
      split at e2
      · rename_i hev
        cases e2
        rw [ite_eq_right hne] at e1
        subst e1
        rw [plus_comm, Int.add_comm]
        exact tighten_gives hp y1 x1 (hyl ▸ hi) (hyl.trans hxl.symm) (Int.ne_of_gt y3) (hdv _ y2 (Int.ne_of_gt y3)) (by omega) hev
      · cases e2

/-! ## The plan -/

/-- A row that is needed after a link: its number, its recipe, and the row about the unknowns that are left. -/
structure Pick where
  index : Nat
  recipe : Recipe
  row : Row
  deriving DecidableEq, Repr

/-- What is needed of a link. `place` and `magnitude` are step M53's. -/
structure Link where
  place : Nat
  magnitude : Nat
  picks : List Pick
  deriving DecidableEq, Repr

/-- Each number once. -/
def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ distinct xs then distinct xs else x :: distinct xs

/-- With `share` a row is needed once, and otherwise as often as it is used. -/
def tidy (share : Bool) (ks : List Nat) : List Nat := if share then distinct ks else ks

def pick (rs : List (Recipe × Need)) (k : Nat) : Option Pick := match rs[k]? with
  | some (rc, .row s) => some ⟨k, rc, s⟩
  | _ => none

/-- **From the end to the start.** `ks` are the needed rows after the last link. With the links, the needed rows before the first one. -/
def plan (share : Bool) : {n m : Nat} → {rows out : List Row} → Chain n rows m out → List Nat → List Nat × List Link
  | _, _, _, _, .done, ks => (tidy share ks, [])
  | _, _, rows, _, .take i l _ _ rest, ks =>
    let (need, links) := plan share rest ks
    let picks := need.filterMap (pick (made l.magnitude i rows))
    (tidy share (picks.flatMap (·.recipe.uses)), ⟨i, l.magnitude, picks⟩ :: links)

/-! ## The lines -/

/-- The place of the unknown `j` before the unknown at `i` was taken out. -/
def skip (i j : Nat) : Nat := if j < i then j else j + 1

/-- Its original place. `ps` are the places that were taken out, the last one first. -/
def place : List Nat → Nat → Nat
  | [], j => j
  | i :: ps, j => place ps (skip i j)

/-- A row about the unknowns that are left, as one about the original ones. -/
def lift : List Nat → Row → Row
  | [], r => r
  | i :: ps, r => lift ps (putRow i r)

/-- Where the needed rows are, by their numbers. Before the first link they are the original ones. -/
abbrev Env : Type := List (Nat × Src)

def srcAt : Env → Nat → Src
  | [], k => .row k
  | (j, s) :: env, k => if j = k then s else srcAt env k

/-- **The lines for one row**, after those in `ls`. With them, where the row is. There are at most two. -/
def writeOne (ps : List Nat) (d i : Nat) (env : Env) (ls : List Line) (p : Pick) : List Line × Src := match p.recipe with
  | .keep k => (ls, srcAt env k)
  | .raise k f => (ls ++ [⟨.sum [(d, .unknown (place ps i)), (f, srcAt env k)], lift (i :: ps) p.row⟩], .line ls.length)
  | .both a fa b fb => (ls ++ [⟨.sum [(fa, srcAt env a), (fb, srcAt env b)], lift (i :: ps) p.row⟩], .line ls.length)
  | .meet a e q b fb =>
    let ls' := ls ++ [⟨.div e (srcAt env a), lift ps q⟩]
    (ls' ++ [⟨.sum [(d, .line ls.length), (fb, srcAt env b)], lift (i :: ps) p.row⟩], .line ls'.length)

def writeAll (ps : List Nat) (d i : Nat) (env : Env) : List Line → List Pick → List Line × Env
  | ls, [] => (ls, [])
  | ls, p :: picks =>
    let (ls', s) := writeOne ps d i env ls p
    let (ls'', env') := writeAll ps d i env ls' picks
    (ls'', (p.index, s) :: env')

/-- **From the start to the end**: all lines, where the needed rows after the last link are, and the places that were taken out. -/
def write : List Nat → Env → List Line → List Link → List Line × Env × List Nat
  | ps, env, ls, [] => (ls, env, ps)
  | ps, env, ls, l :: links =>
    let (ls', env') := writeAll ps l.magnitude l.place env ls l.picks
    write (l.place :: ps) env' ls' links

/-- A source of the last derivation, in the new one. `base` lines come before. -/
def move (ps : List Nat) (env : Env) (base : Nat) : Src → Src
  | .row k => srcAt env k
  | .line j => .line (base + j)
  | .unknown j => .unknown (place ps j)

def moveRule (f : Src → Src) : Rule → Rule
  | .sum parts => .sum (parts.map fun (m, s) => (m, f s))
  | .div d s => .div d (f s)

def rowOf : Src → List Nat
  | .row k => [k]
  | _ => []

def ruleRows : Rule → List Nat
  | .sum parts => parts.flatMap fun (_, s) => rowOf s
  | .div _ s => rowOf s

/-- The rows that a derivation names, as often as it does. -/
def named (D : Derivation) : List Nat := D.lines.flatMap (fun l => ruleRows l.how) ++ rowOf D.last

/-- **The derivation for the original rows**, from one for the last rows of the chain. -/
def translate (share : Bool) {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (D : Derivation) : Derivation :=
  let (ls, env, ps) := write [] [] [] (plan share c (named D)).2
  let f := move ps env ls.length
  ⟨ls ++ D.lines.map fun l => ⟨moveRule f l.how, lift ps l.says⟩, f D.last⟩

/-! ## Rows with the hidden unknowns put back -/

/-- `ps` leads from `m` unknowns back to `n`. -/
inductive Places (n : Nat) : List Nat → Nat → Prop where
  | nil : Places n [] n
  | cons {ps : List Nat} {m i : Nat} (h : Places n ps (m + 1)) (hi : i ≤ m) : Places n (i :: ps) m

theorem putRow_length {i m : Nat} {r : Row} (h : r.1.length = m) : (putRow i r).1.length = m + 1 := (put_length ..).trans (congrArg (· + 1) h)

theorem putRow_plus (i : Nat) (c : Int) {a b : Row} (h : a.1.length = b.1.length) : putRow i (plus c a b) = plus c (putRow i a) (putRow i b) := by
  unfold plus putRow
  dsimp only
  rw [lin2_put _ _ _ _ i h, Int.mul_zero, Int.mul_zero, Int.add_zero]

theorem putRow_divide (i e : Nat) (r : Row) : putRow i (divide e r) = divide e (putRow i r) := by
  unfold divide putRow; dsimp only; rw [map_put, Int.zero_ediv]

theorem putRow_scale (i f : Nat) (r : Row) : putRow i (scale f r) = scale f (putRow i r) := by
  unfold scale putRow; dsimp only; rw [map_put, Int.mul_zero]

variable {ps : List Nat} {m : Nat}

theorem lift_length (hp : Places n ps m) : ∀ {r : Row}, r.1.length = m → (lift ps r).1.length = n := by
  induction hp with
  | nil => exact id
  | cons _ _ ih => exact fun h => ih (putRow_length h)

theorem lift_plus (hp : Places n ps m) (c : Int) : ∀ {a b : Row}, a.1.length = m → b.1.length = m → lift ps (plus c a b) = plus c (lift ps a) (lift ps b) := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | @cons ps m i _ _ ih => exact fun ha hb => (congrArg (lift ps) (putRow_plus i c (ha.trans hb.symm))).trans (ih (putRow_length ha) (putRow_length hb))

theorem lift_divide (e : Nat) : ∀ (ps : List Nat) (r : Row), lift ps (divide e r) = divide e (lift ps r)
  | [], _ => rfl
  | i :: ps, r => (congrArg (lift ps) (putRow_divide i e r)).trans (lift_divide e ps _)

theorem lift_scale (f : Nat) : ∀ (ps : List Nat) (r : Row), lift ps (scale f r) = scale f (lift ps r)
  | [], _ => rfl
  | i :: ps, r => (congrArg (lift ps) (putRow_scale i f r)).trans (lift_scale f ps _)

/-- The coefficients are the same but for zeros. -/
theorem mem_lift : ∀ {ps : List Nat} {r : Row} {c : Int}, c ∈ (lift ps r).1 → c = 0 ∨ c ∈ r.1
  | [], _, _, h => .inr h
  | i :: ps, r, _, h => (mem_lift (ps := ps) (r := putRow i r) h).elim .inl mem_put

theorem lift_constant : ∀ (ps : List Nat) (r : Row), (lift ps r).2 = r.2
  | [], _ => rfl
  | _ :: ps, r => lift_constant ps (putRow _ r)

theorem lift_never {r : Row} (h : Never r) : Never (lift ps r) :=
  ⟨fun c hc => (mem_lift hc).elim (fun e => by rw [e]; exact Int.le_refl _) (h.1 c), by rw [lift_constant]; exact h.2⟩

theorem lift_blank (hp : Places n ps m) : lift ps (blank m) = blank n := by
  induction hp with
  | nil => rfl
  | @cons ps m i _ hi ih =>
    refine (congrArg (lift ps) ?_).trans ih
    show (put i 0 (List.replicate m 0), (0 : Int)) = _
    rw [put_zeros hi]; rfl

theorem lift_unit (hp : Places n ps m) : ∀ {j : Nat}, j < m → place ps j < n ∧ lift ps (unit m j (-1), 0) = (unit n (place ps j) (-1), 0) := by
  induction hp with
  | nil => exact fun h => ⟨h, rfl⟩
  | @cons ps m i _ hi ih =>
    intro j hj
    have h1 : skip i j < m + 1 := by unfold skip; split <;> omega
    refine ⟨(ih h1).1, (congrArg (lift ps) ?_).trans (ih h1).2⟩
    show (put i 0 (unit m j (-1)), (0 : Int)) = (unit (m + 1) (skip i j) (-1), 0)
    rw [← unit_other (-1) hi hj]; rfl

/-! ## The lines are right -/

variable {gs : List Con}

theorem plus_scale (f : Nat) {r : Row} (h : r.1.length = n) : plus f r (blank n) = scale f r := by
  unfold plus blank scale
  dsimp only
  rw [lin2_zero_right _ h, Int.add_zero]

/-- A sum of two rows that are there. -/
theorem sum_two {look : Src → Except Why Row} {a b : Nat} {s t : Src} {r u : Row} (hr : look s = .ok r) (hu : look t = .ok u) (hl : u.1.length = n) :
    derive n look (.sum [(a, s), (b, t)]) = .ok (plus a r (scale b u)) := by
  show total n look [(a, s), (b, t)] = _
  unfold total total total
  rw [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg a)), ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg b)), hr, hu]
  show Except.ok (plus a r (plus b u (blank n))) = _
  rw [plus_scale b hl]

/-- **The environment has the needed rows.** -/
def Knows (n : Nat) (gs : List Con) (ls : List Line) (ps : List Nat) (rows : List Row) (env : Env) (ks : List Nat) : Prop :=
  ∀ k ∈ ks, ∀ r, rows[k]? = some r → find n gs ls ls.length (srcAt env k) = .ok (lift ps r)

theorem find_append {ls more : List Line} {s : Src} {r : Row} (h : find n gs ls ls.length s = .ok r) : find n gs (ls ++ more) (ls ++ more).length s = .ok r :=
  find_more (by rw [List.length_append]; exact Nat.le_add_right ..) h

theorem Knows.append {ls more : List Line} {env : Env} {ks : List Nat} (h : Knows n gs ls ps rows env ks) : Knows n gs (ls ++ more) ps rows env ks :=
  fun k hk r hr => find_append (h k hk r hr)

theorem writeOne_ok {ls : List Line} {env : Env} {p : Pick} (hls : Right n gs ls) (hp : Places n ps (m + 1)) (hi : i ≤ m) (hn : ∀ r ∈ rows, r.1.length = m + 1)
    (hg : p.recipe.Gives m d i rows p.row) (hk : Knows n gs ls ps rows env p.recipe.uses) :
    (∃ more, (writeOne ps d i env ls p).1 = ls ++ more) ∧ Right n gs (writeOne ps d i env ls p).1 ∧
      find n gs (writeOne ps d i env ls p).1 (writeOne ps d i env ls p).1.length (writeOne ps d i env ls p).2 = .ok (lift (i :: ps) p.row) := by
  obtain ⟨index, rc, s⟩ := p
  have hl : ∀ {k : Nat} {r : Row}, rows[k]? = some r → r.1.length = m + 1 := fun h => hn _ (List.mem_of_getElem? h)
  have sl : ∀ {f : Nat} {r : Row}, r.1.length = m + 1 → (scale f r).1.length = m + 1 := fun h => (List.length_map _).trans h
  cases rc with
  | keep k =>
    exact ⟨⟨[], (List.append_nil _).symm⟩, hls, hk k (.head _) _ hg⟩
  | raise k f =>
    obtain ⟨r, hr, e⟩ := hg
    have h1 := hk k (.head _) r hr
    have hu := lift_unit hp (Nat.lt_succ_of_le hi)
    have h2 := sum_two (n := n) (look := find n gs ls ls.length) (a := d) (b := f) (s := .unknown (place ps i)) (ite_eq_left hu.1) h1 (lift_length hp (hl hr))
    rw [← hu.2, ← lift_scale, ← lift_plus hp _ (unit_length ..) (sl (hl hr)), e] at h2
    obtain ⟨h3, h4⟩ := hls.push h2
    exact ⟨⟨_, rfl⟩, h3, h4⟩
  | both a fa b fb =>
    obtain ⟨r, u, hr, hu, e⟩ := hg
    have h2 := sum_two (n := n) (a := fa) (b := fb) (hk a (.head _) r hr) (hk b (.tail _ (.head _)) u hu) (lift_length hp (hl hu))
    rw [← lift_scale, ← lift_plus hp _ (hl hr) (sl (hl hu)), e] at h2
    obtain ⟨h3, h4⟩ := hls.push h2
    exact ⟨⟨_, rfl⟩, h3, h4⟩
  | meet a e' q b fb =>
    obtain ⟨r, u, hr, hu, h0, hd, rfl, e⟩ := hg
    have h1 : derive n (find n gs ls ls.length) (.div e' (srcAt env a)) = .ok (lift ps (divide e' r)) := by
      dsimp only [derive]
      rw [ite_eq_right h0, hk a (.head _) r hr]
      dsimp only
      rw [firstLeft_of fun c hc => (mem_lift hc).elim (fun e => by rw [e]; exact Int.zero_emod _) (hd c), lift_divide]
    obtain ⟨h2, h3⟩ := hls.push h1
    have h4 := sum_two (n := n) (a := d) (b := fb) h3 (find_append (hk b (.tail _ (.head _)) u hu)) (lift_length hp (hl hu))
    rw [← lift_scale, ← lift_plus hp _ ((List.length_map _).trans (hl hr)) (sl (hl hu)), e] at h4
    obtain ⟨h5, h6⟩ := h2.push h4
    exact ⟨⟨_, List.append_assoc ..⟩, h5, h6⟩

theorem writeAll_ok {env : Env} (hp : Places n ps (m + 1)) (hi : i ≤ m) (hn : ∀ r ∈ rows, r.1.length = m + 1) :
    ∀ {picks : List Pick} {ls : List Line}, Right n gs ls → (∀ p ∈ picks, p.recipe.Gives m d i rows p.row ∧ Knows n gs ls ps rows env p.recipe.uses) →
    (∃ more, (writeAll ps d i env ls picks).1 = ls ++ more) ∧ Right n gs (writeAll ps d i env ls picks).1 ∧
      (writeAll ps d i env ls picks).2.map (·.1) = picks.map (·.index) ∧
      ∀ x ∈ (writeAll ps d i env ls picks).2, ∃ p ∈ picks, p.index = x.1 ∧
        find n gs (writeAll ps d i env ls picks).1 (writeAll ps d i env ls picks).1.length x.2 = .ok (lift (i :: ps) p.row)
  | [], ls, hls, _ => ⟨⟨[], (List.append_nil _).symm⟩, hls, rfl, nofun⟩
  | p :: picks, ls, hls, h => by
    obtain ⟨⟨m1, e1⟩, h1, f1⟩ := writeOne_ok hls hp hi hn (h p (.head _)).1 (h p (.head _)).2
    obtain ⟨⟨m2, e2⟩, h2, h3, h4⟩ := writeAll_ok (env := env) (picks := picks) hp hi hn h1 fun q hq => ⟨(h q (.tail _ hq)).1, by rw [e1]; exact (h q (.tail _ hq)).2.append⟩
    refine ⟨⟨m1 ++ m2, ?_⟩, h2, congrArg (p.index :: ·) h3, fun x hx => ?_⟩
    · show (writeAll ps d i env (writeOne ps d i env ls p).1 picks).1 = _
      rw [e2, e1, List.append_assoc]
    · cases hx with
      | head =>
        refine ⟨p, .head _, rfl, ?_⟩
        show find n gs (writeAll ps d i env (writeOne ps d i env ls p).1 picks).1 (writeAll ps d i env (writeOne ps d i env ls p).1 picks).1.length _ = _
        rw [e2]; exact find_append f1
      | tail _ hx => obtain ⟨q, hq, h5⟩ := h4 x hx; exact ⟨q, .tail _ hq, h5⟩

theorem srcAt_mem : ∀ {env : Env} {k : Nat}, k ∈ env.map (·.1) → (k, srcAt env k) ∈ env
  | (j, s) :: env, k, h => by
    unfold srcAt
    by_cases e : j = k
    · rw [ite_eq_left e, e]; exact .head _
    · rw [ite_eq_right e]
      exact .tail _ (srcAt_mem ((List.mem_cons.mp h).resolve_left fun h => e h.symm))

theorem mem_distinct {k : Nat} : ∀ {ks : List Nat}, k ∈ distinct ks ↔ k ∈ ks
  | [] => Iff.rfl
  | x :: xs => by
    have ih := mem_distinct (k := k) (ks := xs)
    unfold distinct
    split
    · rename_i hx
      rw [ih, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun e => ih.mp (e ▸ hx)) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

theorem mem_tidy {share : Bool} {k : Nat} {ks : List Nat} : k ∈ tidy share ks ↔ k ∈ ks := by
  unfold tidy; split
  · exact mem_distinct
  · exact Iff.rfl

theorem pick_some {rs : List (Recipe × Need)} {k : Nat} {p : Pick} (h : pick rs k = some p) : p.index = k ∧ rs[k]? = some (p.recipe, .row p.row) := by
  unfold pick at h
  split at h
  · rename_i e; cases h; exact ⟨rfl, e⟩
  · cases h

/-- The rows after a link have the right length. -/
theorem next_length {l : Left} {next : List Row} (hn : ∀ r ∈ rows, r.1.length = m + 1) (ok : takeOutAny (m + 1) i rows = .ok l) (hs : rowsOnly l.needs = some next) :
    ∀ r ∈ next, r.1.length = m := fun s hm => by
  have := (needs_follow hn ok (r := s) (by rw [rowsOnly_some hs]; exact List.mem_map.mpr ⟨s, hm, rfl⟩)).length
  unfold putRow at this
  rw [put_length] at this; exact Nat.succ.inj this

/-- **All lines of the plan are right**, and at the end the needed rows are there. -/
theorem write_ok {share : Bool} : ∀ {n' m : Nat} {rows out : List Row} (c : Chain n' rows m out) {ks ps : List Nat} {env : Env} {ls : List Line},
    (∀ r ∈ rows, r.1.length = n') → Places n ps n' → Right n gs ls → Knows n gs ls ps rows env (plan share c ks).1 →
    Right n gs (write ps env ls (plan share c ks).2).1 ∧ Places n (write ps env ls (plan share c ks).2).2.2 m ∧
      Knows n gs (write ps env ls (plan share c ks).2).1 (write ps env ls (plan share c ks).2).2.2 out (write ps env ls (plan share c ks).2).2.1 ks ∧ ∀ r ∈ out, r.1.length = m
  | _, _, _, _, .done, _, _, _, _, hn, hp, hls, hk => ⟨hls, hp, fun k h => hk k (mem_tidy.mpr h), hn⟩
  | _, _, rows, _, .take (n := n') (next := next) i l ok suffice rest, ks, ps, env, ls, hn, hp, hls, hk => by
    have hi : i ≤ n' := Nat.le_of_lt_succ (takeOutAny_ok ok).2.1
    have hneeds : (made l.magnitude i rows).map (·.2) = next.map .row := (made_needs ok).trans (rowsOnly_some suffice)
    obtain ⟨-, h1, h2, h3⟩ := writeAll_ok (d := l.magnitude) (env := env) (picks := (plan share rest ks).1.filterMap (pick (made l.magnitude i rows))) hp hi hn hls fun p hm => by
      obtain ⟨k, -, hq⟩ := List.mem_filterMap.mp hm
      exact ⟨made_gives hn ok (List.mem_of_getElem? (pick_some hq).2), fun k hk' => hk k (mem_tidy.mpr (List.mem_flatMap.mpr ⟨p, hm, hk'⟩))⟩
    refine write_ok rest (next_length hn ok suffice) (.cons hp hi) h1 fun k hk' r hr => ?_
    have hrow : ((made l.magnitude i rows)[k]?).map (·.2) = some (.row r) := by
      rw [← List.getElem?_map, hneeds, List.getElem?_map, hr]; rfl
    have hmem : k ∈ ((plan share rest ks).1.filterMap (pick (made l.magnitude i rows))).map (·.index) := by
      obtain ⟨⟨rc, q⟩, h4, h5⟩ := Option.map_eq_some_iff.mp hrow
      cases h5
      exact List.mem_map.mpr ⟨⟨k, rc, r⟩, List.mem_filterMap.mpr ⟨k, hk', by unfold pick; rw [h4]⟩, rfl⟩
    rw [← h2] at hmem
    obtain ⟨p, hp', h4, h5⟩ := h3 _ (srcAt_mem hmem)
    obtain ⟨k', -, hq⟩ := List.mem_filterMap.mp hp'
    obtain ⟨h6, h7⟩ := pick_some hq
    have h4 : p.index = k := h4
    rw [← h6, h4] at h7
    rw [h7] at hrow
    cases hrow
    exact h5

/-! ## The derivation itself -/

theorem total_move {look look' : Src → Except Why Row} (hp : Places n ps m) {f : Src → Src} : ∀ {parts : List (Int × Src)} {t : Row},
    (∀ x ∈ parts, ∀ r, look x.2 = .ok r → r.1.length = m ∧ look' (f x.2) = .ok (lift ps r)) → total m look parts = .ok t →
    t.1.length = m ∧ total n look' (parts.map fun (c, s) => (c, f s)) = .ok (lift ps t)
  | [], _, _, e => by cases e; exact ⟨blank_length, congrArg _ (lift_blank hp).symm⟩
  | (c, s) :: parts, t, h, e => by
    unfold total at e
    split at e
    · cases e
    · rename_i hc
      split at e
      · rename_i r u hr hu
        cases e
        obtain ⟨h1, h2⟩ := h _ (.head _) r hr
        obtain ⟨h3, h4⟩ := total_move hp (fun x hx => h x (.tail _ hx)) hu
        refine ⟨plus_length h1 h3, ?_⟩
        rw [List.map_cons]
        unfold total
        rw [ite_eq_right hc, h2, h4, lift_plus hp _ h1 h3]
      · cases e
      · cases e

theorem derive_move {look look' : Src → Except Why Row} (hp : Places n ps m) {f : Src → Src} {how : Rule} {t : Row}
    (h : ∀ s r, (∀ k ∈ rowOf s, k ∈ ruleRows how) → look s = .ok r → r.1.length = m ∧ look' (f s) = .ok (lift ps r)) (e : derive m look how = .ok t) :
    t.1.length = m ∧ derive n look' (moveRule f how) = .ok (lift ps t) := by
  cases how with
  | sum parts => exact total_move hp (fun x hx r hr => h x.2 r (fun k hk => List.mem_flatMap.mpr ⟨x, hx, hk⟩) hr) e
  | div d s =>
    dsimp only [derive, moveRule] at e ⊢
    split at e
    · cases e
    · rename_i hd
      split at e
      · cases e
      · rename_i r hr
        split at e
        · cases e
        · rename_i hl
          cases e
          obtain ⟨h1, h2⟩ := h s r (fun _ hk => hk) hr
          refine ⟨(List.length_map _).trans h1, ?_⟩
          rw [ite_eq_right hd, h2]
          dsimp only
          rw [firstLeft_of fun c hc => (mem_lift hc).elim (fun e => by rw [e]; exact Int.zero_emod _) (firstLeft_none hl c), lift_divide]

/-- **Step M23's check accepts the translation for the original rows**, with shared rows and with copies. -/
theorem translate_check {out : List Row} (hn : ∀ g ∈ gs, g.cs.length = n) (c : Chain n (pairs gs) m out) (share : Bool) {D : Derivation}
    (h : check m (consOf out) D = none) : check n gs (translate share c D) = none := by
  have hrows : ∀ r ∈ pairs gs, r.1.length = n := fun r hr => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr; exact hn g hg
  obtain ⟨h1, h2, h3, h4⟩ := write_ok (n := n) (gs := gs) (share := share) c (ks := named D) (ps := []) (env := []) (ls := []) hrows .nil nofun fun k _ r hr => by
    obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hr)
    show (match gs[k]? with | some c => _ | none => _) = _
    rw [hg]
    dsimp only
    rw [ite_eq_left (hn g (List.mem_of_getElem? hg))]
    cases e; rfl
  unfold translate
  generalize write [] [] [] (plan share c (named D)).2 = w at h1 h2 h3 ⊢
  obtain ⟨ls, env, ps⟩ := w
  dsimp only at h1 h2 h3 ⊢
  unfold check at h
  split at h
  · cases h
  · rename_i hw
    split at h
    · cases h
    · rename_i r hr
      have right : ∀ (j : Nat) (l : Line), D.lines[j]? = some l → derive m (find m (consOf out) D.lines j) l.how = .ok l.says := fun j l hl => by
        have := wrong_none (firstWrong_none hw j l hl)
        rwa [Nat.zero_add] at this
      let f := move ps env ls.length
      let new := ls ++ D.lines.map fun l => (⟨moveRule f l.how, lift ps l.says⟩ : Line)
      -- a source of the derivation, in the new one
      have look : ∀ (b : Nat), (∀ (j : Nat) (l : Line), j < b → D.lines[j]? = some l → l.says.1.length = m) → ∀ s r, (∀ k ∈ rowOf s, k ∈ named D) →
          find m (consOf out) D.lines b s = .ok r → r.1.length = m ∧ find n gs new (ls.length + b) (f s) = .ok (lift ps r) := fun b hb s r hs e => by
        cases s with
        | row k =>
          have hk := hs k (.head _)
          dsimp only [find] at e
          split at e
          · rename_i g hg
            split at e
            · rename_i hl
              cases e
              refine ⟨hl, ?_⟩
              obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hg)
              cases e'
              exact find_more (Nat.le_add_right ..) (h3 k hk _ hu)
            · cases e
          · cases e
        | line j =>
          dsimp only [find] at e
          split at e
          · rename_i l hl
            split at e
            · rename_i hj
              cases e
              refine ⟨hb j l hj hl, ?_⟩
              show (match new[ls.length + j]? with | some l => _ | none => _) = _
              rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, hl]
              exact ite_eq_left (Nat.add_lt_add_left hj _)
            · cases e
          · cases e
        | unknown j =>
          dsimp only [find] at e
          split at e
          · rename_i hj
            cases e
            obtain ⟨h5, h6⟩ := lift_unit h2 hj
            exact ⟨unit_length .., (ite_eq_left h5).trans (congrArg _ h6.symm)⟩
          · cases e
      have each : ∀ (b j : Nat) (l : Line), j < b → D.lines[j]? = some l →
          l.says.1.length = m ∧ derive n (find n gs new (ls.length + j)) (moveRule f l.how) = .ok (lift ps l.says) := fun b => by
        induction b with
        | zero => exact fun _ _ hj => absurd hj (Nat.not_lt_zero _)
        | succ b ih =>
          intro j l hj hl
          exact derive_move h2 (fun s r hs e => look j (fun j' l' hj' hl' => (ih j' l' (Nat.lt_of_lt_of_le hj' (Nat.le_of_lt_succ hj)) hl').1) s r
            (fun k hk => List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_of_getElem? hl, hs k hk⟩)) e) (right j l hl)
      have hnew : Right n gs new := fun j l hl => by
        rcases Nat.lt_or_ge j ls.length with hj | hj
        · rw [List.getElem?_append_left hj] at hl
          exact derive_more (fun s r => find_more (Nat.le_refl _)) (h1 j l hl)
        · rw [List.getElem?_append_right hj, List.getElem?_map] at hl
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
          have := (each _ _ l' (Nat.lt_succ_self _) hl').2
          rwa [Nat.add_sub_cancel' hj] at this
      have hlast := (look D.lines.length (fun j l hj hl => (each _ j l hj hl).1) D.last r (fun k hk => List.mem_append_right _ hk) hr).2
      unfold check
      dsimp only
      rw [firstWrong_of_right (all := new) (i := 0) fun k l hk => by rw [Nat.zero_add]; exact hnew k l hk]
      dsimp only
      have hlen : new.length = ls.length + D.lines.length := by rw [List.length_append, List.length_map]
      rw [hlen, hlast]
      dsimp only
      rw [ends_iff.mpr (lift_never (ends_iff.mp (Option.map_eq_none_iff.mp h)))]; rfl

end Cleap.Bridge.M88Plan
