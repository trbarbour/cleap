import Cleap.Bridge.M88Plan

/-!
# Cleap.Bridge.M88Size: how large a translated contradiction gets (step M88)

doc/TASK-LEAN-AFTER-811.md M88; doc/reports/REPORT-M88.md. Step M88's translation adds lines before those of the last derivation. Here is how many, and how long the
numbers in them can be. **No rule and no table reads this module.**

* `translate_lines`: the exact number of lines. A needed row costs at most two (`cost_le`).
* `by_depth`: a bound from the number of links and of uses alone, **2 · uses · (2ᵏ - 1)**. It holds because a recipe has at most two rows (`uses_le`), and without that
  a bound on the links says nothing.
* `by_rows`: with shared rows, at most twice the number of all rows in the chain, whatever the derivation uses.
* `shared_le`: never more lines with shared rows than with copies.
* `translate_numbers`: no number of a line is larger than the largest in the chain's rows and in the last derivation, and no multiplier larger than those of the
  last derivation and the magnitudes. `chain_within`: how large the chain's rows get, from the first ones and the magnitudes.
-/

namespace Cleap.Bridge.M88Size

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M29Range (without consOf)
open Cleap.Bridge.M36Even (Need even join needs)
open Cleap.Bridge.M44Scale (common_pos dvd_common factor scaleRow scale Left takeOutAny takeOutAny_ok)
open Cleap.Bridge.M53Mixed (Chain rowsOnly rowsOnly_some)
open Cleap.Bridge.M70Before
open Cleap.Bridge.M88Plan

/-! ## The number of lines -/

/-- The lines that a recipe needs. -/
def Recipe.cost : Recipe → Nat
  | .keep _ => 0
  | .raise .. | .both .. => 1
  | .meet .. => 2

theorem cost_le (rc : Recipe) : Recipe.cost rc ≤ 2 := match rc with
  | .keep _ => Nat.zero_le _
  | .raise .. | .both .. => Nat.le_succ _
  | .meet .. => Nat.le_refl _

/-- **The branching**: a row comes from at most two. -/
theorem uses_le (rc : Recipe) : rc.uses.length ≤ 2 := match rc with
  | .keep _ | .raise .. => Nat.le_succ _
  | .both .. | .meet .. => Nat.le_refl _

/-- All rows that a plan makes. -/
def picks (links : List Link) : List Pick := links.flatMap (·.picks)

def cost (ps : List Pick) : Nat := (ps.map fun p => Recipe.cost p.recipe).sum

theorem cost_append (xs ys : List Pick) : cost (xs ++ ys) = cost xs + cost ys := by
  unfold cost
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.add_assoc]

theorem cost_le_length : ∀ ps : List Pick, cost ps ≤ 2 * ps.length
  | [] => Nat.le_refl _
  | p :: ps => by
    show Recipe.cost p.recipe + cost ps ≤ 2 * (ps.length + 1)
    have := cost_le p.recipe
    have := cost_le_length ps
    omega

variable {n m d i : Nat} {rows out : List Row} {env : Env} {ps : List Nat}

theorem writeOne_length (ls : List Line) (p : Pick) : (writeOne ps d i env ls p).1.length = ls.length + Recipe.cost p.recipe := by
  obtain ⟨_, rc, _⟩ := p
  cases rc with
  | keep => rfl
  | raise | both => exact List.length_append
  | meet => exact List.length_append.trans (congrArg (· + 1) List.length_append)

theorem writeAll_length : ∀ (picks : List Pick) (ls : List Line), (writeAll ps d i env ls picks).1.length = ls.length + cost picks
  | [], _ => rfl
  | p :: picks, ls => by
    show (writeAll ps d i env (writeOne ps d i env ls p).1 picks).1.length = _
    rw [writeAll_length picks, writeOne_length, Nat.add_assoc]; rfl

theorem write_length : ∀ (links : List Link) (ps : List Nat) (env : Env) (ls : List Line), (write ps env ls links).1.length = ls.length + cost (picks links)
  | [], _, _, _ => rfl
  | l :: links, ps, env, ls => by
    show (write _ _ (writeAll ps l.magnitude l.place env ls l.picks).1 links).1.length = _
    rw [write_length links, writeAll_length, Nat.add_assoc]
    exact congrArg _ (cost_append ..).symm

/-- The rows that the translation makes. -/
def planned (share : Bool) (c : Chain n rows m out) (D : Derivation) : List Pick := picks (plan share c (named D)).2

/-- **The number of lines, exactly.** -/
theorem translate_lines (share : Bool) (c : Chain n rows m out) (D : Derivation) :
    (translate share c D).lines.length = cost (planned share c D) + D.lines.length := by
  show ((write [] [] [] (plan share c (named D)).2).1 ++ List.map _ D.lines).length = _
  rw [List.length_append, List.length_map, write_length]
  exact congrArg (· + _) (Nat.zero_add _)

/-! ## From the depth -/

theorem distinct_length : ∀ ks : List Nat, (distinct ks).length ≤ ks.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have := distinct_length xs
    unfold distinct; split
    · exact Nat.le_succ_of_le this
    · exact Nat.succ_le_succ this

theorem tidy_length (share : Bool) (ks : List Nat) : (tidy share ks).length ≤ ks.length := by
  unfold tidy; split
  · exact distinct_length ks
  · exact Nat.le_refl _

theorem uses_length : ∀ ps : List Pick, (ps.flatMap (·.recipe.uses)).length ≤ 2 * ps.length
  | [] => Nat.le_refl _
  | p :: ps => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := uses_le p.recipe
    have := uses_length ps
    omega

theorem plan_depth (share : Bool) : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (ks : List Nat),
    (plan share c ks).1.length ≤ 2 ^ c.counts.length * ks.length ∧ (picks (plan share c ks).2).length + ks.length ≤ 2 ^ c.counts.length * ks.length
  | _, _, _, _, .done, ks => by
    refine ⟨?_, Nat.le_of_eq ?_⟩
    · rw [show (2 ^ (Chain.counts (.done (rows := _))).length) = 1 from rfl, Nat.one_mul]; exact tidy_length share ks
    · show 0 + ks.length = 1 * ks.length
      rw [Nat.zero_add, Nat.one_mul]
  | _, _, rows, _, .take i l _ _ rest, ks => by
    obtain ⟨h1, h2⟩ := plan_depth share rest ks
    let qs := (plan share rest ks).1.filterMap (pick (made l.magnitude i rows))
    have h3 : qs.length ≤ (plan share rest ks).1.length := List.length_filterMap_le ..
    have h4 := uses_length qs
    have h5 := tidy_length share (qs.flatMap (·.recipe.uses))
    have e : ∀ x : Nat, 2 ^ (rest.counts.length + 1) * x = 2 * (2 ^ rest.counts.length * x) := fun x => by rw [Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
    show (tidy share (qs.flatMap (·.recipe.uses))).length ≤ 2 ^ (rest.counts.length + 1) * _ ∧
      (qs ++ picks (plan share rest ks).2).length + ks.length ≤ 2 ^ (rest.counts.length + 1) * _
    rw [e, List.length_append]
    exact ⟨by omega, by omega⟩

/-- **A bound from the links and the uses**: with `k` links and `u` places where the last derivation names a row, at most `2 · u · (2ᵏ - 1)` lines are added. -/
theorem by_depth (share : Bool) (c : Chain n rows m out) (D : Derivation) :
    (translate share c D).lines.length + 2 * (named D).length ≤ 2 * (2 ^ c.counts.length * (named D).length) + D.lines.length := by
  have h1 := (plan_depth share c (named D)).2
  have h2 := cost_le_length (planned share c D)
  rw [translate_lines]
  unfold planned at h2 ⊢
  omega

/-! ## From the rows -/

theorem distinct_nodup : ∀ ks : List Nat, (distinct ks).Nodup
  | [] => .nil
  | x :: xs => by
    unfold distinct; split
    · exact distinct_nodup xs
    · rename_i h; exact List.nodup_cons.mpr ⟨h, distinct_nodup xs⟩

theorem length_without_one (k : Nat) : ∀ {xs : List Nat}, xs.Nodup → xs.length ≤ (xs.filter (· != k)).length + 1
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    by_cases e : x = k
    · have h3 : (x :: xs).filter (· != k) = xs := by
        rw [List.filter_cons_of_neg (by rw [e, bne_self_eq_false]; exact Bool.false_ne_true)]
        exact List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun hk => h1 (by rw [e, ← hk]; exact hy)
      rw [h3]; exact Nat.le_refl _
    · rw [List.filter_cons_of_pos (p := (· != k)) (bne_iff_ne.mpr e)]
      exact Nat.succ_le_succ (length_without_one k h2)

theorem below_length : ∀ {k : Nat} {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < k) → xs.length ≤ k
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, h => absurd (h x (.head _)) (Nat.not_lt_zero _)
  | k + 1, xs, hn, h => Nat.le_trans (length_without_one k hn) (Nat.succ_le_succ (below_length (k := k) (hn.filter _) fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h x h1)) (bne_iff_ne.mp h2)))

theorem picked_length {rs : List (Recipe × Need)} {ks : List Nat} (h : ks.Nodup) : (ks.filterMap (pick rs)).length ≤ rs.length := by
  have e : ∀ ks : List Nat, ((ks.filterMap (pick rs)).map (·.index)).Sublist ks := fun ks => by
    induction ks with
    | nil => exact .slnil
    | cons k ks ih =>
      rw [List.filterMap_cons]
      split
      · exact .cons _ ih
      · rename_i p hp
        rw [List.map_cons, (pick_some hp).1]; exact .cons_cons _ ih
  rw [← List.length_map (f := (·.index))]
  refine below_length ((e ks).nodup h) fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hp
  obtain ⟨h1, h2⟩ := pick_some hk
  rw [h1]; exact (List.getElem?_eq_some_iff.mp h2).1

theorem plan_rows : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (ks : List Nat),
    (plan true c ks).1.Nodup ∧ (picks (plan true c ks).2).length ≤ c.counts.sum
  | _, _, _, _, .done, ks => ⟨distinct_nodup ks, Nat.le_refl _⟩
  | _, _, rows, _, .take (next := next) i l ok suffice rest, ks => by
    obtain ⟨h1, h2⟩ := plan_rows rest ks
    refine ⟨distinct_nodup _, ?_⟩
    have h3 := picked_length (rs := made l.magnitude i rows) h1
    have h4 : (made l.magnitude i rows).length = next.length := by
      rw [← List.length_map (f := (·.2)), made_needs ok, rowsOnly_some suffice, List.length_map]
    show (_ ++ picks (plan true rest ks).2).length ≤ (next.length :: rest.counts).sum
    rw [List.length_append, List.sum_cons]
    exact Nat.add_le_add (h4 ▸ h3) h2

/-- **With shared rows: at most two lines for each row of the chain.** -/
theorem by_rows (c : Chain n rows m out) (D : Derivation) : (translate true c D).lines.length ≤ 2 * c.counts.sum + D.lines.length := by
  have h1 := (plan_rows c (named D)).2
  have h2 := cost_le_length (planned true c D)
  rw [translate_lines]
  unfold planned at h2 ⊢
  omega

/-! ## Sharing never costs a line -/

theorem mem_distinct_iff {x : Nat} : ∀ {ks : List Nat}, x ∈ distinct ks ↔ x ∈ ks
  | [] => Iff.rfl
  | y :: ys => by
    have ih := mem_distinct_iff (x := x) (ks := ys)
    unfold distinct; split
    · rename_i h
      exact ⟨fun hx => .tail _ (ih.mp hx), fun hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) ih.mpr⟩
    · exact ⟨fun hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih.mp), fun hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih.mpr)⟩

/-- What a needed row costs. -/
def weight (rs : List (Recipe × Need)) (k : Nat) : Nat := match pick rs k with
  | some p => Recipe.cost p.recipe
  | none => 0

theorem cost_weight (rs : List (Recipe × Need)) : ∀ ks : List Nat, cost (ks.filterMap (pick rs)) = (ks.map (weight rs)).sum
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.sum_cons, ← cost_weight rs ks, List.filterMap_cons]
    unfold weight
    split <;> rename_i h <;> rw [h]
    · exact (Nat.zero_add _).symm
    · rfl

/-- Each of `xs` once is at most as much as all of `ys`, if `ys` has them. -/
theorem sum_subset (f : Nat → Nat) : ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (h x (.head _))
    have h3 := sum_subset f (xs := xs) (ys := as ++ bs) h2 fun y hy => by
      rcases List.mem_append.mp (h y (.tail _ hy)) with h | h
      · exact List.mem_append_left _ h
      · cases h with
        | head => exact absurd hy h1
        | tail _ h => exact List.mem_append_right _ h
    rw [List.map_append, List.sum_append] at h3 ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    omega

theorem plan_shared : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (ks : List Nat),
    (∀ k ∈ (plan true c ks).1, k ∈ (plan false c ks).1) ∧ cost (picks (plan true c ks).2) ≤ cost (picks (plan false c ks).2)
  | _, _, _, _, .done, _ => ⟨fun _ hk => mem_distinct_iff.mp hk, Nat.le_refl _⟩
  | _, _, rows, _, .take i l _ _ rest, ks => by
    obtain ⟨h1, h2⟩ := plan_shared rest ks
    constructor
    · intro k hk
      obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp (mem_distinct_iff.mp hk)
      obtain ⟨j, hj, e⟩ := List.mem_filterMap.mp hp
      exact List.mem_flatMap.mpr ⟨p, List.mem_filterMap.mpr ⟨j, h1 j hj, e⟩, hk⟩
    · show cost (_ ++ picks (plan true rest ks).2) ≤ cost (_ ++ picks (plan false rest ks).2)
      rw [cost_append, cost_append, cost_weight, cost_weight]
      exact Nat.add_le_add (sum_subset _ (plan_rows rest ks).1 h1) h2

/-- **Shared rows never need more lines than copies.** -/
theorem shared_le (c : Chain n rows m out) (D : Derivation) : (translate true c D).lines.length ≤ (translate false c D).lines.length := by
  rw [translate_lines, translate_lines]
  exact Nat.add_le_add_right (plan_shared c (named D)).2 _

/-! ## The numbers -/

/-- No number of the row is further from 0 than `b`. -/
def Within (b : Nat) (r : Row) : Prop := (∀ c ∈ r.1, c.natAbs ≤ b) ∧ r.2.natAbs ≤ b

instance (b : Nat) (r : Row) : Decidable (Within b r) := inferInstanceAs (Decidable (_ ∧ _))

theorem Within.mono {b b' : Nat} (hb : b ≤ b') {r : Row} (h : Within b r) : Within b' r := ⟨fun c hc => Nat.le_trans (h.1 c hc) hb, Nat.le_trans h.2 hb⟩

theorem Within.lift {b : Nat} {r : Row} (h : Within b r) (ps : List Nat) : Within b (lift ps r) :=
  ⟨fun c hc => (mem_lift hc).elim (fun e => by rw [e]; exact Nat.zero_le _) (h.1 c), by rw [lift_constant]; exact h.2⟩

/-- A division doesn't make a number larger. -/
theorem Within.divide {b : Nat} {r : Row} (h : Within b r) (e : Nat) : Within b (divide e r) := by
  constructor
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact Nat.le_trans (Int.natAbs_ediv_le_natAbs x e) (h.1 x hx)
  · have h1 := Int.natAbs_ediv_le_natAbs (-r.2) e
    have h2 := h.2
    show (-(-r.2 / (e : Int))).natAbs ≤ b
    omega

/-- The numbers of a rule: its multipliers, or its divisor. -/
def RuleWithin (u : Nat) : Rule → Prop
  | .sum parts => ∀ x ∈ parts, x.1.natAbs ≤ u
  | .div d _ => d ≤ u

theorem RuleWithin.mono {u u' : Nat} (hu : u ≤ u') : ∀ {how : Rule}, RuleWithin u how → RuleWithin u' how
  | .sum _, h => fun x hx => Nat.le_trans (h x hx) hu
  | .div _ _, h => Nat.le_trans h hu

theorem RuleWithin.move {u : Nat} (f : Src → Src) : ∀ {how : Rule}, RuleWithin u how → RuleWithin u (moveRule f how)
  | .sum _, h => fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h y hy
  | .div _ _, h => h

/-- A line with rows up to `b` and multipliers up to `u`. -/
def Small (b u : Nat) (l : Line) : Prop := Within b l.says ∧ RuleWithin u l.how

/-- The numbers of a recipe. -/
def RecipeFits (b u : Nat) : Recipe → Prop
  | .keep _ => True
  | .raise _ f => f ≤ u
  | .both _ fa _ fb => fa ≤ u ∧ fb ≤ u
  | .meet _ e q _ fb => e ≤ u ∧ Within b q ∧ fb ≤ u

/-- What a needed row brings into its lines. -/
def Fits (b u : Nat) (p : Pick) : Prop := Within b p.row ∧ RecipeFits b u p.recipe

theorem two_parts {u a b : Nat} {s t : Src} (ha : a ≤ u) (hb : b ≤ u) : RuleWithin u (.sum [(a, s), (b, t)]) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · cases List.mem_singleton.mp hx; exact hb

theorem writeOne_small {b u : Nat} (hd : d ≤ u) {ls : List Line} {p : Pick} (h : Fits b u p) (hl : ∀ l ∈ ls, Small b u l) :
    ∀ l ∈ (writeOne ps d i env ls p).1, Small b u l := by
  obtain ⟨_, rc, _⟩ := p
  have add : ∀ {ls : List Line} {x : Line}, (∀ l ∈ ls, Small b u l) → Small b u x → ∀ l ∈ ls ++ [x], Small b u l := fun h1 h2 l hm =>
    (List.mem_append.mp hm).elim (h1 l) fun hm => by cases List.mem_singleton.mp hm; exact h2
  cases rc with
  | keep => exact hl
  | raise => exact add hl ⟨h.1.lift _, two_parts hd h.2⟩
  | both => exact add hl ⟨h.1.lift _, two_parts h.2.1 h.2.2⟩
  | meet => exact add (add hl ⟨h.2.2.1.lift _, h.2.1⟩) ⟨h.1.lift _, two_parts hd h.2.2.2⟩

theorem writeAll_small {b u : Nat} (hd : d ≤ u) : ∀ {picks : List Pick} {ls : List Line}, (∀ p ∈ picks, Fits b u p) → (∀ l ∈ ls, Small b u l) →
    ∀ l ∈ (writeAll ps d i env ls picks).1, Small b u l
  | [], _, _, hl => hl
  | p :: picks, _, h, hl => writeAll_small hd (picks := picks) (fun q hq => h q (.tail _ hq)) (writeOne_small hd (h p (.head _)) hl)

theorem write_small {b u : Nat} : ∀ {links : List Link} {ps : List Nat} {env : Env} {ls : List Line}, (∀ l ∈ links, l.magnitude ≤ u ∧ ∀ p ∈ l.picks, Fits b u p) →
    (∀ l ∈ ls, Small b u l) → ∀ l ∈ (write ps env ls links).1, Small b u l
  | [], _, _, _, _, hl => hl
  | l :: links, _, _, _, h, hl => write_small (links := links) (fun k hk => h k (.tail _ hk)) (writeAll_small (h l (.head _)).1 (h l (.head _)).2 hl)

/-- The property holds for the rows before and after each link. -/
def Throughout (P : Row → Prop) : {n m : Nat} → {rows out : List Row} → Chain n rows m out → Prop
  | _, _, rows, _, .done => ∀ r ∈ rows, P r
  | _, _, rows, _, .take _ _ _ _ rest => (∀ r ∈ rows, P r) ∧ Throughout P rest

theorem Throughout.first {P : Row → Prop} : ∀ {n m : Nat} {rows out : List Row} {c : Chain n rows m out}, Throughout P c → ∀ r ∈ rows, P r
  | _, _, _, _, .done, h => h
  | _, _, _, _, .take .., h => h.1

theorem factor_le (d : Nat) (hd : 0 < d) (c : Int) : factor d c ≤ d := by
  unfold factor; split
  · exact hd
  · exact Nat.div_le_self ..

/-- The multipliers and divisors of a recipe are at most the magnitude. -/
theorem made_fits {l : Left} (h : takeOutAny (n + 1) i rows = .ok l) {b : Nat} (hb : ∀ r ∈ rows, Within b r) {k : Nat} {rc : Recipe} {s : Row}
    (hs : Within b s) (hm : (rc, Need.row s) ∈ made l.magnitude i rows) : Fits b l.magnitude ⟨k, rc, s⟩ := by
  obtain ⟨hd, -, -⟩ := takeOutAny_ok h
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  have hdv : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l.magnitude := hd ▸ dvd_common
  refine ⟨hs, ?_⟩
  have tight : ∀ {x y : Entry}, x.1 ∈ rows → coef i x ≠ 0 → RecipeFits b l.magnitude (tighten l.magnitude i x y) := fun {x y} hx h0 => by
    unfold tighten
    split
    · exact ⟨factor_le _ hp _, factor_le _ hp _⟩
    · exact ⟨Nat.le_of_dvd hp (hdv _ hx h0), (hb _ hx).divide _, factor_le _ hp _⟩
  unfold made at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm
      cases e; trivial
    · obtain ⟨x, -, e⟩ := List.mem_map.mp hm
      cases e; exact factor_le _ hp _
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    obtain ⟨x1, x2⟩ := List.mem_filter.mp hx
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hy
    have hx' := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp x1)
    have hy' := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp y1)
    have e1 := congrArg Prod.fst e
    unfold joined at e1
    dsimp only at e1
    split at e1
    · rw [← e1]; exact tight hx' (Int.ne_of_lt (of_decide_eq_true x2))
    · rw [← e1]; exact tight hy' (Int.ne_of_gt (of_decide_eq_true y2))

theorem plan_fits (share : Bool) {b u : Nat} : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) (ks : List Nat), (∀ r ∈ rows, r.1.length = n) →
    Throughout (Within b) c → (∀ d ∈ c.magnitudes, d ≤ u) → ∀ l ∈ (plan share c ks).2, l.magnitude ≤ u ∧ ∀ p ∈ l.picks, Fits b u p
  | _, _, _, _, .done, _, _, _, _ => nofun
  | _, _, rows, _, .take (next := next) i l ok suffice rest, ks, hn, hb, hu => fun k hk => by
    have hl := hu _ (.head _)
    cases hk with
    | head =>
      refine ⟨hl, fun p hp => ?_⟩
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hp
      obtain ⟨-, h2⟩ := pick_some hj
      have h3 := List.mem_of_getElem? h2
      have h4 : p.row ∈ next := by
        have := List.mem_map_of_mem (f := (·.2)) h3
        rw [made_needs ok, rowsOnly_some suffice] at this
        obtain ⟨r, hr, e⟩ := List.mem_map.mp this
        cases e; exact hr
      obtain ⟨index, rc, s⟩ := p
      have h5 := made_fits ok hb.1 (k := index) (hb.2.first _ h4) h3
      refine ⟨h5.1, ?_⟩
      have h6 := h5.2
      cases rc with
      | keep => trivial
      | raise => exact Nat.le_trans h6 hl
      | both => exact ⟨Nat.le_trans h6.1 hl, Nat.le_trans h6.2 hl⟩
      | meet => exact ⟨Nat.le_trans h6.1 hl, h6.2.1, Nat.le_trans h6.2.2 hl⟩
    | tail _ hk => exact plan_fits share rest ks (next_length hn ok suffice) hb.2 (fun d hd => hu d (.tail _ hd)) k hk

/-- **The numbers of the translation**: none in a row is larger than those in the rows of the chain and in the last derivation, and no multiplier is larger than the
magnitudes and those of the last derivation. -/
theorem translate_numbers {b u : Nat} (share : Bool) (c : Chain n rows m out) (D : Derivation) (hn : ∀ r ∈ rows, r.1.length = n) (hb : Throughout (Within b) c)
    (hu : ∀ d ∈ c.magnitudes, d ≤ u) (hD : ∀ l ∈ D.lines, Small b u l) : ∀ l ∈ (translate share c D).lines, Small b u l := fun l hl => by
  rcases List.mem_append.mp hl with hl | hl
  · exact write_small (ls := []) (plan_fits share c _ hn hb hu) nofun l hl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact ⟨(hD k hk).1.lift _, (hD k hk).2.move _⟩

/-! ## How large the rows of a chain get -/

theorem cut_within {b : Nat} (hd : 0 < d) {r : Row} (h : Within b r) : Within (d * b) (cut d i r) := by
  have hf := factor_le d hd (cAt r.1 i)
  have key : ∀ x : Int, x.natAbs ≤ b → ((factor d (cAt r.1 i) : Int) * x).natAbs ≤ d * b := fun x hx => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hf hx
  refine ⟨fun c hc => ?_, key _ h.2⟩
  unfold cut scaleRow scale at hc
  dsimp only at hc
  rw [M35Chain.without_map] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have mem : ∀ (i : Nat) (cs : List Int), x ∈ without i cs → x ∈ cs := fun i cs => by
    induction cs generalizing i with
    | nil => intro h; cases i <;> cases h
    | cons a cs ih =>
      intro h
      cases i with
      | zero => exact .tail _ h
      | succ i =>
        cases h with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih i h)
  exact key x (h.1 x (mem i _ hx))

theorem mem_plus {b b' : Nat} : ∀ {xs ys : List Int}, (∀ x ∈ xs, x.natAbs ≤ b) → (∀ y ∈ ys, y.natAbs ≤ b') → ∀ z ∈ M29Range.plus xs ys, z.natAbs ≤ b + b'
  | [], ys, _, hy, z, hz => by
    have : z ∈ ys := by cases ys <;> exact hz
    exact Nat.le_trans (hy z this) (Nat.le_add_left ..)
  | x :: xs, [], hx, _, z, hz => Nat.le_trans (hx z hz) (Nat.le_add_right ..)
  | x :: xs, y :: ys, hx, hy, z, hz => by
    cases hz with
    | head => have := hx x (.head _); have := hy y (.head _); omega
    | tail _ hz => exact mem_plus (fun a ha => hx a (.tail _ ha)) (fun a ha => hy a (.tail _ ha)) z hz

/-- Rounding to a multiple of `d` doesn't pass a multiple of `d`. -/
theorem ceil_within {b : Nat} (hd : 0 < d) {k : Int} (h : k.natAbs ≤ d * b) : ((d : Int) * M36Even.ceil d k).natAbs ≤ d * b := by
  have hd' : (0 : Int) < d := Int.ofNat_lt.mpr hd
  have e : ((d * b : Nat) : Int) = d * b := Int.natCast_mul ..
  have h1 : M36Even.ceil d k ≤ b := (M36Even.ceil_le_iff hd').mpr (by omega)
  have h2 : -(b : Int) ≤ M36Even.ceil d k := by
    have h3 := M36Even.le_ceil hd' k
    have h4 : (d : Int) * -(b : Int) ≤ d * M36Even.ceil d k := by rw [Int.mul_neg]; omega
    exact Int.le_of_mul_le_mul_left h4 hd'
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **One link**: at most twice the magnitude times as large. -/
theorem link_within {b : Nat} {l : Left} {next : List Row} (ok : takeOutAny n i rows = .ok l) (hs : rowsOnly l.needs = some next) (hb : ∀ r ∈ rows, Within b r) :
    ∀ s ∈ next, Within (2 * l.magnitude * b) s := fun s hm => by
  obtain ⟨hd, -, -⟩ := takeOutAny_ok ok
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  have e : 2 * l.magnitude * b = l.magnitude * b + l.magnitude * b := by rw [Nat.mul_assoc, Nat.two_mul]
  have hc : ∀ {x : Entry} {p : Entry → Bool}, x ∈ rows.zipIdx.filter p → Within (l.magnitude * b) (cut l.magnitude i x.1) := fun hx =>
    cut_within hp (hb _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hx).1)))
  have h1 : Need.row s ∈ (made l.magnitude i rows).map (·.2) := by rw [made_needs ok, rowsOnly_some hs]; exact List.mem_map.mpr ⟨s, hm, rfl⟩
  obtain ⟨⟨rc, q⟩, h2, h3⟩ := List.mem_map.mp h1
  cases h3
  rw [e]
  unfold made at h2
  rcases List.mem_append.mp h2 with h2 | h2
  · rcases List.mem_append.mp h2 with h2 | h2 <;>
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp h2
      cases e; exact (hc hx).mono (Nat.le_add_right ..)
  · obtain ⟨x, hx, h2⟩ := List.mem_flatMap.mp h2
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h2
    have e2 := congrArg Prod.snd e
    have hx := hc hx
    have hy := hc hy
    unfold joined join at e2
    dsimp only at e2
    split at e2
    · cases e2
      have := ceil_within hp hx.2
      have := hy.2
      exact ⟨mem_plus hx.1 hy.1, by dsimp only; omega⟩
    · split at e2
      · cases e2
        have := ceil_within hp hy.2
        have := hx.2
        exact ⟨mem_plus hx.1 hy.1, by dsimp only; omega⟩
      · cases e2

/-- The bound after all links: `b` times twice each magnitude. -/
def grown (b : Nat) (ds : List Nat) : Nat := ds.foldl (fun b d => 2 * d * b) b

/-- **The rows of a chain**: in digits, each link adds at most one and those of its magnitude. -/
theorem chain_within : ∀ {n m : Nat} {rows out : List Row} (c : Chain n rows m out) {b : Nat}, (∀ r ∈ rows, Within b r) →
    b ≤ grown b c.magnitudes ∧ Throughout (Within (grown b c.magnitudes)) c
  | _, _, _, _, .done, _, h => ⟨Nat.le_refl _, h⟩
  | _, _, rows, _, .take i l ok suffice rest, b, h => by
    obtain ⟨hd, -, -⟩ := takeOutAny_ok ok
    have hp : 0 < l.magnitude := hd ▸ common_pos i rows
    obtain ⟨h1, h2⟩ := chain_within rest (link_within ok suffice h)
    have h3 : b ≤ 2 * l.magnitude * b := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hp)
    have h4 : b ≤ grown b (l.magnitude :: rest.magnitudes) := Nat.le_trans h3 h1
    exact ⟨h4, fun r hr => (h r hr).mono h4, h2⟩

end Cleap.Bridge.M88Size
