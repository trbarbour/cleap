import Cleap.Tests.REP169Seven
import Cleap.Tests.REP171Two
import Cleap.Tests.REP172One
import Cleap.Tests.REP173Four
import Cleap.Tests.REP174Rows
import Cleap.Tests.REP175Four

/-!
# Cleap.Tests.REP175AJoin: what is left of a table with 1,961 tails for seven fields (step REP175A)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP175A.md. Steps REP169 to REP175 joined.

* `alike_of`: two presences that vary are cut differently (step REP171) or alike (step REP172). There is no third case.
* `lone_out`: the case that step REP172 leaves is excluded by step REP173.
* **`Remains`**: the three cases that aren't excluded. All four extra lists are absent, one of them is empty, or no four words give the
  spare ones.
* **`remains`**: any table of step REP169 is one of these. `tails`: so is any 1,961 tails that pass, once they are clean.
* **`exact`**: seven fields need 6,401 orders exactly if no table is left in these cases. Nothing here says that none is.
* `lengths`, `quads_left`, `countLeft`: how many lengths and patterns are left with four absent lists.
* Controls: `views_apart`: views that meet all that the third case says of views.
-/

namespace Cleap.Tests.REP175A

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Trace.Obs.FieldsEnv.Four (Parts Varies)
open Minority (Sees says)
open Extra (clean spare)
open Cleap.Tests.REP169 (Left Open)

set_option maxRecDepth 100000

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {P : α → List (List α)} {rs : List (List α)}

/-! ## The wording of the steps is the same -/

theorem anchors (h : Parts 4 P xs) : Anchors.Parts 4 P xs := ⟨h.size, h.nodup, h.over, h.agree⟩
theorem split (h : Parts 4 P xs) : Split.Parts 4 P xs := ⟨h.size, h.nodup, h.over, h.agree⟩
theorem fromRows (h : Parts 4 P xs) : FromRows.Parts 4 P xs := ⟨h.size, h.nodup, h.over, h.agree⟩

example : @Four.Varies = @Split.Varies := rfl
example : @Four.Shows = @Anchors.Shows ∧ @Four.Shows = @FromRows.Shows := ⟨rfl, rfl⟩

/-! ## Two presences -/

theorem says_there (x : α) (w : List α) : says (x, x) w = decide (x ∈ w) := ite_eq_left rfl

/-- A presence that varies does so in each view that has the field. -/
theorem vary_all (h : Parts 4 P xs) {x m : α} (v : Varies P xs x) (hm : m ∈ xs) (mx : m ≠ x) :
    (∃ u ∈ P m, x ∈ u) ∧ ∃ u ∈ P m, x ∉ u := by
  obtain ⟨n, hn, nx, ⟨u, hu, xu⟩, w, hw, xw⟩ := v
  obtain ⟨a, ha, ca⟩ := Split.carry (split h) hn hm hu
  obtain ⟨b, hb, cb⟩ := Split.carry (split h) hn hm hw
  exact ⟨⟨a, ha, (ca x nx mx).mpr xu⟩, b, hb, fun y => xw ((cb x nx mx).mp y)⟩

/-- **Two presences that vary differ in the sense of step REP171, or are alike in the sense of step REP172.** -/
theorem alike_of (h : Parts 4 P xs) {x y : α} (vx : Varies P xs x) (vy : Varies P xs y) (no : ¬ Anchors.Two P xs x y) :
    Split.Alike P xs x y := fun m hm mx my => by
  obtain ⟨⟨a, ha, xa⟩, b, hb, xb⟩ := vary_all h vx hm mx
  obtain ⟨⟨c, hc, yc⟩, d, hd, yd⟩ := vary_all h vy hm my
  have ne {x : α} {u v : List α} (hu : x ∈ u) (hv : x ∉ v) : says (x, x) u ≠ says (x, x) v := by
    rw [says_there, says_there, decide_eq_true hu, decide_eq_false hv]; exact Bool.noConfusion
  have same {w : List α} : says (x, x) w = says (y, y) w ↔ (x ∈ w ↔ y ∈ w) := by
    rw [says_there, says_there]; exact decide_eq_decide
  by_cases e : ∀ w ∈ P m, says (x, x) w = says (y, y) w
  · exact .inl fun w hw => same.mp (e w hw)
  by_cases o : ∀ w ∈ P m, says (x, x) w ≠ says (y, y) w
  · refine .inr fun w hw => ?_
    have n := fun s => o w hw (same.mpr s)
    exact ⟨fun hx hy => n ⟨fun _ => hy, fun _ => hx⟩, fun hy => Decidable.byContradiction fun hx =>
      n ⟨fun a => (hx a).elim, fun a => (hy a).elim⟩⟩
  refine (no ⟨m, hm, ⟨mx, mx⟩, ⟨my, my⟩, ⟨a, ha, b, hb, ne xa xb⟩, ⟨c, hc, d, hd, ne yc yd⟩, ?_, ?_⟩).elim
  · exact Decidable.byContradiction fun n => e fun w hw => Decidable.byContradiction fun c => n ⟨w, hw, c⟩
  · exact Decidable.byContradiction fun n => o fun w hw c => n ⟨w, hw, c⟩

/-! ## The case that views alone don't exclude -/

/-- **Step REP172's last case is excluded** by step REP173, for a table of any size. -/
theorem lone_out {k : Nat} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (M : More k ws xs) {T : α → List (List α)}
    {u : List α} (L : Split.Lone (spare ws xs) T xs u) : False :=
  REP173.no_single hx h₇ all (Present.over_spare hx M.passes) (fun w hw => ⟨M.nodup w hw, M.over w hw⟩) L.clean.1
    fun m hm => ⟨T m, L.rest m hm, fun t ht x hx ne => L.full m hm t ht x hx ne.symm⟩

/-- **Three of four global words don't have every field** (step REP173). -/
theorem few_full {k : Nat} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (M : More k ws xs) (G : Glues (spare ws xs) xs rs)
    {s : List α} {T : List (List α)} (p : rs.Perm (s :: T)) : ¬ ∀ t ∈ T, ∀ x ∈ xs, x ∈ t :=
  REP173.no_glued hx h₇ all (Present.over_spare hx M.passes) (fun w hw => ⟨M.nodup w hw, M.over w hw⟩)
    ⟨fun r hr => G.clean r (p.mem_iff.mpr hr), fun m hm => (G.gives m hm).trans (p.map _)⟩

/-! ## No four words -/

/-- **How the words can fail to exist.** Two presences are cut differently, and two questions `q` and `r` of one view get two yes from
the candidate of step REP171 as often as they don't from the words. With the presences and one more question they need every field. -/
structure Broken (P : α → List (List α)) (xs : List α) : Prop where
  none : ¬ ∃ rs, Glues P xs rs
  why : ∃ x ∈ xs, ∃ y ∈ xs, (Varies P xs x ∧ Varies P xs y ∧ Anchors.Two P xs x y) ∧ ∃ m ∈ xs, ∃ q r, (Sees m q ∧ Sees m r) ∧
    (P m).countP (fun w => says q w && says r w) ≠ (Anchors.glue₄ P xs x y).countP (fun t => t q && t r) ∧
    ∃ o, ∀ n ∈ xs, ∃ p ∈ [q, r, o, (x, x), (y, y)], ¬ Sees n p

/-- **Two presences that differ**: the words exist, or it is broken. -/
theorem two_presences (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (all : ∀ x, x ∈ xs) {x y : α} (vx : Varies P xs x)
    (vy : Varies P xs y) (D : Anchors.Two P xs x y) : (∃ rs, Glues P xs rs) ∨ Broken P xs := by
  have iff := Anchors.glued_iff (anchors h) hx h₇ D
  have ask (q : α × α) : q ∈ Anchors.asks xs := List.mem_flatMap.mpr ⟨q.1, all _, List.mem_map_of_mem (all q.2)⟩
  by_cases T : ∃ m ∈ xs, ∃ q ∈ Anchors.asks xs, ∃ r ∈ Anchors.asks xs, (Sees m q ∧ Sees m r) ∧
      (P m).countP (fun w => says q w && says r w) ≠ (Anchors.glue₄ P xs x y).countP fun t => t q && t r
  · obtain ⟨m, hm, q, _, r, _, s, bad⟩ := T
    refine .inr ⟨fun ⟨rs, G⟩ => bad (iff.mp ⟨_, Four.glues_shows G⟩ m hm q r s.1 s.2), x, all x, y, all y, ⟨vx, vy, D⟩, m, hm, q, r, s, bad, ?_⟩
    have c := Anchors.covers (anchors h) (Anchors.anchor_spec (anchors h) D) (Anchors.anchor_room (P := P) hx h₇ x y) hm s.1 s.2 bad
    rcases Anchors.anchor_eq (P := P) (xs := xs) [(x, x), (y, y)] with e | ⟨o, e⟩ <;> rw [e] at c
    · refine ⟨q, fun n hn => (c n hn).imp fun p ⟨hp, b⟩ => ⟨?_, b⟩⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .head _
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .tail _ (.head _)
        · exact .tail _ (.tail _ (.tail _ hp))
    · exact ⟨o, c⟩
  · obtain ⟨_, S⟩ := iff.mpr fun m hm q r mq mr => Decidable.byContradiction fun bad => T ⟨m, hm, q, ask q, r, ask r, ⟨mq, mr⟩, bad⟩
    exact .inl ⟨_, FromRows.rows_glue (fromRows h) S hx (by omega)⟩

/-- **Every table of step REP169 has four global words, or is broken.** -/
theorem words (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    (∃ rs, Glues (spare ws xs) xs rs) ∨ (Open (spare ws xs) xs ∧ Broken (spare ws xs) xs) := by
  rcases L.either with ⟨_, _, _, G, _⟩ | O
  · exact .inl ⟨_, G⟩
  have t := O.three
  have nd : (xs.filter fun x => decide (Varies (spare ws xs) xs x)).Nodup := hx.sublist List.filter_sublist
  match e : xs.filter (fun x => decide (Varies (spare ws xs) xs x)), t, nd with
  | r :: s :: z :: tl, _, nd =>
    have mem {a : α} (h : a ∈ r :: s :: z :: tl) : Varies (spare ws xs) xs a :=
      of_decide_eq_true (List.mem_filter.mp (e ▸ h : a ∈ xs.filter _)).2
    have vr := mem (.head _)
    by_cases c : ∃ x ∈ xs, Varies (spare ws xs) xs x ∧ Anchors.Two (spare ws xs) xs r x
    · obtain ⟨x, _, vx, D⟩ := c
      exact (two_presences L.parts hx (by omega) all vr vx D).imp_right (⟨O, ·⟩)
    · have n₁ := (List.nodup_cons.mp nd).1
      have n₂ := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      rcases Split.one_split (split L.parts) hx (by omega) (all r) (all s) (all z) (fun e => n₁ (e ▸ .head _))
        (fun e => n₁ (e ▸ .tail _ (.head _))) (fun e => n₂ (e ▸ .head _)) vr (mem (.tail _ (.head _))) (mem (.tail _ (.tail _ (.head _))))
        (fun x hx vx => alike_of L.parts vr vx fun D => c ⟨x, hx, vx, D⟩) with G | ⟨u, T, l, _⟩
      · exact .inl G
      · exact (lone_out hx h₇ all L.more l).elim

/-! ## What is left -/

/-- At least two lists of the pattern lack a field. -/
def twoShort (ms : List (List Bool)) : Bool := Nat.ble 2 ((rows 4 ms).filter fun r => !r.all id).length

/-- **The patterns that are left with four absent lists**: those of step REP175 without three lists that have every field. -/
def patterns : List (List (List Bool)) := REP175.absents.filter twoShort

/-- **The three cases that aren't excluded.** -/
inductive Remains (ws : List (List α)) (xs : List α) : Prop
  /-- Four words give the spare ones, and none of them is a tail. -/
  | absent (rs : List (List α)) (four : rs.length = 4) (glued : Glues (spare ws xs) xs rs) (extras : Extras ws xs rs)
    (none : ∀ a ∈ rs, a ∉ ws) (pattern : ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns)
  /-- Four words give the spare ones. One is empty, and the others are no tails. -/
  | empty (ss : List (List α)) (three : ss.length = 3) (glued : Glues (spare ws xs) xs ([] :: ss)) (extras : Extras ws xs ([] :: ss))
    (none : ∀ a ∈ ss, a ∉ ws) (pattern : ∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ REP175.empties)
    (lengths : sort (ss.map List.length) ∈ REP175.triples)
  /-- No four words give the spare ones. -/
  | broken (somewhere : Open (spare ws xs) xs) (broken : Broken (spare ws xs) xs)

theorem row_full {ys r : List α} : (row ys r).all id = true ↔ ∀ x ∈ ys, x ∈ r := by
  unfold row
  rw [List.all_map, List.all_eq_true]
  exact forall_congr' fun x => forall_congr' fun _ => decide_eq_true_iff

/-- The pattern of four global words has two short lists. -/
theorem two_short (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) {k : Nat} (M : More k ws xs)
    (G : Glues (spare ws xs) xs rs) (h₄ : rs.length = 4) {ys : List α} (e : ys.Perm xs) : twoShort (pattern ys rs) = true := by
  unfold twoShort
  rw [← h₄, rows_pattern, List.filter_map, List.length_map]
  have p : (rs.filter ((fun r => !r.all id) ∘ row ys) ++ rs.filter fun r => !((fun r => !r.all id) ∘ row ys) r).Perm rs :=
    List.filter_append_perm _ rs
  have full {t : List α} (ht : t ∈ rs.filter fun r => !((fun r => !r.all id) ∘ row ys) r) : ∀ x ∈ xs, x ∈ t := fun x hx => by
    have f : (!!(row ys t).all id) = true := (List.mem_filter.mp ht).2
    rw [Bool.not_not] at f
    exact row_full.mp f x (e.mem_iff.mpr hx)
  refine Nat.ble_eq.mpr (Nat.le_of_not_lt fun l => ?_)
  match a : rs.filter ((fun r => !r.all id) ∘ row ys), b : rs.filter (fun r => !((fun r => !r.all id) ∘ row ys) r) with
  | [], [] => rw [a, b] at p; rw [← p.length_eq] at h₄; cases h₄
  | [], t :: ts => rw [a, b] at p; exact few_full hx h₇ all M G p.symm fun u hu => full (b ▸ .tail _ hu)
  | [s], ts => rw [a, b] at p; exact few_full hx h₇ all M G p.symm fun u hu => full (b ▸ hu)
  | _ :: _ :: _, _ => rw [a] at l; exact absurd l (Nat.not_lt.mpr (Nat.le_add_left ..))

/-- **The join.** Each table that step REP169 leaves is in one of the three cases. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) : Remains ws xs := by
  rcases words hx h₇ all L with ⟨rs, G⟩ | ⟨O, B⟩
  · have E := extras L.more L.firm G hx (by omega)
    have h₄ : rs.length = 4 := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := xs) (by omega)
      exact ((L.parts.size x hx).symm.trans ((G.gives x hx).length_eq.trans (List.length_map _))).symm
    rcases REP175.four E hx h₇ all h₄ with ⟨no, ys, e, h⟩ | ⟨ss, p, h₃, no, h, l⟩
    · exact .absent rs h₄ G E no ⟨ys, e, List.mem_filter.mpr ⟨h, two_short hx h₇ all L.more G h₄ e⟩⟩
    · exact .empty ss h₃ ⟨fun r hr => G.clean r (p.mem_iff.mpr hr), fun m hm => (G.gives m hm).trans (p.map _)⟩ (E.perm p) no h l
  · exact .broken O B

/-- **For any 1,961 tails that pass**, without another premise. -/
theorem tails (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) (hl : ws.length = 1961) :
    Remains (ws.map (clean xs)) xs := remains hx h₇ all (REP169.left hx h₇ all h hl)

/-- **The lengths of four absent lists**, in any order: as in step REP175, and three of them don't have all seven fields. -/
theorem lengths {k : Nat} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (M : More k ws xs) {a b c d : List α}
    (G : Glues (spare ws xs) xs [a, b, c, d]) (E : Extras ws xs [a, b, c, d]) (no : [] ∉ [a, b, c, d]) :
    (∀ r ∈ [a, b, c, d], 3 ≤ r.length) ∧ a.length + b.length + c.length + d.length ≤ 25 ∧
      (d.length = 3 → a.length + b.length + c.length ≤ 17) ∧ (c.length = 3 → d.length = 3 → a.length + b.length ≤ 12) ∧
      ¬ (a.length = 7 ∧ b.length = 7 ∧ c.length = 7) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := REP175.lengths E no hx h₇ all
  refine ⟨h₁, h₂, h₃, h₄, fun ⟨ha, hb, hc⟩ => ?_⟩
  have full {r : List α} (hr : r ∈ [a, b, c, d]) (l : r.length = 7) (x : α) : x ∈ r :=
    (same_fields (G.clean r hr).1 (G.clean r hr).2 (Nat.le_of_eq (h₇.trans l.symm)) x).mp (all x)
  refine few_full hx h₇ all M G (s := d) (T := [a, b, c]) (List.perm_append_comm (l₁ := [a, b, c]) (l₂ := [d])) ?_
  exact List.forall_mem_cons.mpr ⟨fun x _ => full (.head _) ha x, List.forall_mem_cons.mpr
    ⟨fun x _ => full (.tail _ (.head _)) hb x, List.forall_mem_singleton.mpr fun x _ => full (.tail _ (.tail _ (.head _))) hc x⟩⟩

end

/-- **56 of 70 lengths are left** with four absent lists. Step REP175 left one more. -/
theorem quads_left : let left := REP175.quads.filter fun l => REP175.goodQuad l && !(Nat.beq l.2.2.1 7)
    left.length = 56 ∧ (REP175.quads.filter REP175.goodQuad).filter (!left.contains ·) = [(7, 7, 7, 4)] := by decide +kernel

/-- **How many patterns are left** with four absent lists: evaluated, and not a theorem. The kernel would need too much memory. No theorem
uses the number. -/
def countLeft : Nat := patterns.length

#guard countLeft = 18294

/-! ## What 6,401 orders need -/

/-- **Exactly what is missing.** Seven fields need 6,401 orders if and only if no table is left in one of the three cases. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) :
    (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔ ∀ ws, Left ws (digits 7) → ¬ Remains ws (digits 7) :=
  (REP169.exact h).trans ⟨fun no ws L => (no ws L).elim, fun no ws L =>
    no ws L (remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L)⟩

/-! ## Controls -/

/-- **Views can be broken**: step REP169's five odd words. So the third case can't be excluded by what is said of views alone. -/
theorem views_apart : Parts 4 REP169.fiveViews (digits 7) ∧ Open REP169.fiveViews (digits 7) ∧ Broken REP169.fiveViews (digits 7) := by
  refine ⟨REP169.five_parts, REP169.five_open, ?_⟩
  exact (two_presences REP169.five_parts (List.nodup_finRange 7) (by decide) List.mem_finRange (x := 0) (y := 1) (by decide +kernel)
    (by decide +kernel) REP171.five_presences.1).resolve_left REP169.five_odd.2.2

/-- The pattern that step REP175 leaves and this step excludes. -/
theorem three_full : let ms := List.replicate 4 [true, true, true, true] ++ List.replicate 3 [true, true, true, false]
    (fits 3 4 4 4 ms && apart (rows 4 ms) ms) = true ∧ twoShort ms = false := by decide +kernel

end Cleap.Tests.REP175A

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP175A.anchors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.anchors
/-- info: 'Cleap.Tests.REP175A.split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.split
/-- info: 'Cleap.Tests.REP175A.fromRows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.fromRows
/-- info: 'Cleap.Tests.REP175A.says_there' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.says_there
/-- info: 'Cleap.Tests.REP175A.vary_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.vary_all
/-- info: 'Cleap.Tests.REP175A.alike_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.alike_of
/-- info: 'Cleap.Tests.REP175A.lone_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.lone_out
/-- info: 'Cleap.Tests.REP175A.few_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.few_full
/-- info: 'Cleap.Tests.REP175A.two_presences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.two_presences
/-- info: 'Cleap.Tests.REP175A.words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.words
/-- info: 'Cleap.Tests.REP175A.row_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.row_full
/-- info: 'Cleap.Tests.REP175A.two_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.two_short
/-- info: 'Cleap.Tests.REP175A.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.remains
/-- info: 'Cleap.Tests.REP175A.tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.tails
/-- info: 'Cleap.Tests.REP175A.lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.lengths
/-- info: 'Cleap.Tests.REP175A.quads_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.quads_left
/-- info: 'Cleap.Tests.REP175A.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.exact
/-- info: 'Cleap.Tests.REP175A.views_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.views_apart
/-- info: 'Cleap.Tests.REP175A.three_full' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175A.three_full
