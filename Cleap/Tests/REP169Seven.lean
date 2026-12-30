import Cleap.Bridge.REP169Table
import Cleap.Tests.REP162Bound

/-!
# Cleap.Tests.REP169Seven: what an actual table with 1,961 tails gives, and what 6,401 orders need (step REP169)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP169.md. This module uses
`Cleap.Bridge.REP169Table` as another study would.

* **`least`**: seven fields need 1,961 tails, whatever their names (step REP162A). **`firm`**: so of 1,961 none can be left out.
  `distinct`, `once`: none is there twice, the empty one included.
* **`three_vary`**: if each field is in some spare word, the presence of three fields or more varies.
* `Left`: what is known of a table with 1,961 tails. Either its four spare words are glued, or `Open` holds. **`left`**: any 1,961
  tails that pass are of this form, once they are clean.
* **`exact`**: seven fields need 6,401 orders **exactly if** no table for the fields `0` to `6` is `Left`. Whether that is so is open.
* Controls on four fields: `twice`, `empties`: a tail that is there twice, and three more empty tails. The condition holds and the spare words agree,
  but tails can be left out.
* **`five_odd`**: four spare words for each field that agree and are `Open`, although no four global rows show them. So `Open` alone excludes nothing.
-/

namespace Cleap.Tests.REP169

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Four
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides least_by)
open Cleap.Tests.REP63Seven (withSeven count)
open Extra (clean spare)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Tables with 1,961 tails -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- **Seven fields need 1,961 tails**, whatever their names. -/
theorem least (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) : 1961 ≤ ws.length := by
  refine Nat.lt_of_le_of_ne (REP140.least hx h₇ all h) fun e => ?_
  have M := clean_more (k := 3) h (e.symm.trans (by rw [h₇, REP62Six.low_seven]))
  obtain ⟨_, _, _, G, _⟩ := REP138B.surplus hx h₇ all M
  obtain ⟨_, _, _, _, K⟩ := REP140.left hx h₇ all M G
  exact REP162A.no_kind hx h₇ all K

/-- **Of 1,961 tails none can be left out.** -/
theorem firm (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 4 ws xs) : Firm ws xs :=
  h.firm fun us p => by
    have := least hx h₇ all p
    rw [h₇, REP62Six.low_seven]
    exact this

/-- So none is there twice. -/
theorem distinct (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 4 ws xs) : ws.Nodup :=
  (firm hx h₇ all h).distinct h.passes

/-- The empty tail is there, and once. -/
theorem once (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 4 ws xs) : ws.count [] = 1 :=
  Nat.le_antisymm (List.nodup_iff_count.mp (distinct hx h₇ all h) []) (List.count_pos_iff.mpr h.passes.1)

/-- **At least three presences vary**, if each field is in some spare word. A field that is in all of them has a tight face, and step
REP94 allows four of these. This holds for any number of spare words. -/
theorem three_vary {k : Nat} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More k ws xs)
    (some : ∀ x ∈ xs, ¬ Nowhere (spare ws xs) xs x) : 3 ≤ (xs.filter fun x => decide (Varies (spare ws xs) xs x)).length := by
  have P := parts_spare h hx (by omega)
  have six := FieldsEnv.split_length (fun x => decide (Varies (spare ws xs) xs x)) xs
  have := REP94.four hx h₇ all (hx.sublist List.filter_sublist) (ws := ws)
    (ms := xs.filter fun x => !decide (Varies (spare ws xs) xs x)) fun x hm => by
      obtain ⟨hm, no⟩ := List.mem_filter.mp hm
      have no := of_decide_eq_false (Bool.not_eq_true' .. |>.mp no)
      exact present_tight h hx (by omega) hm ((steady P no).resolve_left (some x hm))
  omega

/-- **The case that isn't glued yet**: each field is in some word, and the presence of three or more varies. All others are in all words. -/
structure Open (P : α → List (List α)) (xs : List α) : Prop where
  somewhere : ∀ x ∈ xs, ¬ Nowhere P xs x
  three : 3 ≤ (xs.filter fun x => decide (Varies P xs x)).length
  others : ∀ x ∈ xs, ¬ Varies P xs x → Everywhere P xs x

/-- **What is known of a table with 1,961 tails.** -/
structure Left (ws : List (List α)) (xs : List α) : Prop where
  more : More 4 ws xs
  firm : Firm ws xs
  distinct : ws.Nodup
  parts : Parts 4 (spare ws xs) xs
  /-- Some field is in no spare word, and then its own view has the four global words, which account for the surplus. -/
  either : (∃ x ∈ xs, Nowhere (spare ws xs) xs x ∧ Glues (spare ws xs) xs (spare ws xs x) ∧ Surplus ws xs (spare ws xs x)) ∨
    Open (spare ws xs) xs

theorem left_more (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : More 4 ws xs) : Left ws xs where
  more := h
  firm := firm hx h₇ all h
  distinct := distinct hx h₇ all h
  parts := parts_spare h hx (by omega)
  either := by
    have P := parts_spare h hx (by omega)
    by_cases c : ∃ x ∈ xs, Nowhere (spare ws xs) xs x
    · obtain ⟨x, hm, no⟩ := c
      exact .inl ⟨x, hm, no, absent_glues P hm no, (absent_glues P hm no).surplus h hx⟩
    · have some := fun x hm no => c ⟨x, hm, no⟩
      exact .inr ⟨some, three_vary hx h₇ all h some, fun x hm no => (steady P no).resolve_left (some x hm)⟩

/-- **Any 1,961 tails that pass**, once they are clean. -/
theorem left (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) (hl : ws.length = 1961) :
    Left (ws.map (clean xs)) xs :=
  left_more hx h₇ all (clean_more h (hl.trans (by rw [h₇, REP62Six.low_seven])))

end

/-! ## Other names for the fields -/

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}

omit [DecidableEq α] [DecidableEq β] in
/-- A list of names comes from a list of fields. -/
theorem back {xs : List α} : ∀ {t : List β}, (∀ y ∈ t, y ∈ xs.map f) → ∃ u : List α, u.map f = t ∧ ∀ x ∈ u, x ∈ xs
  | [], _ => ⟨[], rfl, nofun⟩
  | y :: t, h => by
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (h y List.mem_cons_self)
    obtain ⟨u, e', hu⟩ := back fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨x :: u, by rw [List.map_cons, e, e'], List.forall_mem_cons.mpr ⟨hx, hu⟩⟩

/-- **The condition doesn't depend on the names.** -/
theorem passes_map (hf : ∀ x y, f x = f y → x = y) {ws : List (List α)} {xs : List α} (h : Passes ws (wanted xs) xs) :
    Passes (ws.map (List.map f)) (wanted (xs.map f)) (xs.map f) := by
  refine ⟨List.mem_map.mpr ⟨[], h.1, rfl⟩, fun m hm t ht => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  obtain ⟨ht, c⟩ := List.mem_filter.mp ht
  obtain ⟨u, rfl, hu⟩ := back (of_mem_seqs ht)
  rw [List.length_map, List.length_map] at c
  have hd : u.Nodup := Bij.nodup_of_nodup_map (nodup_of_mem_seqs ht)
  exact (h.2 a ha u (List.mem_filter.mpr ⟨mem_seqs_of hd hu (length_le_of_nodup hd hu), c⟩)).map hf

end

/-! ## What 6,401 orders need -/

section
variable {c : Ty}

/-- The least number of tails that `k` fields need, if no table with 1,961 is left. -/
def bound (k : Nat) : Nat := if k = 7 then 1962 else low k

/-- **6,401 orders**, if no table for the fields `0` to `6` is `Left`. -/
theorem next_bound (h : (Leaf.all c).length = 7) (none : ∀ ws, ¬ Left ws (digits 7)) {F : List (Order c)} (hd : Decides F) :
    6401 ≤ F.length := by
  have := least_by (t := bound) (fun ws xs hx hp => ?_) hd
  · rwa [h, show total bound 7 = 6401 by decide +kernel] at this
  · unfold bound
    by_cases e : xs.length = 7
    · rw [ite_eq_left e]
      have all : ∀ x, x ∈ xs := fun x => Decidable.byContradiction fun no => by
        have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hx⟩) fun y _ => y.mem_all
        rw [List.length_cons, e, h] at this
        exact absurd this (by decide)
      refine Nat.lt_of_le_of_ne (least hx e all hp) fun e' => ?_
      -- Each field gets its place as a name.
      have lt (x : Leaf c) : Absent.pos x xs < 7 := by
        have := Absent.pos_list (s := 0) hx ▸ List.mem_map_of_mem (f := fun x => 0 + Absent.pos x xs) (all x)
        have := (List.mem_range'_1.mp this).2
        rwa [e, Nat.zero_add, Nat.zero_add] at this
      have p := passes_map (f := fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) (fun x y e =>
        Absent.pos_inj (all x) (all y) (congrArg Fin.val e)) hp
      have e : xs.map (fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) = digits 7 := by
        refine List.map_inj_right (f := Fin.val) (fun _ _ => Fin.eq_of_val_eq) |>.mp ?_
        rw [List.map_map]
        have := Absent.pos_list (s := 0) hx
        rw [e] at this
        refine Eq.trans (List.map_congr_left fun x _ => (Nat.zero_add _).symm) (this.trans ?_)
        decide
      rw [e] at p
      exact none _ (left (List.nodup_finRange 7) List.length_finRange List.mem_finRange p ((List.length_map _).trans e'.symm))
    · rw [ite_eq_right e]
      exact hp.length hx

/-- **Any tails that pass give orders that decide equality**, 4,439 more. -/
theorem orders (h : (Leaf.all c).length = 7) {ws : List (List (Fin 7))} (p : Passes ws (wanted (digits 7)) (digits 7)) :
    Decides (family (withSeven ws) c) ∧ (family (withSeven ws) c).length = ws.length + 4439 := by
  refine ⟨fun d e e' => (enough (family_meets fun k hk => ?_)).mp, count h⟩
  rcases Nat.lt_or_eq_of_le (h ▸ hk) with h' | rfl
  · match k, h' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact REP53Six.candidate_passes _ (by decide)
  · refine passes_iff.mpr ⟨p.1, fun m hm t ht => p.2 m hm t ?_⟩
    obtain ⟨ht, c⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨(by rw [show (digits 7).length = 7 from List.length_finRange]; exact ht),
      by rw [show (digits 7).length = 7 from List.length_finRange]; exact c⟩

/-- **The precise condition**: seven fields need 6,401 orders exactly if no table for the fields `0` to `6` is `Left`. -/
theorem exact (h : (Leaf.all c).length = 7) :
    (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔ ∀ ws, ¬ Left ws (digits 7) :=
  ⟨fun a ws L => by
    obtain ⟨hd, hl⟩ := orders h L.more.passes
    have := a _ hd
    rw [hl, L.more.size, show (digits 7).length = 7 from List.length_finRange, REP62Six.low_seven] at this
    exact absurd this (by decide), fun none _ => next_bound h none⟩

end

/-! ## Controls on four fields -/

/-- A table for four fields with 16 tails and four more, checked. -/
theorem more_of {ws : List (List (Fin 4))} (h : passes ws (wanted (digits 4)) (digits 4) = true ∧ ws.length = 20 ∧
    ws.all (fun w => decide w.Nodup) = true) : More 4 ws (digits 4) :=
  ⟨passes_iff.mp h.1, h.2.1, fun w hw => of_decide_eq_true (List.all_eq_true.mp h.2.2 w hw), fun _ _ x _ => List.mem_finRange x⟩

/-- A tail can be left out. -/
theorem loose_of {ws : List (List (Fin 4))} {v : List (Fin 4)} (hv : v ∈ ws)
    (h : passes (ws.erase v) (wanted (digits 4)) (digits 4) = true) : ¬ Firm ws (digits 4) := fun F => F v hv (passes_iff.mp h)

/-- Four more empty tails. -/
def emptyTable : List (List (Fin 4)) := [[], [], [], []] ++ REP61Six.four

/-- **Four empty tails too many**: no spare word has a field, and the four empty words are the global ones. But tails can be left out. -/
theorem empties : More 4 emptyTable (digits 4) ∧ (∀ x, Nowhere (spare emptyTable (digits 4)) (digits 4) x) ∧
    spare emptyTable (digits 4) 0 = [[], [], [], []] ∧ emptyTable.count [] = 5 ∧ ¬ Firm emptyTable (digits 4) :=
  ⟨more_of (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, loose_of (v := []) (by decide +kernel) (by decide +kernel)⟩

/-- Two tails that are there three times. -/
def twiceTable : List (List (Fin 4)) := [[3, 0, 1], [3, 0, 1], [0], [0]] ++ REP61Six.four

/-- **Repeated tails**: their copies are spare words, each as often. The field `2` is in none of them, so they are glued. But tails can be left out. -/
theorem twice : More 4 twiceTable (digits 4) ∧ REP140.alike (spare twiceTable (digits 4) 2) [[3, 0, 1], [3, 0, 1], [0], [0]] = true ∧
    Nowhere (spare twiceTable (digits 4)) (digits 4) 2 ∧ ¬ Firm twiceTable (digits 4) :=
  ⟨more_of (by decide +kernel), by decide +kernel, by decide +kernel, loose_of (v := [0]) (by decide +kernel) (by decide +kernel)⟩

/-- Step REP140's table with three absent words too many, and one more empty tail. -/
def mixedTable : List (List (Fin 4)) := [] :: REP140.apartTable

/-- **No field is nowhere**: here all four presences vary. -/
theorem mixed : More 4 mixedTable (digits 4) ∧ ∀ x, Varies (spare mixedTable (digits 4)) (digits 4) x :=
  ⟨more_of (by decide +kernel), by decide +kernel⟩

/-! ## `Open` alone excludes nothing -/

/-- Five words that each differ from `0123456` in one thing: a field is missing, or two neighbours are swapped. -/
def five : List (List (Fin 7)) :=
  [[1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 6, 5]]

/-- Without any field one of the five things can't be seen. This leaves four words. -/
def fiveViews (m : Fin 7) : List (List (Fin 7)) := (five.map (without m)).erase (without m (digits 7))

/-- What sees the five things: the answer is no in one word only. -/
def asked : List (Fin 7 × Fin 7) := [(0, 0), (1, 1), (2, 2), (3, 4), (5, 6)]

theorem five_parts : Parts 4 fiveViews (digits 7) := by
  have h : ((digits 7).all fun i => (digits 7).all fun j => REP139.alike ((fiveViews i).map (without j)) ((fiveViews j).map (without i))) =
      true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, fun m hm w hw x hx => ⟨List.mem_finRange x,
      (by decide +kernel : ∀ m ∈ digits 7, ∀ w ∈ fiveViews m, ∀ x ∈ w, x ≠ m) m hm w hw x hx⟩, fun i hi j hj _ =>
    REP139.alike_perm (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)⟩

theorem five_open : Open fiveViews (digits 7) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Two things that no row does both are done by as many rows as there are for each. -/
theorem count_apart {ρ : Type} {p q : ρ → Bool} : ∀ {rows : List ρ}, (∀ f ∈ rows, p f = true → q f = true → False) →
    rows.countP p + rows.countP q ≤ rows.countP fun f => p f || q f
  | [], _ => Nat.le_refl _
  | f :: rows, h => by
    have ih := count_apart fun g hg => h g (List.mem_cons_of_mem _ hg)
    have no := h f List.mem_cons_self
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases a : p f with
    | false => cases b : q f with
      | false => exact ih
      | true => exact Nat.succ_le_succ ih
    | true => cases b : q f with
      | false => exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add ..)) (Nat.succ_le_succ ih)
      | true => exact (no a b).elim

/-- If no row says no twice, there are at least as many rows as noes. -/
theorem noes {φ : Type} {rows : List (φ → Bool)} : ∀ {qs : List φ},
    (qs.Pairwise fun q r => rows.countP (fun f => !f q && !f r) = 0) → (qs.map fun q => rows.countP fun f => !f q).sum ≤
      rows.countP fun f => qs.any fun q => !f q
  | [], _ => Nat.zero_le _
  | q :: qs, h => by
    obtain ⟨h, hs⟩ := List.pairwise_cons.mp h
    rw [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left (noes hs) _) (count_apart fun f hf a b => ?_)
    obtain ⟨r, hr, b⟩ := List.any_eq_true.mp b
    exact Nat.not_lt_zero _ (h r hr ▸ List.countP_pos_iff.mpr ⟨f, hf, Bool.and_eq_true_iff.mpr ⟨a, b⟩⟩)

/-- **No global rows show these views**: each has one word for each of four things, but four rows can't have five. -/
theorem five_none (rows : List (Fin 7 × Fin 7 → Bool)) : ¬ Shows fiveViews (digits 7) rows := fun S => by
  -- What a view says, the rows say.
  have see (m : Fin 7) (q r : Fin 7 × Fin 7) (hq : Minority.Sees m q) (hr : Minority.Sees m r) :
      rows.countP (fun f => !f q && !f r) = (fiveViews m).countP fun w => !Minority.says q w && !Minority.says r w := by
    have := (S m (List.mem_finRange m) [q, r] (List.forall_mem_cons.mpr ⟨hq, List.forall_mem_cons.mpr ⟨hr, nofun⟩⟩)).countP_eq
      fun l => l.all (!·)
    rw [List.countP_map, List.countP_map] at this
    have e (a b : Bool) : [a, b].all (!·) = (!a && !b) := by cases a <;> cases b <;> rfl
    refine Eq.trans ?_ (this.symm.trans ?_)
    · exact List.countP_congr fun f _ => (e (f q) (f r)) ▸ Iff.rfl
    · exact List.countP_congr fun w _ => (e (Minority.says q w) (Minority.says r w)) ▸ Iff.rfl
  have pairs : ∀ q ∈ asked, ∀ r ∈ asked, ∃ m : Fin 7, Minority.Sees m q ∧ Minority.Sees m r ∧
      (fiveViews m).countP (fun w => !Minority.says q w && !Minority.says r w) = if q = r then 1 else 0 := by decide +kernel
  have count {q r : Fin 7 × Fin 7} (hq : q ∈ asked) (hr : r ∈ asked) :
      rows.countP (fun f => !f q && !f r) = if q = r then 1 else 0 :=
    have ⟨m, sq, sr, e⟩ := pairs q hq r hr
    (see m q r sq sr).trans e
  have one {q : Fin 7 × Fin 7} (hq : q ∈ asked) : rows.countP (fun f => !f q) = 1 := by
    have := count hq hq
    rw [ite_eq_left rfl] at this
    refine Eq.trans (List.countP_congr fun f _ => ?_) this
    rw [Bool.and_self]
  have apart : asked.Pairwise fun q r => rows.countP (fun f => !f q && !f r) = 0 :=
    (by decide : asked.Nodup).imp_of_mem fun hq hr ne => (count hq hr).trans (ite_eq_right ne)
  have := noes apart
  rw [List.map_congr_left (g := fun _ => 1) fun q hq => one hq] at this
  have four : rows.length = 4 := by
    have := (S 0 (List.mem_finRange 0) [] nofun).length_eq
    rw [List.length_map, List.length_map, five_parts.size 0 (List.mem_finRange 0)] at this
    exact this.symm
  exact absurd (Nat.le_trans this List.countP_le_length) (four ▸ by decide)

/-- **So agreement and `Open` don't give global words.** Only that these are the spare words of an actual table can exclude such views. -/
theorem five_odd : Parts 4 fiveViews (digits 7) ∧ Open fiveViews (digits 7) ∧ ¬ ∃ rs, Glues fiveViews (digits 7) rs :=
  ⟨five_parts, five_open, fun ⟨_, G⟩ => five_none _ (glues_shows G)⟩

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.parts_spare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.parts_spare
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.has_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.has_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.steady' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.steady
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.filter_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.filter_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.without_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.without_none
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.map_without_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.map_without_none
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.absent_glues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.absent_glues
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.glues_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.glues_shows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Four.present_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Four.present_tight
/-- info: 'Cleap.Tests.REP169.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.least
/-- info: 'Cleap.Tests.REP169.firm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.firm
/-- info: 'Cleap.Tests.REP169.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.distinct
/-- info: 'Cleap.Tests.REP169.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.once
/-- info: 'Cleap.Tests.REP169.three_vary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.three_vary
/-- info: 'Cleap.Tests.REP169.left_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.left_more
/-- info: 'Cleap.Tests.REP169.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.left
/-- info: 'Cleap.Tests.REP169.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.back
/-- info: 'Cleap.Tests.REP169.passes_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.passes_map
/-- info: 'Cleap.Tests.REP169.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.next_bound
/-- info: 'Cleap.Tests.REP169.orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.orders
/-- info: 'Cleap.Tests.REP169.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.exact
/-- info: 'Cleap.Tests.REP169.more_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.more_of
/-- info: 'Cleap.Tests.REP169.loose_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.loose_of
/-- info: 'Cleap.Tests.REP169.empties' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.empties
/-- info: 'Cleap.Tests.REP169.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.twice
/-- info: 'Cleap.Tests.REP169.mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.mixed
/-- info: 'Cleap.Tests.REP169.five_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.five_parts
/-- info: 'Cleap.Tests.REP169.five_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.five_open
/-- info: 'Cleap.Tests.REP169.count_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.count_apart
/-- info: 'Cleap.Tests.REP169.noes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.noes
/-- info: 'Cleap.Tests.REP169.five_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.five_none
/-- info: 'Cleap.Tests.REP169.five_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP169.five_odd

end Cleap.Tests.REP169
