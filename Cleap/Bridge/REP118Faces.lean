import Cleap.Bridge.REP109Rest
import Cleap.Bridge.REP112Weigh

/-!
# Cleap.Bridge.REP118Faces: which parts of a table are tight, and their common order (step REP118)

doc/TASK-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22. A table for the fields `xs` has the surplus `rs` (step REP84).
Take only the tails over some of the fields, `ts`.

* **`keep_tight`**: with two fields or more this part is tight exactly if no list of `rs` lies over `ts`. `few_tight`: so
  each part with fewer fields than any list of `rs` is tight.
* `Line`: of the two orders of a pair of fields exactly one is there, and they have no cycle. **`Surplus.line`**: this holds
  if each list of `rs` has four fields or more. The table itself isn't tight.
* `Line.runs`, `Line.unique`: so there is one listing of all fields along which all pairs run. **`common_order`**: and each
  tight part has the same order. **`normal_parts`**: with other names for the fields, the same for the whole table, each tight
  part is in the normal form of step REP61. No part needs names of its own.
* For two lists `p` and `q`: `only`, `cross`, **`cross_tight`**: leave out one field that only `p` has and one that only
  `q` has. `cross_length`, `cross_nodup`: how many such parts there are. **`tight_covers`**: each tight part lies in one of
  these, or in the part without a common field. So no other tight part says more.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ts p q : List α}

/-! ## Tight parts -/

/-- **A part of the table is tight exactly if no list of the surplus lies in it.** -/
theorem keep_tight (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (ht : ts.Nodup) (hs : ∀ x ∈ ts, x ∈ xs)
    (h₂ : 2 ≤ ts.length) : Tight (keep ts ws) ts ↔ ∀ r ∈ rs, ¬ ∀ x ∈ r, x ∈ ts := by
  have hk := S.keep hn ht hs
  have none : keep ts rs = [] ↔ ∀ r ∈ rs, ¬ ∀ x ∈ r, x ∈ ts := by
    constructor
    · intro e r a b
      have : r ∈ keep ts rs := mem_keep.mpr ⟨a, b⟩
      rw [e] at this; cases this
    · intro h
      match e : keep ts rs with
      | [] => rfl
      | r :: _ =>
        have := mem_keep.mp (e ▸ List.mem_cons_self : r ∈ keep ts rs)
        exact (h r this.1 this.2).elim
  rw [← none]
  constructor
  · intro t
    have e := ((tight_iff ht h₂).mp t).2
    rw [hk.size ht h₂] at e
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_add_le_add_left e))
  · intro e
    rw [e] at hk
    exact (tight_iff_none ht h₂).mpr ⟨hk, mem_keep.mpr ⟨ho, nofun⟩⟩

/-- A part with fewer fields than each list of the surplus. -/
theorem few_tight (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (ht : ts.Nodup) (hs : ∀ x ∈ ts, x ∈ xs)
    (h₂ : 2 ≤ ts.length) (long : ∀ r ∈ rs, r.Nodup ∧ ts.length < r.length) : Tight (keep ts ws) ts :=
  (keep_tight S hn ho ht hs h₂).mpr fun r hr a =>
    Nat.not_lt.mpr (length_le_of_nodup (long r hr).1 a) (long r hr).2

/-! ## One order for all fields -/

/-- **The pairs of the table are a linear order of the fields.** -/
structure Line (ws : List (List α)) (xs : List α) : Prop where
  one : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ([x, y] ∈ ws ∨ [y, x] ∈ ws) ∧ ¬ ([x, y] ∈ ws ∧ [y, x] ∈ ws)
  trans : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, [x, y] ∈ ws → [y, z] ∈ ws → [x, z] ∈ ws

/-- Three different fields give a tight part, if each list of the surplus has four fields or more. -/
theorem three_tight (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length)
    {x y z : α} (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs) (n₁ : x ≠ y) (n₂ : x ≠ z) (n₃ : y ≠ z) :
    Tight (keep [x, y, z] ws) [x, y, z] :=
  few_tight S hn ho
    (List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim n₁ fun h => n₂ (List.mem_singleton.mp h),
      List.nodup_cons.mpr ⟨fun h => n₃ (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩)
    (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hy
      · exact List.mem_singleton.mp hv ▸ hz) (by decide : 2 ≤ 3) long

theorem two_mem {x y : α} (hx : x ∈ ts) (hy : y ∈ ts) : [x, y] ∈ keep ts ws ↔ [x, y] ∈ ws :=
  mem_keep.trans (and_iff_left fun _ hv => (List.mem_cons.mp hv).elim (· ▸ hx) fun h => List.mem_singleton.mp h ▸ hy)

/-- Two members of a tail with two fields are different. -/
theorem Surplus.pair_ne (S : Surplus ws xs rs) {x y : α} (h : [x, y] ∈ ws) : x ≠ y := fun e =>
  (List.nodup_cons.mp (S.nodup _ h)).1 (e ▸ List.mem_cons_self)

/-- **The pairs are a linear order**, if each list of the surplus has four fields or more. -/
theorem Surplus.line (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length) :
    Line ws xs := by
  have one : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ([x, y] ∈ ws ∨ [y, x] ∈ ws) ∧ ¬ ([x, y] ∈ ws ∧ [y, x] ∈ ws) :=
    fun x hx y hy ne => by
      have a : x ∈ [x, y] := List.mem_cons_self
      have b : y ∈ [x, y] := List.mem_cons_of_mem _ List.mem_cons_self
      have := (few_tight S hn ho (ts := [x, y])
        (List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
        (fun v hv => (List.mem_cons.mp hv).elim (· ▸ hx) fun h => List.mem_singleton.mp h ▸ hy) (Nat.le_refl 2)
        fun r hr => ⟨(long r hr).1, Nat.lt_of_succ_lt (long r hr).2⟩).one_way a b ne
      rwa [two_mem a b, two_mem b a] at this
  refine ⟨one, fun x hx y hy z hz hxy hyz => ?_⟩
  have n₁ := S.pair_ne hxy
  have n₃ := S.pair_ne hyz
  have n₂ : x ≠ z := by rintro rfl; exact (one x hx y hy n₁).2 ⟨hxy, hyz⟩
  have a : x ∈ [x, y, z] := List.mem_cons_self
  have b : y ∈ [x, y, z] := List.mem_cons_of_mem _ List.mem_cons_self
  have c : z ∈ [x, y, z] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (two_mem a c).mp ((three_tight S hn ho long hx hy hz n₁ n₂ n₃).trans ((two_mem a b).mpr hxy) ((two_mem b c).mpr hyz))

/-- The tail with three fields that goes with this order. -/
theorem Surplus.line_three (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws)
    (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length) {x y z : α} (hxy : [x, y] ∈ ws) (hyz : [y, z] ∈ ws) : [z, y, x] ∈ ws := by
  have hx := S.over _ hxy x List.mem_cons_self
  have hy := S.over _ hyz y List.mem_cons_self
  have hz := S.over _ hyz z (List.mem_cons_of_mem _ List.mem_cons_self)
  have n₁ := S.pair_ne hxy
  have a : x ∈ [x, y, z] := List.mem_cons_self
  have b : y ∈ [x, y, z] := List.mem_cons_of_mem _ List.mem_cons_self
  have c : z ∈ [x, y, z] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have n₂ : x ≠ z := by rintro rfl; exact ((S.line hn ho long).one x hx y hy n₁).2 ⟨hxy, hyz⟩
  exact (mem_keep.mp ((three_tight S hn ho long hx hy hz n₁ n₂ (S.pair_ne hyz)).three ((two_mem a b).mpr hxy)
    ((two_mem b c).mpr hyz))).1

/- The next three are step REP61's proofs. There they are about a tight table, but use only what `Line` says. -/

theorem Line.place_runs (h : Line ws xs) {x : α} (hx : x ∈ xs) : ∀ {ys : List α}, (∀ y ∈ ys, y ∈ xs) → x ∉ ys →
    Runs ws ys → Runs ws (place ws x ys)
  | [], _, _, _ => List.pairwise_cons.mpr ⟨nofun, .nil⟩
  | y :: ys, hs, hn, hr => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hr
    have hy := hs y List.mem_cons_self
    unfold place
    by_cases hxy : [x, y] ∈ ws
    · rw [ite_eq_left hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hr⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact h.trans x hx y hy z (hs z hz) hxy (h₁ z hz')
    · rw [ite_eq_right hxy]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h.place_runs hx (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun hx => hn (List.mem_cons_of_mem _ hx)) h₂⟩
      rcases List.mem_cons.mp ((place_perm ws x ys).mem_iff.mp hz) with rfl | hz
      · exact (h.one _ hx y hy fun e => hn (e ▸ List.mem_cons_self)).1.resolve_left hxy
      · exact h₁ z hz

/-- **All pairs run along one listing of the fields.** -/
theorem Line.runs (h : Line ws xs) : ∀ {ys : List α}, ys.Nodup → (∀ y ∈ ys, y ∈ xs) → Runs ws (arrange ws ys)
  | [], _, _ => .nil
  | y :: ys, hn, hs => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    have p := arrange_perm ws ys
    exact h.place_runs (hs y List.mem_cons_self) (fun z hz => hs z (List.mem_cons_of_mem _ (p.mem_iff.mp hz)))
      (fun h => hy (p.mem_iff.mp h)) (h.runs hn fun z hz => hs z (List.mem_cons_of_mem _ hz))

/-- **And along no other.** -/
theorem Line.unique (h : Line ws xs) : ∀ {ys zs : List α}, ys.Perm zs → (∀ y ∈ ys, y ∈ xs) → Runs ws ys → Runs ws zs →
    ys = zs
  | [], _, p, _, _, _ => (List.nil_perm.mp p).symm
  | _ :: _, [], p, _, _, _ => List.perm_nil.mp p
  | y :: ys, z :: zs, p, hs, hy, hz => by
    obtain ⟨y₁, y₂⟩ := List.pairwise_cons.mp hy
    obtain ⟨z₁, z₂⟩ := List.pairwise_cons.mp hz
    have e : y = z := by
      by_cases e : y = z
      · exact e
      have a := y₁ z ((List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm e))
      have b := z₁ y ((List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self)).resolve_left e)
      exact ((h.one y (hs y List.mem_cons_self) z (hs z (p.mem_iff.mpr List.mem_cons_self)) e).2 ⟨a, b⟩).elim
    subst e
    exact congrArg (y :: ·) (h.unique (List.perm_cons y |>.mp p) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) y₂ z₂)

/-- A part has the order of the whole. -/
theorem runs_keep (h : Runs ws xs) (hs : ts.Sublist xs) : Runs (keep ts ws) ts :=
  List.Pairwise.imp_of_mem (fun hx hy h => (two_mem hx hy).mpr h) (h.sublist hs)

/-- **One order for all tight parts.** There is one listing `ys` of the fields along which the pairs run. Take from it the
fields of any tight part: that is the listing of this part. -/
theorem common_order (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length) :
    ∃ ys : List α, ys.Perm xs ∧ Runs ws ys ∧ (∀ zs, zs.Perm xs → Runs ws zs → zs = ys) ∧
      ∀ ts, ts.Nodup → (∀ x ∈ ts, x ∈ xs) → Tight (keep ts ws) ts →
        ∀ us, us.Perm ts → (Runs (keep ts ws) us ↔ us = ys.filter fun x => decide (x ∈ ts)) := by
  have L := S.line hn ho long
  have p := arrange_perm ws xs
  have r := L.runs hn fun _ h => h
  refine ⟨arrange ws xs, p, r, fun zs hz h => L.unique (hz.trans p.symm) (fun y hy => hz.mem_iff.mp hy) h r,
    fun ts ht hs T us hu => ?_⟩
  have mem : ∀ x, x ∈ (arrange ws xs).filter (fun x => decide (x ∈ ts)) ↔ x ∈ ts := fun x => by
    rw [List.mem_filter, decide_eq_true_iff, p.mem_iff]
    exact ⟨And.right, fun h => ⟨hs x h, h⟩⟩
  have pt : ((arrange ws xs).filter fun x => decide (x ∈ ts)).Perm ts :=
    Extra.same_perm ht ((p.nodup_iff.mpr hn).sublist List.filter_sublist) mem
  have rt : Runs (keep ts ws) ((arrange ws xs).filter fun x => decide (x ∈ ts)) :=
    List.Pairwise.imp_of_mem (fun hx hy h => (two_mem ((mem _).mp hx) ((mem _).mp hy)).mpr h)
      (r.sublist List.filter_sublist)
  exact ⟨fun h => T.runs_unique (hu.trans pt.symm) (fun y hy => hu.mem_iff.mp hy) h rt, fun e => e ▸ rt⟩

/-- **One renaming brings all tight parts into normal form.** The names are those of step REP61 for the whole table, which
isn't tight itself. Each tight part has its pairs along the listing `xs` then. -/
theorem normal_parts (S : Surplus ws xs rs) (hn : xs.Nodup) (ho : [] ∈ ws) (hr : ∀ r ∈ rs, ∀ x ∈ r, x ∈ xs)
    (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length) :
    let vs := normal ws xs
    let ps := rs.map (List.map (rename ws xs))
    Surplus vs xs ps ∧ [] ∈ vs ∧ Runs vs xs ∧ vs.map (List.map (unname ws xs)) = ws ∧
      ∀ ts : List α, ts.Sublist xs → 2 ≤ ts.length → (∀ r ∈ ps, ¬ ∀ x ∈ r, x ∈ ts) →
        Tight (keep ts vs) ts ∧ Runs (keep ts vs) ts := by
  intro vs ps
  have p := arrange_perm ws xs
  have hf : ∀ x y, rename ws xs x = rename ws xs y → x = y := move_inj p hn
  have e : (arrange ws xs).map (rename ws xs) = xs := move_list p.length_eq (p.nodup_iff.mpr hn)
  have S' : Surplus vs xs ps := by
    have := S.map hn hr (f := rename ws xs) fun x _ y _ => hf x y
    have q : (xs.map (rename ws xs)).Perm xs := (p.symm.map _).trans (.of_eq e)
    exact ⟨this.nodup, fun w hw x hx => q.mem_iff.mp (this.over w hw x hx), fun m hm =>
      (this.all m (q.mem_iff.mpr hm)).trans (.append_left _ (Extra.same_perm (Extra.targets_nodup hn m)
        (Extra.targets_nodup (q.nodup_iff.mpr hn) m) fun u => by
          rw [Extra.mem_targets, Extra.mem_targets]
          exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr q.mem_iff Iff.rfl))))⟩
  have ho' : [] ∈ vs := List.mem_map.mpr ⟨[], ho, rfl⟩
  have R : Runs vs xs := by
    have : ((arrange ws xs).map (rename ws xs)).Pairwise fun x y => [x, y] ∈ vs :=
      List.pairwise_map.mpr (((S.line hn ho long).runs hn fun _ h => h).imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    rwa [e] at this
  refine ⟨S', ho', R, ?_, fun ts hs h₂ no => ⟨(keep_tight S' hn ho' (hn.sublist hs) (fun x hx => hs.subset hx) h₂).mpr no,
    runs_keep R hs⟩⟩
  show (ws.map _).map _ = ws
  rw [List.map_map]
  refine (List.map_congr_left fun w _ => ?_).trans (List.map_id ws)
  show (w.map _).map _ = w
  rw [List.map_map]
  exact (List.map_congr_left fun z _ => unname_rename ws hn z).trans (List.map_id w)

/-! ## Two lists -/

/-- The fields that `p` has and `q` hasn't. -/
def only (p q : List α) : List α := p.filter fun x => !decide (x ∈ q)

theorem mem_only {x : α} : x ∈ only p q ↔ x ∈ p ∧ x ∉ q := by
  rw [only, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem only_length : (common p q).length + (only p q).length = p.length := split_length ..

/-- The picks of a field that only `p` has and one that only `q` has. -/
def picks (p q : List α) : List (α × α) := (only p q).flatMap fun x => (only q p).map (x, ·)

theorem mem_picks {a : α × α} : a ∈ picks p q ↔ a.1 ∈ only p q ∧ a.2 ∈ only q p := by
  obtain ⟨x, y⟩ := a
  rw [picks, List.mem_flatMap]
  constructor
  · rintro ⟨x', hx, h⟩
    obtain ⟨y', hy, e⟩ := List.mem_map.mp h
    cases e
    exact ⟨hx, hy⟩
  · exact fun ⟨hx, hy⟩ => ⟨x, hx, List.mem_map_of_mem hy⟩

/-- The fields that are left, for each choice. -/
def cross (xs p q : List α) : List (List α) := (picks p q).map fun a => without a.1 (without a.2 xs)

/-- **There is one for each choice.** -/
theorem cross_length (xs p q : List α) : (cross xs p q).length = (only p q).length * (only q p).length := by
  rw [cross, List.length_map, picks]
  generalize only p q = a
  generalize only q p = b
  induction a with
  | nil => exact (Nat.zero_mul _).symm
  | cons x a ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_two {a b x : α} : x ∈ without a (without b xs) ↔ x ∈ xs ∧ x ≠ b ∧ x ≠ a := by
  rw [mem_without, mem_without, and_assoc]

/-- **And they differ.** -/
theorem cross_nodup (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) : (cross xs p q).Nodup := by
  have hc : (picks p q).Nodup := by
    unfold picks
    have hb : (only q p).Nodup := hq.sublist List.filter_sublist
    have ha : (only p q).Nodup := hp.sublist List.filter_sublist
    generalize only p q = a at ha
    generalize only q p = b at hb
    induction a with
    | nil => exact .nil
    | cons x a ih =>
      obtain ⟨hx, ha⟩ := List.nodup_cons.mp ha
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨nodup_map hb fun _ _ _ _ e => congrArg Prod.snd e, ih ha, fun c hc d hd e => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨y, hy, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
      cases e
      exact hx hy
  refine nodup_map hc fun a ha b hb e => ?_
  obtain ⟨a₁, a₂⟩ := mem_picks.mp ha
  obtain ⟨b₁, b₂⟩ := mem_picks.mp hb
  have gone : ∀ x ∈ xs, (x = a.2 ∨ x = a.1) ↔ (x = b.2 ∨ x = b.1) := fun x hx => by
    have h : x ∈ without a.1 (without a.2 xs) ↔ x ∈ without b.1 (without b.2 xs) := by rw [e]
    rw [mem_two, mem_two, and_iff_right hx, and_iff_right hx, ← not_or, ← not_or] at h
    exact Decidable.not_iff_not.mp h
  obtain ⟨a₁, n₁⟩ := mem_only.mp a₁
  obtain ⟨a₂, n₂⟩ := mem_only.mp a₂
  obtain ⟨_, m₁⟩ := mem_only.mp b₁
  obtain ⟨_, m₂⟩ := mem_only.mp b₂
  refine Prod.ext ?_ ?_
  · exact ((gone _ (op _ a₁)).mp (.inr rfl)).resolve_left fun h => m₂ (h ▸ a₁)
  · exact ((gone _ (oq _ a₂)).mp (.inl rfl)).resolve_right fun h => m₁ (h ▸ a₂)

theorem two_length (hn : xs.Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    (without a (without b xs)).length + 2 = xs.length := by
  have h₁ := without_length hn hb
  have h₂ := without_length (hn.sublist (List.filter_sublist (p := fun x => !decide (x = b)))) (mem_without.mpr ⟨ha, ne⟩)
  unfold without at *
  omega

/-- **Leave out one field that only `p` has, and one that only `q` has.** What is left is tight, with two fields less. -/
theorem cross_tight (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (ho : [] ∈ ws)
    (hp : ∀ x ∈ p, x ∈ xs) (hq : ∀ x ∈ q, x ∈ xs) :
    ∀ ts ∈ cross xs p q, ts.Nodup ∧ ts.length + 2 = xs.length ∧ Tight (keep ts ws) ts := fun ts h => by
  obtain ⟨⟨x, y⟩, hc, rfl⟩ := List.mem_map.mp h
  obtain ⟨hx, hy⟩ := mem_picks.mp hc
  obtain ⟨hx, nx⟩ := mem_only.mp hx
  obtain ⟨hy, ny⟩ := mem_only.mp hy
  have hd : (without x (without y xs)).Nodup := (hn.sublist List.filter_sublist).sublist List.filter_sublist
  have len := two_length hn (hp x hx) (hq y hy) fun e => nx (e ▸ hy)
  refine ⟨hd, len, (keep_tight S hn ho hd (fun v hv => (mem_two.mp hv).1) (show 2 ≤ (without x (without y xs)).length by omega)).mpr
    fun r hr a => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (mem_two.mp (a x hx)).2.2 rfl
  · cases List.mem_singleton.mp hr
    exact (mem_two.mp (a y hy)).2.1 rfl

/-- **These are all.** A part is tight exactly if it lacks a common field, or a field that only `p` has and one that only `q` has. So it
lies in the part without a common field, or in one of `cross`. -/
theorem tight_covers (S : Surplus ws xs [p, q]) (hn : xs.Nodup) (ho : [] ∈ ws) (ht : ts.Nodup) (hs : ∀ x ∈ ts, x ∈ xs)
    (h₂ : 2 ≤ ts.length) : Tight (keep ts ws) ts ↔
      (∃ m ∈ common p q, ∀ x ∈ ts, x ∈ without m xs) ∨ ∃ us ∈ cross xs p q, ∀ x ∈ ts, x ∈ us := by
  rw [keep_tight S hn ho ht hs h₂]
  have out : ∀ r : List α, (¬ ∀ x ∈ r, x ∈ ts) → ∃ x ∈ r, x ∉ ts := fun r h => Decidable.byContradiction fun no =>
    h fun x hx => Decidable.byContradiction fun nx => no ⟨x, hx, nx⟩
  constructor
  · intro h
    obtain ⟨x, hx, nx⟩ := out p (h p List.mem_cons_self)
    obtain ⟨y, hy, ny⟩ := out q (h q (List.mem_cons_of_mem _ List.mem_cons_self))
    have lack {m : α} (nm : m ∉ ts) : ∀ x ∈ ts, x ∈ without m xs := fun x hx =>
      mem_without.mpr ⟨hs x hx, fun e => nm (e ▸ hx)⟩
    by_cases a : x ∈ q
    · exact .inl ⟨x, mem_common.mpr ⟨hx, a⟩, lack nx⟩
    by_cases b : y ∈ p
    · exact .inl ⟨y, mem_common.mpr ⟨b, hy⟩, lack ny⟩
    · exact .inr ⟨without x (without y xs), List.mem_map.mpr ⟨(x, y), mem_picks.mpr ⟨mem_only.mpr ⟨hx, a⟩, mem_only.mpr ⟨hy, b⟩⟩, rfl⟩,
        fun z hz => mem_two.mpr ⟨hs z hz, fun e => ny (e ▸ hz), fun e => nx (e ▸ hz)⟩⟩
  · rintro (⟨m, hm, h⟩ | ⟨us, hu, h⟩) r hr a
    · obtain ⟨h₁, h₂⟩ := mem_common.mp hm
      have : m ∈ r := (List.mem_cons.mp hr).elim (· ▸ h₁) fun hr => List.mem_singleton.mp hr ▸ h₂
      exact (mem_without.mp (h m (a m this))).2 rfl
    · obtain ⟨⟨x, y⟩, hc, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hx, hy⟩ := mem_picks.mp hc
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (mem_two.mp (h x (a x (mem_only.mp hx).1))).2.2 rfl
      · cases List.mem_singleton.mp hr
        exact (mem_two.mp (h y (a y (mem_only.mp hy).1))).2.1 rfl

end Cleap.Trace.Obs.FieldsEnv.Rest
