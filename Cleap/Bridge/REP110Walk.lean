import Cleap.Bridge.REP100Two
import Cleap.Bridge.REP95Walk

/-!
# Cleap.Bridge.REP110Walk: tables without some given tails, and a search for them (step REP110)

doc/TASK-LEAN-AFTER-1033.md; doc/DESIGN.md D24, D33, Q22. The words are tails, their letters the fields. A *demand* is a
letter `m` and a word `u` without it. A word *serves* it if it is `u` once `m` is taken out.

Step REP95 searches for tables without one word. Here any number of words `gone` can be absent, and they may be equal. Each
demand has one word of the table, and one more for each absent word that would serve it.

* **`Lacks`**: these tables. **`of_surplus`**: they come from the equations of step REP100. `of_surplus_five`: with five
  fields or more it needn't be assumed that no tail is there twice.
* `Lacks.within`, `map`, `mirror`, `swap`, `congr`: fewer letters, other names, all words backwards, another order.
* **`contexts`**, **`contexts_sound`**: the choices of enough words for each demand of an absent word. One of them is part of
  the table. If there are none, there is no table.
* `Fits`, **`walk_sound`**: step REP95's search from such a choice, by a certificate that nothing trusts, loses no table.
* `closed`, **`closed_sound`**: with the choices and a certificate for each, no table is left.
-/

namespace Cleap.Trace.Obs.FieldsEnv

section
variable {α : Type} [DecidableEq α]

/-- How many of the words serve the demand of `m` and `u`. -/
def serving (m : α) (u : List α) (ws : List (List α)) : Nat := (ws.filter fun v => decide (without m v = u)).length

/-- **A table without the words `gone`.** Each demand has one word, and one more for each absent word that serves it. -/
structure Lacks (ws gone : List (List α)) (xs : List α) : Prop where
  empty : [] ∈ ws
  distinct : ws.Nodup
  nodup : ∀ v ∈ ws, v.Nodup
  over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs
  absent : ∀ g ∈ gone, g ∉ ws
  quota : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → serving m u ws = 1 + serving m u gone

namespace Lacks

theorem serving_count {m : α} {u : List α} {ws : List (List α)} : serving m u ws = (ws.map (without m)).count u := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  exact congrArg _ (List.filter_congr fun v _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact beq_iff_eq.symm)

variable {ws gone : List (List α)} {xs ys : List α}

/-- **The equations of step REP100 give such a table**, if no tail is there twice. -/
theorem of_surplus (S : Rest.Surplus ws xs gone) (hn : xs.Nodup) (empty : [] ∈ ws) (distinct : ws.Nodup)
    (absent : ∀ g ∈ gone, g ∉ ws) : Lacks ws gone xs where
  empty := empty
  distinct := distinct
  nodup := S.nodup
  over := S.over
  absent := absent
  quota m hm u hu hs := by
    have one := (Extra.targets_nodup hn m).count (a := u)
    rw [ite_eq_left (Extra.mem_targets.mpr ⟨hu, hs⟩)] at one
    rw [serving_count, (S.all m hm).count_eq u, List.count_append, one, serving_count, Nat.add_comm]

/-- With five fields or more no tail is there twice if both lists are absent. -/
theorem of_surplus_five {p q : List α} (S : Rest.Surplus ws xs [p, q]) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length)
    (empty : [] ∈ ws) (hp : p ∉ ws) (hq : q ∉ ws) : Lacks ws [p, q] xs := by
  have both : ∀ g ∈ [p, q], g ∉ ws := fun g hg =>
    (List.mem_cons.mp hg).elim (· ▸ hp) fun hg => List.mem_singleton.mp hg ▸ hq
  refine of_surplus S hn empty (List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hv => ?_) both
  have hm : v ∈ ws := List.count_pos_iff.mp (Nat.lt_of_succ_lt hv)
  rcases Rest.twice_extra (S.twoMore hn (Nat.le_trans (by decide) h₅) empty) S hn h₅ hv with e | e
  · exact hp (e ▸ hm)
  · exact hq (e ▸ hm)

/-- **Fewer fields**: the tails for the fields `ys` lack the same tails, if `ys` has their fields. -/
theorem within (h : Lacks ws gone xs) (hs : ∀ y ∈ ys, y ∈ xs) : Lacks (keep ys ws) gone ys where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := h.distinct.sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  absent g hg hw := h.absent g hg (mem_keep.mp hw).1
  quota m hm u hu hi := by
    rw [← h.quota m (hs m hm) u hu fun x hx => ⟨hs x (hi x hx).1, (hi x hx).2⟩]
    unfold serving keep
    rw [List.filter_filter]
    refine congrArg _ (List.filter_congr fun v _ => ?_)
    by_cases e : without m v = u
    · rw [decide_eq_true e, Bool.true_and, List.all_eq_true]
      intro x hx
      by_cases c : x = m
      · exact decide_eq_true (c ▸ hm)
      · exact decide_eq_true (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
    · rw [decide_eq_false e, Bool.false_and]

/-- Only which fields there are counts, not how they are listed. -/
theorem congr (h : Lacks ws gone xs) (e : ∀ x, x ∈ xs ↔ x ∈ ys) : Lacks ws gone ys where
  empty := h.empty
  distinct := h.distinct
  nodup := h.nodup
  over v hv x hx := (e x).mp (h.over v hv x hx)
  absent := h.absent
  quota m hm u hu hs := h.quota m ((e m).mpr hm) u hu fun x hx => ⟨(e x).mpr (hs x hx).1, (hs x hx).2⟩

/-- The order of the absent tails doesn't count. -/
theorem perm {gone' : List (List α)} (h : Lacks ws gone xs) (p : gone.Perm gone') : Lacks ws gone' xs :=
  { h with
    absent := fun g hg => h.absent g (p.mem_iff.mpr hg)
    quota := fun m hm u hu hs => (h.quota m hm u hu hs).trans (congrArg _ (p.filter _).length_eq) }

/-- **The two absent tails change places.** -/
theorem swap {p q : List α} (h : Lacks ws [p, q] xs) : Lacks ws [q, p] xs := h.perm (.swap ..)

theorem serving_reverse {m : α} {u : List α} : serving m u (ws.map List.reverse) = serving m u.reverse ws := by
  unfold serving
  rw [List.filter_map, List.length_map]
  refine congrArg _ (List.filter_congr fun v _ => ?_)
  show decide (without m v.reverse = u) = _
  rw [Bij.without_reverse]
  exact decide_eq_decide.mpr ⟨fun e => by rw [← e, List.reverse_reverse], fun e => by rw [e, List.reverse_reverse]⟩

/-- **All tails read backwards.** -/
theorem mirror (h : Lacks ws gone xs) : Lacks (ws.map List.reverse) (gone.map List.reverse) xs where
  empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.reverse_inj.mp e
  nodup _ h' := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact Bij.nodup_back.mpr (h.nodup v hv)
  over _ h' x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact h.over v hv x (List.mem_reverse.mp hx)
  absent _ hg₀ hw := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg (List.reverse_inj.mp e ▸ hv)
  quota m hm u hu hs := by
    rw [serving_reverse, serving_reverse]
    exact h.quota m hm u.reverse (Bij.nodup_back.mpr hu) fun x hx => hs x (List.mem_reverse.mp hx)

theorem serving_map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) {m : α} {u : List α} :
    serving (f m) (u.map f) (ws.map (List.map f)) = serving m u ws := by
  unfold serving
  rw [List.filter_map, List.length_map]
  refine congrArg _ (List.filter_congr fun v _ => ?_)
  show decide (without (f m) (v.map f) = u.map f) = _
  rw [without_map hf]
  exact decide_eq_decide.mpr (List.map_inj_right fun _ _ => hf _ _)

/-- **Other names for the fields.** -/
theorem map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) (h : Lacks ws gone xs) :
    Lacks (ws.map (List.map f)) (gone.map (List.map f)) (xs.map f) where
  empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.map_inj_right (fun _ _ => hf _ _) |>.mp e
  nodup _ hv₀ := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact nodup_map (h.nodup v hv) fun x _ y _ => hf x y
  over _ hv₀ _ hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.over v hv y hy)
  absent _ hg₀ hw := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg ((List.map_inj_right fun _ _ => hf _ _).mp e ▸ hv)
  quota _ hm₀ u hu hs := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨v, rfl⟩ : ∃ v : List α, v.map f = u := by
      clear hu
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons x u ih =>
        obtain ⟨v, rfl⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs x List.mem_cons_self).1
        exact ⟨y :: v, rfl⟩
    rw [serving_map hf, serving_map hf]
    refine h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := hs _ (List.mem_map_of_mem hx)
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h₁
    exact ⟨hf _ _ e ▸ hy, fun e => h₂ (congrArg f e)⟩

theorem each (h : Lacks ws gone xs) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) :
    ∃ v ∈ ws, without m v = u := by
  have q := h.quota m hm u hu hs
  unfold serving at q
  match e : ws.filter fun v => decide (without m v = u) with
  | [] => rw [e, List.length_nil] at q; omega
  | v :: _ =>
    have := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ ws.filter fun v => decide (without m v = u))
    exact ⟨v, this.1, of_decide_eq_true this.2⟩

/-- Some words of the table, each once, serve no demand more often than the table does. -/
theorem most (h : Lacks ws gone xs) {G : List (List α)} (hG : G.Nodup) (hs : ∀ v ∈ G, v ∈ ws) {m : α} (hm : m ∈ xs)
    {u : List α} (hu : u.Nodup) (hi : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) : serving m u G ≤ 1 + serving m u gone :=
  h.quota m hm u hu hi ▸ length_le_of_nodup (hG.sublist List.filter_sublist) fun x hx =>
    List.mem_filter.mpr ⟨hs x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩

/-- Only one word serves a demand that no absent word serves. -/
theorem once (h : Lacks ws gone xs) {m : α} (hm : m ∈ xs) {v v' : List α} (hv : v ∈ ws) (hv' : v' ∈ ws)
    (e : without m v = without m v') (ne : ∀ g ∈ gone, without m g ≠ without m v) : v = v' := by
  refine Decidable.byContradiction fun c => ?_
  have le := h.most (G := [v, v']) (List.nodup_cons.mpr ⟨fun h => c (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩)
    (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hv) fun hx => List.mem_singleton.mp hx ▸ hv') hm
    (without_nodup (h.nodup v hv)) (without_over (h.over v hv))
  have z : serving m (without m v) gone = 0 := List.length_eq_zero_iff.mpr <| by
    match f : gone.filter fun g => decide (without m g = without m v) with
    | [] => rfl
    | g :: _ =>
      have := List.mem_filter.mp (f ▸ List.mem_cons_self : g ∈ gone.filter fun g => decide (without m g = without m v))
      exact (ne g this.1 (of_decide_eq_true this.2)).elim
  have two : serving m (without m v) [v, v'] = 2 := by
    unfold serving
    rw [List.filter_cons, List.filter_cons, ite_eq_left (decide_eq_true rfl), ite_eq_left (decide_eq_true e.symm)]
    rfl
  omega

/-- **One absent tail**: this is the table of step REP74. -/
theorem single {w : List α} : Lacks ws [w] xs ↔ Surplus ws w xs := by
  have e {m : α} {u : List α} : 1 + serving m u [w] = if u = without m w then 2 else 1 := by
    unfold serving
    rw [List.filter_cons]
    by_cases c : u = without m w
    · rw [ite_eq_left c, ite_eq_left (decide_eq_true c.symm)]; rfl
    · rw [ite_eq_right c, ite_eq_right fun h => c (of_decide_eq_true h).symm]; rfl
  exact ⟨fun h => ⟨h.empty, h.distinct, h.nodup, h.over, h.absent w List.mem_cons_self, fun m hm u hu hs =>
      (h.quota m hm u hu hs).trans e⟩,
    fun h => ⟨h.empty, h.distinct, h.nodup, h.over, fun _ hg => List.mem_singleton.mp hg ▸ h.absent, fun m hm u hu hs =>
      (h.quota m hm u hu hs).trans e.symm⟩⟩

end Lacks
end

namespace Pairs

open Absent (Word era same era_eq same_iff)
open Reuse (Setup inserts push mask_bit lor_bit land_zero one_bit Holds)
open Missing (start start_bit asks_all shared)

/-! ## The choices for the demands of the absent words -/

/-- How many of the words serve the demand of `m` and `u`, for the kernel. -/
def among (m : Nat) (u : Word) : List Word → Nat
  | [] => 0
  | v :: G => bif same (era m v) u then Nat.succ (among m u G) else among m u G

/-- Whether `p` can be there together with the words `G`: no demand is served too often. -/
def goes (xs : List Nat) (gone : List Word) (p : Word) (G : List Word) : Bool :=
  xs.all fun m => Nat.ble (among m (era m p) G) (among m (era m p) gone)

/-- The words `G` and `p`, if they can be there together. -/
def put (xs : List Nat) (gone : List Word) (p : Word) (G : List Word) : Option (List Word) :=
  bif G.any (same p) then some G else bif goes xs gone p G then some (p :: G) else none

/-- The same for some words. -/
def puts (xs : List Nat) (gone : List Word) : List Word → List Word → Option (List Word)
  | [], G => some G
  | p :: ps, G => match put xs gone p G with
    | none => none
    | some G => puts xs gone ps G

/-- All choices of `k` members. -/
def picks {β : Type} : Nat → List β → List (List β)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (picks k xs).map (x :: ·) ++ picks (k + 1) xs

/-- The words for a demand, without the words `no`. -/
def servers (no : List Word) (m : Nat) (u : Word) : List Word := (u :: inserts m u).filter fun p => !no.any (same p)

/-- The words `G` with enough words for the demand that `g` serves with `m`, in all ways that fit. -/
def grow (xs : List Nat) (no gone : List Word) (g : Word) (m : Nat) (G : List Word) : List (List Word) :=
  (picks (Nat.succ (among m (era m g) gone)) (servers no m (era m g))).filterMap fun ps => puts xs gone ps G

/-- **All ways for some demands**, from one of the lists `Gs`. Each demand is an absent word and a letter. -/
def contexts (xs : List Nat) (no gone : List Word) : List (Word × Nat) → List (List Word) → List (List Word)
  | [], Gs => Gs
  | (g, m) :: ds, Gs => contexts xs no gone ds (Gs.flatMap (grow xs no gone g m))

/-- The demands of the absent words. -/
def asked (xs : List Nat) (gone : List Word) : List (Word × Nat) := xs.flatMap fun m => gone.map fun g => (g, m)

/-- Each demand of an absent word has all its words. -/
def enough (xs : List Nat) (gone G : List Word) : Bool :=
  gone.all fun g => xs.all fun m => Nat.blt (among m (era m g) gone) (among m (era m g) G)

/-- Some words of the table, each once. -/
structure Part (ws G : List Word) : Prop where
  nodup : G.Nodup
  sub : ∀ v ∈ G, v ∈ ws

theorem among_eq {m : Nat} {u : Word} : ∀ {G : List Word}, among m u G = serving m u G
  | [] => rfl
  | v :: G => by
    unfold among serving
    rw [List.filter_cons]
    cases c : same (era m v) u with
    | true =>
      have c := same_iff.mp c
      rw [era_eq] at c
      rw [ite_eq_left (decide_eq_true c), Bool.cond_true, among_eq]; rfl
    | false =>
      have c' : without m v ≠ u := fun e => by rw [same_iff.mpr ((era_eq ..).trans e)] at c; cases c
      rw [ite_eq_right fun h => c' (of_decide_eq_true h), Bool.cond_false, among_eq]; rfl

theorem mem_picks {β : Type} [DecidableEq β] : ∀ {k : Nat} {l P : List β}, P.Nodup → (∀ x ∈ P, x ∈ l) → P.length = k →
    ∃ t ∈ picks k l, ∀ x ∈ t, x ∈ P
  | 0, _, _, _, _, _ => ⟨[], by unfold picks; exact List.mem_cons_self, nofun⟩
  | _ + 1, [], P, _, hs, hl => by
    match P, hl with
    | p :: _, _ => exact nomatch hs p List.mem_cons_self
  | k + 1, x :: l, P, hn, hs, hl => by
    unfold picks
    by_cases c : x ∈ P
    · have p := Extra.take_out c
      have hn' := List.nodup_cons.mp (p.nodup_iff.mp hn)
      obtain ⟨t, ht, h⟩ := mem_picks (k := k) (l := l) hn'.2 (fun y hy =>
        (List.mem_cons.mp (hs y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy)))).resolve_left fun e => hn'.1 (e ▸ hy))
        (Nat.succ.inj (p.length_eq.symm.trans hl))
      exact ⟨x :: t, List.mem_append.mpr (.inl (List.mem_map_of_mem ht)), fun y hy => (List.mem_cons.mp hy).elim (· ▸ c)
        fun hy => p.mem_iff.mpr (List.mem_cons_of_mem _ (h y hy))⟩
    · obtain ⟨t, ht, h⟩ := mem_picks (k := k + 1) (l := l) hn (fun y hy =>
        (List.mem_cons.mp (hs y hy)).resolve_left fun e => c (e ▸ hy)) hl
      exact ⟨t, List.mem_append.mpr (.inr ht), h⟩

section
variable {ws gone no : List Word} {xs : List Nat} (S : Lacks ws gone xs)
include S

theorem goes_sound {G : List Word} (P : Part ws G) {p : Word} (hp : p ∈ ws) (new : p ∉ G) : goes xs gone p G = true := by
  refine List.all_eq_true.mpr fun m hm => Nat.ble_eq_true_of_le ?_
  have le := S.most (G := p :: G) (List.nodup_cons.mpr ⟨new, P.nodup⟩)
    (fun v hv => (List.mem_cons.mp hv).elim (· ▸ hp) (P.sub v)) hm (without_nodup (S.nodup p hp)) (without_over (S.over p hp))
  have e : serving m (without m p) (p :: G) = serving m (without m p) G + 1 := by
    unfold serving; rw [List.filter_cons, ite_eq_left (decide_eq_true rfl)]; rfl
  rw [era_eq, among_eq, among_eq]
  omega

theorem put_sound {G : List Word} (P : Part ws G) {p : Word} (hp : p ∈ ws) : ∃ G', put xs gone p G = some G' ∧ Part ws G' := by
  unfold put
  cases c : G.any (same p) with
  | true => exact ⟨G, rfl, P⟩
  | false =>
    have new : p ∉ G := fun h => by rw [List.any_eq_true.mpr ⟨p, h, same_iff.mpr rfl⟩] at c; cases c
    rw [goes_sound S P hp new]
    exact ⟨p :: G, rfl, List.nodup_cons.mpr ⟨new, P.nodup⟩, fun v hv => (List.mem_cons.mp hv).elim (· ▸ hp) (P.sub v)⟩

theorem puts_sound : ∀ {ps G : List Word}, Part ws G → (∀ p ∈ ps, p ∈ ws) → ∃ G', puts xs gone ps G = some G' ∧ Part ws G'
  | [], G, P, _ => ⟨G, rfl, P⟩
  | p :: ps, G, P, h => by
    obtain ⟨G₁, e, P₁⟩ := put_sound S P (h p List.mem_cons_self)
    unfold puts
    rw [e]
    exact puts_sound P₁ fun q hq => h q (List.mem_cons_of_mem _ hq)

variable (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ xs) (hno : ∀ v ∈ no, v ∉ ws)
include hg hno

theorem grow_sound {G : List Word} (P : Part ws G) {g : Word} (h : g ∈ gone) {m : Nat} (hm : m ∈ xs) :
    ∃ G' ∈ grow xs no gone g m G, Part ws G' := by
  have q := S.quota m hm (without m g) (without_nodup (hg g h).1) (without_over (hg g h).2)
  obtain ⟨t, ht, hs⟩ := mem_picks (l := servers no m (without m g))
    (S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = without m g)))) (fun v hv => by
      obtain ⟨hv, e⟩ := List.mem_filter.mp hv
      refine List.mem_filter.mpr ⟨of_decide_eq_true e ▸ Reuse.mem_inserts (S.nodup v hv), ?_⟩
      cases c : no.any (same v) with
      | false => rfl
      | true =>
        obtain ⟨x, hx, e⟩ := List.any_eq_true.mp c
        exact (hno x hx (same_iff.mp e ▸ hv)).elim) (q.trans (Nat.add_comm ..))
  obtain ⟨G', e, P'⟩ := puts_sound S P fun p hp => (List.mem_filter.mp (hs p hp)).1
  refine ⟨G', List.mem_filterMap.mpr ⟨t, ?_, e⟩, P'⟩
  rw [era_eq, among_eq]
  exact ht

/-- **Each table has all words of one of the choices.** -/
theorem contexts_sound : ∀ {ds : List (Word × Nat)} {Gs : List (List Word)}, (∀ d ∈ ds, d.1 ∈ gone ∧ d.2 ∈ xs) →
    (∃ G ∈ Gs, Part ws G) → ∃ G ∈ contexts xs no gone ds Gs, Part ws G
  | [], _, _, h => h
  | (g, m) :: ds, Gs, hd, ⟨G, hG, P⟩ => by
    obtain ⟨h, hm⟩ := hd _ List.mem_cons_self
    obtain ⟨G', hG', P'⟩ := grow_sound S hg hno P h hm
    exact contexts_sound (ds := ds) (fun d h => hd d (List.mem_cons_of_mem _ h)) ⟨G', List.mem_flatMap.mpr ⟨G, hG, hG'⟩, P'⟩

end

theorem mem_asked {xs : List Nat} {gone : List Word} : ∀ d ∈ asked xs gone, d.1 ∈ gone ∧ d.2 ∈ xs := fun d hd => by
  obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
  exact ⟨hg, hm⟩

/-! ## The search -/

/-- What a state says about the table `ws`. -/
structure Fits (Z : Setup) (ws gone : List Word) (s : Nat) : Prop where
  /-- Each word of the table is there, or shares no bit with the state. -/
  word : ∀ v ∈ Z.words, v ∈ ws → Holds Z s v ∨ ∀ b, s.testBit b = true → (Z.mask v).testBit b = true → False
  /-- What is there is a word of the table, with all its bits. -/
  there : ∀ v ∈ Z.words, Holds Z s v →
    v ∈ ws ∧ ∀ m ∈ Z.xs, Z.asksBut m v = true → s.testBit (Z.code (m :: without m v)) = true
  /-- The demands of the absent words are served. -/
  shut : ∀ g ∈ gone, ∀ m ∈ Z.xs, s.testBit (Z.code (m :: without m g)) = true

section
variable {Z : Setup} (G : Z.Good) {ws gone : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)
include G S

theorem in_words (hl : Z.xs.length ≤ Z.long) {v : Word} (hv : v ∈ ws) : v ∈ Z.words :=
  G.all v (S.nodup v hv) (S.over v hv) (Nat.le_trans (length_le_of_nodup (S.nodup v hv) (S.over v hv)) hl)

include hl

/-- **The start**: with enough words for each demand of an absent word. -/
theorem fits_start (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {C : List Word} (P : Part ws C)
    (h : enough Z.xs gone C = true) : Fits Z ws gone (start Z.mask C) := by
  have inw {v : Word} (hv : v ∈ ws) := in_words G S hl hv
  have many {g : Word} (h' : g ∈ gone) {m : Nat} (hm : m ∈ Z.xs) :
      serving m (without m g) gone < serving m (without m g) C := by
    have := Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h g h') m hm)
    rwa [era_eq, among_eq, among_eq] at this
  have full {g : Word} (h' : g ∈ gone) {m : Nat} (hm : m ∈ Z.xs) {v : Word} (hv : v ∈ ws) (e : without m v = without m g) :
      v ∈ C := Decidable.byContradiction fun c => by
    have le := S.most (G := v :: C) (List.nodup_cons.mpr ⟨c, P.nodup⟩)
      (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hv) (P.sub x)) hm (without_nodup (hg g h').1) (without_over (hg g h').2)
    have e : serving m (without m g) (v :: C) = serving m (without m g) C + 1 := by
      unfold serving; rw [List.filter_cons, ite_eq_left (decide_eq_true e)]; rfl
    have := many h' hm
    omega
  have bits {v : Word} (hv : v ∈ C) {m : Nat} (hm : m ∈ Z.xs) :
      (start Z.mask C).testBit (Z.code (m :: without m v)) = true :=
    start_bit.mpr ⟨v, hv, mask_bit.mpr (.inr ⟨m, hm, asks_all hl hm (S.nodup v (P.sub v hv)) (S.over v (P.sub v hv)), rfl⟩)⟩
  refine ⟨fun v mv hv => ?_, fun v mv hv => ?_, fun g h' m hm => ?_⟩
  · by_cases c : v ∈ C
    · exact .inl (start_bit.mpr ⟨v, c, mask_bit.mpr (.inl rfl)⟩)
    · refine .inr fun b hb hb' => c ?_
      obtain ⟨u, hu, hb⟩ := start_bit.mp hb
      by_cases e : u = v
      · exact e ▸ hu
      · obtain ⟨m, hm, _, e'⟩ := shared G (inw (P.sub u hu)) mv e hb hb'
        by_cases c' : ∃ g ∈ gone, without m g = without m u
        · obtain ⟨g, h', c'⟩ := c'
          exact full h' hm hv (e'.symm.trans c'.symm)
        · exact (e (S.once hm (P.sub u hu) hv e' fun g h' e => c' ⟨g, h', e⟩)).elim
  · obtain ⟨u, hu, hb⟩ := start_bit.mp hv
    obtain rfl := Reuse.own_bit G mv (inw (P.sub u hu)) hb
    exact ⟨P.sub v hu, fun m hm _ => bits hu hm⟩
  · have := many h' hm
    unfold serving at this
    match e : C.filter fun v => decide (without m v = without m g) with
    | [] => rw [e] at this; exact (Nat.not_lt_zero _ this).elim
    | v :: _ =>
      have hv := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ C.filter fun v => decide (without m v = without m g))
      exact of_decide_eq_true hv.2 ▸ bits hv.1 hm

omit hl in
/-- A word of the table that shares no bit with the state can be added. -/
theorem Fits.add {s : Nat} (h : Fits Z ws gone s) {u : Word} (mu : u ∈ Z.words) (hu : u ∈ ws)
    (free : ∀ b, s.testBit b = true → (Z.mask u).testBit b = true → False) : Fits Z ws gone (Nat.lor s (Z.mask u)) where
  word v mv hv := by
    by_cases e : u = v
    · exact .inl (lor_bit.mpr (.inr (mask_bit.mpr (.inl (by rw [e])))))
    · rcases h.word v mv hv with h' | h'
      · exact .inl (lor_bit.mpr (.inl h'))
      · refine .inr fun b hb hb' => ?_
        rcases lor_bit.mp hb with hb | hb
        · exact h' b hb hb'
        · obtain ⟨m, hm, rfl, e'⟩ := shared G mu mv e hb hb'
          refine e (S.once hm hu hv e' fun g hg c => ?_)
          exact free _ (c ▸ h.shut g hg m hm) hb
  there v mv hv := by
    rcases lor_bit.mp hv with hv | hv
    · exact ⟨(h.there v mv hv).1, fun m hm ha => lor_bit.mpr (.inl ((h.there v mv hv).2 m hm ha))⟩
    · obtain rfl := Reuse.own_bit G mv mu hv
      exact ⟨hu, fun m hm ha => lor_bit.mpr (.inr (mask_bit.mpr (.inr ⟨m, hm, ha, rfl⟩)))⟩
  shut g hg m hm := lor_bit.mpr (.inl (h.shut g hg m hm))

/-- **No table is lost at a demand.** -/
theorem fits_push {s : Nat} (h : Fits Z ws gone s) {k : Nat} {d : Word} (hd : d ∈ Z.words)
    (free : Nat.beq (Nat.land s (Z.row (Z.masks k) d).1) 0 = true) (st : List Nat) :
    ∃ s' ∈ push s (Z.row (Z.masks k) d).2 st, Fits Z ws gone s' := by
  match d, hd, free with
  | [], _, _ =>
    refine ⟨Nat.lor s 0, Reuse.mem_push (land_zero.mpr fun b _ h => ?_) List.mem_cons_self, ?_⟩
    · rw [Nat.zero_testBit] at h; cases h
    · rw [show Nat.lor s 0 = s from Nat.or_zero s]; exact h
  | m :: u, hd, free =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := S.each hm hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    have mv := in_words G S hl hv
    have ask := asks_all hl hm (S.nodup v hv) (S.over v hv)
    have no : ∀ b, s.testBit b = true → (Z.mask v).testBit b = true → False := by
      rcases h.word v mv hv with h' | h'
      · exact (land_zero.mp free _ ((h.there v mv h').2 m hm ask) (one_bit.mpr rfl)).elim
      · exact h'
    exact ⟨_, Reuse.mem_push (land_zero.mpr no)
      (List.mem_map.mpr ⟨v, Reuse.mem_inserts (S.nodup v hv), Reuse.look_eq G mv⟩), h.add G S mv hv no⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} : ∀ {cs st st' : List Nat}, Missing.walk (Z.rows k) cs st = some st' →
    (∃ s ∈ st, Fits Z ws gone s) → ∃ s ∈ st', Fits Z ws gone s
  | [], _, _, h, hf => Option.some.inj h ▸ hf
  | _ :: _, [], _, h, _ => nomatch h
  | c :: cs, s :: st, st', h, ⟨s', hs', hf⟩ => by
    unfold Missing.walk at h
    match e : (Z.rows k).get c, h with
    | some r, h =>
      dsimp only at h
      cases free : Nat.beq (Nat.land s r.1) 0 with
      | false => rw [free] at h; cases h
      | true =>
        rw [free] at h
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Reuse.Tree.of_get e)
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact walk_sound h (fits_push G S hl hf hd free st)
        · exact walk_sound h ⟨s', Reuse.mem_push_of hs', hf⟩

end

/-! ## All choices -/

/-- The search ends without a state for each choice, with a certificate each. -/
def closed (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (gone : List Word) :
    List (List Word) → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | C :: Cs, c :: cs => enough Z.xs gone C &&
      (match Missing.walk r c [start (Z.look t) C] with | some [] => true | _ => false) && closed Z t r gone Cs cs

/-- **No table has one of the choices.** -/
theorem closed_sound {Z : Setup} (G : Z.Good) {gone : List Word} (hl : Z.xs.length ≤ Z.long)
    (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) {k : Nat} : ∀ {Cs : List (List Word)} {cs : List (List Nat)},
    closed Z (Z.masks k) (Z.rows k) gone Cs cs = true → ∀ C ∈ Cs, ∀ ws, Lacks ws gone Z.xs → ¬ Part ws C
  | C :: Cs, c :: cs, h, D, hD => by
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hD with rfl | hD
    · intro ws S P
      match e : Missing.walk (Z.rows k) c [start (Z.look (Z.masks k)) D], h₂ with
      | some [], _ =>
        obtain ⟨_, h, _⟩ := walk_sound G S hl e ⟨_, List.mem_cons_self, by
          rw [Missing.start_look G fun v hv => in_words G S hl (P.sub v hv)]
          exact fits_start G S hl hg P h₁⟩
        cases h
    · exact closed_sound G hl hg h₃ D hD

end Pairs

end Cleap.Trace.Obs.FieldsEnv
