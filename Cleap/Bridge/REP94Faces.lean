import Cleap.Bridge.REP74Reduce

/-!
# Cleap.Bridge.REP94Faces: tight faces of one set of tails (step REP94)

doc/TASK-LEAN-AFTER-976.md. A *face* of a set of tails holds the tails that lack one field, the *missing* one. Step REP74 has
tight faces from a table without a tail. Here nothing else is known about the set: it need not be a table, and nothing is
said about extra or absent tails.

* **`Faces ws xs ms`**: for each field `m` of `ms` the face without `m` is a tight table for the other fields.
* `Faces.once`: two different tails that are the same without a field cannot lack a common further field of `ms`. This is
  all that a `Hint` of step REP74 needs, so its lists of faces can be used again (`hint_sound`, `sifted`).
* **`Faces.map`, `Faces.named`**: the fields can be renamed so that one missing field is the last one and the pairs of the
  others run forwards.
* **`Faces.covers`**: then the faces are in one of the lists of the plan. With five missing fields there is none.
* **`at_most_four`**: so no more than four faces are tight together. The premise `Complete` says that all normal tight
  tables with one field fewer are known.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

section
variable {α : Type} [DecidableEq α]

/-- **Tight faces**: each field of `ms` is missing in one. -/
structure Faces (ws : List (List α)) (xs ms : List α) : Prop where
  over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs
  only : ∀ m ∈ ms, m ∈ xs
  tight : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)

theorem keep_congr {ys zs : List α} (e : ∀ x, x ∈ ys ↔ x ∈ zs) (ws : List (List α)) : keep ys ws = keep zs ws :=
  List.filter_congr fun _ _ => List.all_congr rfl fun x => decide_eq_decide.mpr (e x)

theorem keep_keep {ys xs : List α} (hs : ∀ y ∈ ys, y ∈ xs) {ws : List (List α)} : keep ys (keep xs ws) = keep ys ws := by
  unfold keep
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  cases e : v.all fun x => decide (x ∈ ys) with
  | false => rfl
  | true =>
    exact List.all_eq_true.mpr fun x hx => decide_eq_true (hs x (of_decide_eq_true (List.all_eq_true.mp e x hx)))

/-- Only which fields there are counts. -/
theorem Faces.congr {ws : List (List α)} {xs ys ms ns : List α} (F : Faces ws xs ms) (e : ∀ x, x ∈ xs ↔ x ∈ ys)
    (e' : ∀ x, x ∈ ns → x ∈ ms) : Faces ws ys ns where
  over v hv x hx := (e x).mp (F.over v hv x hx)
  only m hm := (e m).mp (F.only m (e' m hm))
  tight m hm := by
    have a : ∀ x, x ∈ without m xs ↔ x ∈ without m ys := fun x =>
      mem_without.trans ((and_congr (e x) Iff.rfl).trans mem_without.symm)
    exact keep_congr a ws ▸ (F.tight m (e' m hm)).congr a

/-- Only which tails there are counts, as long as none is there twice. -/
theorem tight_same {ws ws' : List (List α)} {xs : List α} (h : Tight ws xs) (hd : ws'.Nodup) (e : ∀ w, w ∈ ws' ↔ w ∈ ws) :
    Tight ws' xs where
  empty := (e _).mpr h.empty
  distinct := hd
  nodup w hw := h.nodup w ((e w).mp hw)
  over w hw := h.over w ((e w).mp hw)
  each m hm u hu hs := (h.each m hm u hu hs).elim fun w hw => ⟨w, (e w).mpr hw.1, hw.2⟩
  once m hm w hw v hv := h.once m hm w ((e w).mp hw) v ((e v).mp hv)

theorem Faces.empty {ws : List (List α)} {xs ms : List α} (F : Faces ws xs ms) {m : α} (hm : m ∈ ms) : [] ∈ ws :=
  (mem_keep.mp (F.tight m hm).empty).1

/-- **What two faces have in common must agree**: two tails that are the same without `m` are the same if one of them lacks
another field that is missing in a face. -/
theorem Faces.once {ws : List (List α)} {xs ms : List α} (F : Faces ws xs ms) {m i : α} (hm : m ∈ xs) (hi : i ∈ ms)
    (ne : i ≠ m) {v v' : List α} (hv : v ∈ ws) (hv' : v' ∈ ws) (e : without m v = without m v') (hn : i ∉ v) : v = v' := by
  have hn' : i ∉ v' := fun h => hn (mem_without.mp (e ▸ mem_without.mpr ⟨h, ne⟩ : i ∈ without m v)).1
  have inside {u : List α} (hu : u ∈ ws) (hi : i ∉ u) : u ∈ keep (without i xs) ws :=
    mem_keep.mpr ⟨hu, fun x hx => mem_without.mpr ⟨F.over u hu x hx, fun e => hi (e ▸ hx)⟩⟩
  exact (F.tight i hi).once m (mem_without.mpr ⟨hm, ne.symm⟩) v (inside hv hn) v' (inside hv' hn') e

/-- Other names for the fields: the tails over some fields, renamed. -/
theorem keep_map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) (ys : List α)
    (ws : List (List α)) : keep (ys.map f) (ws.map (List.map f)) = (keep ys ws).map (List.map f) := by
  unfold keep
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun v _ => ?_)
  show (v.map f).all _ = _
  rw [List.all_map]
  refine List.all_congr rfl fun x => decide_eq_decide.mpr ⟨fun h => ?_, List.mem_map_of_mem⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h
  exact hf _ _ e ▸ hy

/-- **The renaming**: the faces stay tight with other names for the fields. -/
theorem Faces.map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) {ws : List (List α)}
    {xs ms : List α} (F : Faces ws xs ms) : Faces (ws.map (List.map f)) (xs.map f) (ms.map f) where
  over _ hv₀ _ hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (F.over v hv y hy)
  only _ hm₀ := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    exact List.mem_map_of_mem (F.only m hm)
  tight _ hm₀ := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    rw [without_map hf, keep_map hf]
    exact (F.tight m hm).map hf

end

/-! ## Numbers as names -/

section
variable {ts : List (Tree Word)} {n : Nat} {ws : List Word} {ms : List Nat}

/-- **A normal form**: one missing field gets the last name, and the pairs of the others run forwards. -/
theorem Faces.named (F : Faces ws (Upto n) ms) {g : Nat} (hg : g ∈ ms) :
    ∃ f : Nat → Nat, (∀ x y, f x = f y → x = y) ∧ Faces (ws.map (List.map f)) (Upto n) (ms.map f) ∧
      Runs (ws.map (List.map f)) (List.range n) ∧ (∀ x, x ∈ (Upto n).map f ↔ x ∈ Upto n) ∧ f g = n := by
  have hgn := F.only g hg
  obtain ⟨q, f, p, r, hf, hgn', m, _⟩ := order (upto.mp hgn) (F.tight g hg)
  have hx : ∀ x, x ∈ (Upto n).map f ↔ x ∈ Upto n := by
    refine fun x => ⟨fun hx => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases e : y = g
      · rw [e, hgn']; exact upto.mpr (Nat.le_refl n)
      · have : f y ∈ q.map f := List.mem_map_of_mem (p.mem_iff.mpr (mem_without.mpr ⟨hy, e⟩))
        rw [m] at this
        exact upto.mpr (Nat.le_of_lt (List.mem_range.mp this))
    · rcases Nat.lt_or_eq_of_le (upto.mp h) with h | e
      · have : x ∈ q.map f := m ▸ List.mem_range.mpr h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
        exact List.mem_map_of_mem (mem_without.mp (p.mem_iff.mp hy)).1
      · exact e.trans hgn'.symm ▸ List.mem_map_of_mem hgn
  refine ⟨f, hf, (F.map hf).congr hx fun _ h => h, ?_, hx, hgn'⟩
  have := runs_map (f := f) (runs_mono r fun v hv => (mem_keep.mp hv).1)
  rwa [m] at this

/-- A hint is right about any set with these tight faces. -/
theorem hint_sound (F : Faces ws (Upto n) ms) {is : Word} (hi : ∀ i ∈ is, i ∈ ms) {fs : List Face} {h : Hint}
    (ok : h.ok ts n is fs = true) : ¬ Known ts ws fs := fun K => by
  obtain ⟨hm, ok⟩ := and_iff.mp ok
  obtain ⟨ok, hl⟩ := and_iff.mp ok
  obtain ⟨ne, e⟩ := and_iff.mp ok
  have e := same_iff.mp e
  rw [era_eq, era_eq] at e
  obtain ⟨i, h₁, h₂, h₃⟩ := lacks_iff hl
  exact not_same ne (F.once (upto.mpr (Nat.le_of_ble_eq_true hm)) (hi i h₁) h₂ (K _ _) (K _ _) e h₃)

/-- So a list of faces that the set has is never left out. -/
theorem sifted (F : Faces ws (Upto n) ms) {is : Word} (hi : ∀ i ∈ is, i ∈ ms) {fs : List Face} (K : Known ts ws fs) :
    ∀ {l : List (List Face)} {hs : List (Option Hint)}, fs ∈ l → fs ∈ sift ts n is l hs
  | _ :: _, [], h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sifted F hi K h)
  | _ :: _, none :: _, h =>
    (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sifted F hi K h)
  | gs :: _, some o :: _, h => by
    unfold sift
    cases c : o.ok ts n is gs with
    | true => exact (List.mem_cons.mp h).elim (fun e => (hint_sound F hi c (e ▸ K)).elim) fun h => sifted F hi K h
    | false => exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sifted F hi K h)

/-- The face without the last field is one of the tables, and each other one is a table with the last field put in. -/
theorem Faces.there (C : Complete ts n) (F : Faces ws (Upto n) ms) (R : Runs ws (List.range n)) (hn : n ∈ ms) :
    ∃ a < ts.length, (∀ i, (base n a).at ts i ∈ ws) ∧
      ∀ j ∈ ms, j < n → ∃ f ∈ choices ts.length n j, ∀ i, f.at ts i ∈ ws := by
  have T := F.tight n hn
  obtain ⟨q, a, p, r, ha, hq⟩ := face_of C (Nat.le_refl n) T
  rw [range_without] at T p r hq
  have R' : Runs (keep (List.range n) ws) (List.range n) := List.Pairwise.imp_of_mem (fun hx hy h =>
    mem_keep.mpr ⟨h, fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) fun hz => List.mem_singleton.mp hz ▸ hy⟩) R
  cases T.runs_unique p (fun x hx => p.mem_iff.mp hx) r R'
  refine ⟨a, ha, fun i => (mem_keep.mp (hq i)).1, fun j hj hjn => ?_⟩
  obtain ⟨q, b, p, r, hb, hq⟩ := face_of C (Nat.le_of_lt hjn) (F.tight j hj)
  exact ⟨⟨b, q⟩, List.mem_flatMap.mpr ⟨q, face_order R hjn p (runs_mono r fun v hv => (mem_keep.mp hv).1) T,
    List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩, fun i => (mem_keep.mp (hq i)).1⟩

variable {p : Plan}

/-- One more face: the lists of the plan for one missing field more. -/
theorem Faces.grow (F : Faces ws (Upto n) ms) (he : [] ∈ ws) {a m : Nat} {l l' : List (List Face)} {js : List Nat}
    {hs : List (Option Hint)} (hj : ∀ j ∈ js, j ∈ ms) (ok : sameLists (sift ts n js (p.more l m) hs) l' = true)
    (h : There ts ws a l) (ne : ∀ fs ∈ l, fs ≠ []) (hg : ∃ g ∈ p.near' a m, ∀ i, g.at ts i ∈ ws) : There ts ws a l' := by
  obtain ⟨fs, hfs, rfl, K⟩ := h
  obtain ⟨g, hg, Kg⟩ := hg
  have K' : Known ts ws (fs ++ [g]) := (known_iff he).mpr fun f hf => (List.mem_append.mp hf).elim
    (fun hf => (known_iff he).mp K f hf) fun hf => List.mem_singleton.mp hf ▸ Kg
  exact ⟨_, sameLists_iff ok ▸ sifted F hj K' (mem_more hfs hg), First.append rfl (ne fs hfs), K'⟩

/-- **The plan has all tight faces that go together**: lists for one, two and three missing fields besides the last one, and
none for four. -/
theorem Faces.covers (ok : p.Ok ts n) (C : Complete ts n) (F : Faces ws (Upto n) ms) (R : Runs ws (List.range n))
    (hn : n ∈ ms) :
    (∀ j ∈ ms, j < n → ∃ fs ∈ p.one ts n j, Known ts ws fs) ∧
    (∀ j ∈ ms, ∀ k ∈ ms, j < k → k < n → ∃ fs ∈ p.two' j k, Known ts ws fs) ∧
    (∀ j ∈ ms, ∀ k ∈ ms, ∀ m ∈ ms, j < k → k < m → m < n → ∃ fs ∈ p.three' j k m, Known ts ws fs) ∧
    (∀ j ∈ ms, ∀ k ∈ ms, ∀ m ∈ ms, ∀ l ∈ ms, j < k → k < m → m < l → l < n → False) := by
  have he := F.empty hn
  obtain ⟨a, ha, Ka, G⟩ := F.there C R hn
  have both {g : Face} (Kg : ∀ i, g.at ts i ∈ ws) : Known ts ws [base n a, g] := (known_iff he).mpr fun f hf =>
    (List.mem_cons.mp hf).elim (· ▸ Ka) fun hf => List.mem_singleton.mp hf ▸ Kg
  have cons {j : Nat} {js : List Nat} (hj : j ∈ ms) (h : ∀ i ∈ js, i ∈ ms) : ∀ i ∈ j :: js, i ∈ ms := fun i hi =>
    (List.mem_cons.mp hi).elim (· ▸ hj) (h i)
  have nil : ∀ i ∈ ([] : List Nat), i ∈ ms := nofun
  have near : ∀ j ∈ ms, j < n → ∃ g ∈ p.near' a j, ∀ i, g.at ts i ∈ ws := fun j hj hjn => by
    obtain ⟨f, hf, Kf⟩ := G j hj hjn
    have := sifted (hs := nth [] (nth [] p.nearHints a) j) F (cons hn (cons hj nil)) (both Kf)
      (List.mem_map.mpr ⟨f, hf, rfl⟩ : _ ∈ (choices ts.length n j).map fun f => [base n a, f])
    rw [sameLists_iff (all_range (all_range ok.near ha) hjn)] at this
    obtain ⟨g, hg, e⟩ := List.mem_map.mp this
    exact ⟨f, (List.cons.inj (List.cons.inj e).2).1 ▸ hg, Kf⟩
  have one : ∀ j ∈ ms, j < n → There ts ws a (p.one ts n j) := fun j hj hjn => by
    obtain ⟨g, hg, Kg⟩ := near j hj hjn
    exact ⟨_, List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl, both Kg⟩
  have okTwo {j k} (h : j < k) (h' : k < n) := all_above (all_range ok.two (Nat.lt_trans h h')) h' h
  have okThree {j k m} (h : j < k) (h' : k < m) (h'' : m < n) :=
    all_above (all_above (all_range ok.three (Nat.lt_trans h (Nat.lt_trans h' h''))) (Nat.lt_trans h' h'') h) h'' h'
  have two : ∀ j ∈ ms, ∀ k ∈ ms, j < k → k < n → There ts ws a (p.two' j k) := fun j hj k hk h h' =>
    F.grow he (cons hn (cons hj (cons hk nil))) (okTwo h h') (one j hj (Nat.lt_trans h h')) (fun fs hf => by
      obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      exact nofun) (near k hk h')
  have three : ∀ j ∈ ms, ∀ k ∈ ms, ∀ m ∈ ms, j < k → k < m → m < n → There ts ws a (p.three' j k m) :=
    fun j hj k hk m hm h h' h'' => F.grow he (cons hn (cons hj (cons hk (cons hm nil)))) (okThree h h' h'')
      (two j hj k hk h (Nat.lt_trans h' h'')) (ne_of (okTwo h (Nat.lt_trans h' h''))) (near m hm h'')
  have found {l : List (List Face)} (h : There ts ws a l) : ∃ fs ∈ l, Known ts ws fs :=
    h.elim fun fs h => ⟨fs, h.1, h.2.2⟩
  refine ⟨fun j hj h => found (one j hj h), fun j hj k hk h h' => found (two j hj k hk h h'),
    fun j hj k hk m hm h h' h'' => found (three j hj k hk m hm h h' h''), fun j hj k hk m hm l hl h h' h'' h₃ => ?_⟩
  have a₃ := Nat.lt_trans h'' h₃
  have a₂ := Nat.lt_trans h' a₃
  obtain ⟨_, hf, _⟩ := F.grow he (cons hn (cons hj (cons hk (cons hm (cons hl nil)))))
    (all_above (all_above (all_above (all_range ok.four (Nat.lt_trans h a₂)) a₂ h) a₃ h') h₃ h'')
    (three j hj k hk m hm h h' a₃) (ne_of (okThree h h' a₃)) (near l hl h₃)
  cases hf

/-- The normal form with the missing fields besides the last one in their order. -/
theorem Faces.sorted (F : Faces ws (Upto n) ms) (hd : ms.Nodup) {g : Nat} (hg : g ∈ ms) :
    ∃ (f : Nat → Nat) (l : List Nat), (∀ x y, f x = f y → x = y) ∧ Faces (ws.map (List.map f)) (Upto n) (ms.map f) ∧
      Runs (ws.map (List.map f)) (List.range n) ∧ (∀ x, x ∈ (Upto n).map f ↔ x ∈ Upto n) ∧ n ∈ ms.map f ∧
      l.Pairwise (· < ·) ∧ (∀ x ∈ l, x ∈ ms.map f ∧ x < n) ∧ (ms.map f).Perm (n :: l) := by
  obtain ⟨f, hf, F', R, hs, hgn⟩ := F.named hg
  have hn : n ∈ ms.map f := hgn ▸ List.mem_map_of_mem hg
  have hm : ∀ x, x ∈ (List.range n).filter (fun x => decide (x ∈ ms.map f)) ↔ x < n ∧ x ∈ ms.map f := fun x => by
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  have hp := (range_lt n).sublist (List.filter_sublist (p := fun x => decide (x ∈ ms.map f)))
  refine ⟨f, _, hf, F', R, hs, hn, hp, fun x h => ((hm x).mp h).symm, perm_of (nodup_map hd fun x _ y _ => hf x y)
    (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl n ((hm n).mp h).1, hp.imp Nat.ne_of_lt⟩) fun x =>
      ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact List.mem_cons.mpr ((Nat.lt_or_eq_of_le (upto.mp (F'.only x h))).symm.imp id fun l => (hm x).mpr ⟨l, h⟩)
  · exact (List.mem_cons.mp h).elim (· ▸ hn) fun h => ((hm x).mp h).2

/-- The bound for numbers, and what four faces are: after a renaming, a list of the plan. -/
theorem Faces.four (ok : p.Ok ts n) (C : Complete ts n) (F : Faces ws (Upto n) ms) (hd : ms.Nodup) (h₄ : 4 ≤ ms.length) :
    ∃ f : Nat → Nat, (∀ x y, f x = f y → x = y) ∧ (∀ x, x ∈ (Upto n).map f ↔ x ∈ Upto n) ∧
      ∃ j k m, j < k ∧ k < m ∧ m < n ∧ (ms.map f).Perm [n, j, k, m] ∧ ∃ fs ∈ p.three' j k m, Known ts (ws.map (List.map f)) fs := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 4) h₄)
  obtain ⟨f, l, hf, F', R, hs, hn, hp, hm, e⟩ := F.sorted hd hg
  have hl := e.length_eq
  rw [List.length_map] at hl
  rw [hl] at h₄
  refine ⟨f, hf, hs, ?_⟩
  match l with
  | [] | [_] | [_, _] => exact absurd h₄ (by simp only [List.length_cons, List.length_nil]; decide)
  | [j, k, m] =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp hp
    have mj := hm j List.mem_cons_self
    have mk := hm k (List.mem_cons_of_mem _ List.mem_cons_self)
    have mm := hm m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h := a k List.mem_cons_self
    have h' := (List.pairwise_cons.mp b).1 m List.mem_cons_self
    exact ⟨j, k, m, h, h', mm.2, e, (F'.covers ok C R hn).2.2.1 j mj.1 k mk.1 m mm.1 h h' mm.2⟩
  | j :: k :: m :: o :: r =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp hp
    obtain ⟨b, d⟩ := List.pairwise_cons.mp b
    have mk := List.mem_cons_of_mem j (List.mem_cons_self (a := k) (l := m :: o :: r))
    have mm := List.mem_cons_of_mem j (List.mem_cons_of_mem k (List.mem_cons_self (a := m) (l := o :: r)))
    have mo := hm o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact ((F'.covers ok C R hn).2.2.2 j (hm j List.mem_cons_self).1 k (hm k mk).1 m (hm m mm).1 o mo.1
      (a k List.mem_cons_self) (b m List.mem_cons_self) ((List.pairwise_cons.mp d).1 o List.mem_cons_self) mo.2).elim

theorem Faces.length_le (ok : p.Ok ts n) (C : Complete ts n) (F : Faces ws (Upto n) ms) (hd : ms.Nodup) : ms.length ≤ 4 := by
  refine Nat.le_of_not_lt fun h₅ => ?_
  obtain ⟨f, _, _, _, _, _, _, _, _, e, _⟩ := F.four ok C hd (Nat.le_of_lt h₅)
  rw [← List.length_map f, e.length_eq] at h₅
  exact Nat.lt_irrefl _ h₅

end

/-! ## Any names of the fields -/

section
variable {α : Type} [DecidableEq α] {ts : List (Tree Word)} {n : Nat} {p : Plan} {xs : List α} {ws : List (List α)}
  {ms : List α}

/-- The faces with the places in the list of all fields as names. -/
theorem Faces.numbers (hx : xs.Nodup) (hl : xs.length = n + 1) (all : ∀ x, x ∈ xs)
    (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) :
    ∃ f : α → Nat, (∀ x y, f x = f y → x = y) ∧ xs.map f = Upto n ∧
      Faces (ws.map (List.map f)) (Upto n) (ms.map f) := by
  have e : xs.map (fun x => pos x xs) = Upto n := by
    have := pos_list (s := 0) hx
    rw [hl, ← List.range_eq_range'] at this
    exact (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans this
  have hf : ∀ x y, pos x xs = pos y xs → x = y := fun x y => pos_inj (all x) (all y)
  exact ⟨fun x => pos x xs, hf, e, e ▸ (Faces.mk (fun _ _ x _ => all x) (fun x _ => all x) h).map hf⟩

/-- **At most four faces are tight together**: for any `n + 1` fields for which the checks succeed. -/
theorem at_most_four (C : Complete ts n) (ok : p.Ok ts n) (hx : xs.Nodup) (hl : xs.length = n + 1) (all : ∀ x, x ∈ xs)
    (hd : ms.Nodup) (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) : ms.length ≤ 4 := by
  obtain ⟨f, hf, _, F⟩ := Faces.numbers hx hl all h
  exact List.length_map f ▸ F.length_le ok C (nodup_map hd fun x _ y _ => hf x y)

/-! ## What four tight faces are -/

/-- Four faces with the fields in their full order: the missing fields, each with the number of a table. -/
abbrev Kind := List (Nat × Nat)

/-- The words of the face without `m`: the table `b` for the others in their order. -/
def Kind.word (ts : List (Tree Word)) (n m b i : Nat) : Word := Face.at ts ⟨b, era m (Upto n)⟩ i

/-- The faces `fs` without the letters `js` are those of `k`, with the letters in the order `q`. -/
def Kind.fits (n : Nat) (js : List Nat) (fs : List Face) (k : Kind) (q : Word) : Bool :=
  ((Upto n).all fun x => Nat.ble (nth 0 q x) n && (Upto n).all fun y => !Nat.beq (nth 0 q x) (nth 0 q y) || Nat.beq x y) &&
    (js.all fun j => has j (k.map fun b => nth 0 q b.1)) && (k.all fun b => has (nth 0 q b.1) js) &&
    k.all fun b => fs.any fun f => Nat.beq f.table b.2 && same f.order (ren q (era b.1 (Upto n)))

/-- Each list of the plan with four faces is of one of the kinds `ks`, and the tables have the letters below `n` only. -/
def Plan.kindsOk (ts : List (Tree Word)) (n : Nat) (p : Plan) (ks : List Kind) : Bool :=
  (ts.all fun t => t.all fun w => w.all (Nat.blt · n)) &&
    (ks.all fun k => k.all fun b => Nat.blt b.2 ts.length && Nat.ble b.1 n) &&
    (List.range n).all fun j => (above n j).all fun k => (above n k).all fun m => (p.three' j k m).all fun fs =>
      ks.any fun kd => (puts n (List.range n)).any (kd.fits n [n, j, k, m] fs)

theorem nth_ren {q : Word} : ∀ {o : Word} {x : Nat}, x < o.length → nth 0 (ren q o) x = nth 0 q (nth 0 o x)
  | _ :: _, 0, _ => rfl
  | _ :: o, _ + 1, h => nth_ren (o := o) (Nat.lt_of_succ_lt_succ h)

omit [DecidableEq α] in
/-- A map that goes back. -/
theorem goes_back {f : α → Nat} (d : α) : ∀ {l : List Nat}, (∀ x ∈ l, ∃ y, f y = x) → ∃ g : Nat → α, ∀ x ∈ l, f (g x) = x
  | [], _ => ⟨fun _ => d, nofun⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨g, hg⟩ := goes_back d fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨fun z => if z = x then y else g z, fun z hz => ?_⟩
    by_cases e : z = x
    · exact (congrArg f (ite_eq_left e)).trans (hy.trans e.symm)
    · exact (congrArg f (ite_eq_right e)).trans (hg z ((List.mem_cons.mp hz).resolve_left e))

theorem mem_nth {β : Type} (d : β) : ∀ {l : List β} {i : Nat}, i < l.length → nth d l i ∈ l
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (mem_nth d (Nat.lt_of_succ_lt_succ h))

/-- **What four tight faces are**: for some order `g` of all fields they are the four faces of one of the kinds. -/
theorem kind_of_four (C : Complete ts n) (ok : p.Ok ts n) {ks : List Kind} (okk : p.kindsOk ts n ks = true)
    (hx : xs.Nodup) (hl : xs.length = n + 1) (all : ∀ x, x ∈ xs) (hd : ms.Nodup) (h₄ : ms.length = 4)
    (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) :
    ∃ g : Nat → α, (∀ x ≤ n, ∀ y ≤ n, g x = g y → x = y) ∧ ∃ k ∈ ks, (∀ x, x ∈ ms ↔ x ∈ k.map fun b => g b.1) ∧
      ∀ b ∈ k, ∀ i, (Kind.word ts n b.1 b.2 i).map g ∈ ws := by
  obtain ⟨f₁, hf₁, e₁, F⟩ := Faces.numbers hx hl all h
  obtain ⟨f₂, hf₂, onto, j, k, m, hj, hk, hm, e, fs, hfs, K⟩ := F.four ok C (nodup_map hd fun x _ y _ => hf₁ x y)
    (Nat.le_of_eq (List.length_map f₁ ▸ h₄.symm))
  obtain ⟨okk, h₃⟩ := and_iff.mp okk
  obtain ⟨h₁, h₂⟩ := and_iff.mp okk
  have h₃ := List.all_eq_true.mp (all_above (all_above (all_range h₃ (Nat.lt_trans hj (Nat.lt_trans hk hm)))
    (Nat.lt_trans hk hm) hj) hm hk) fs hfs
  obtain ⟨kd, hkd, h₃⟩ := List.any_eq_true.mp h₃
  obtain ⟨q, _, h₃⟩ := List.any_eq_true.mp h₃
  obtain ⟨h₃, faces⟩ := and_iff.mp h₃
  obtain ⟨h₃, sub'⟩ := and_iff.mp h₃
  obtain ⟨perm, sub⟩ := and_iff.mp h₃
  have small : ∀ x ≤ n, nth 0 q x ≤ n := fun x hx =>
    Nat.le_of_ble_eq_true (and_iff.mp (List.all_eq_true.mp perm x (upto.mpr hx))).1
  have inj : ∀ x ≤ n, ∀ y ≤ n, nth 0 q x = nth 0 q y → x = y := fun x hx y hy e => by
    have := List.all_eq_true.mp (and_iff.mp (List.all_eq_true.mp perm x (upto.mpr hx))).2 y (upto.mpr hy)
    rw [beq_iff.mpr e] at this
    exact beq_iff.mp this
  have hf : ∀ x y, f₂ (f₁ x) = f₂ (f₁ y) → x = y := fun x y e => hf₁ _ _ (hf₂ _ _ e)
  obtain ⟨g, hg⟩ : ∃ g : Nat → α, ∀ x ∈ Upto n, f₂ (f₁ (g x)) = x := by
    match xs, hl with
    | d :: _, _ =>
      refine goes_back (f := fun x => f₂ (f₁ x)) d fun x hx => ?_
      obtain ⟨y, hy, e⟩ := List.mem_map.mp ((onto x).mpr hx)
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp (e₁ ▸ hy)
      exact ⟨z, e⟩
  have hgq : ∀ x ≤ n, f₂ (f₁ (g (nth 0 q x))) = nth 0 q x := fun x hx => hg _ (upto.mpr (small x hx))
  have le : ∀ b ∈ kd, b.2 < ts.length ∧ b.1 ≤ n := fun b hb =>
    (and_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h₂ kd hkd) b hb)).imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  have hms : ∀ x, x ∈ ms ↔ f₂ (f₁ x) ∈ [n, j, k, m] := fun x => by
    rw [← e.mem_iff, List.map_map]
    refine ⟨List.mem_map_of_mem (f := f₂ ∘ f₁), fun h => ?_⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    exact hf _ _ e ▸ hy
  refine ⟨fun x => g (nth 0 q x), fun x hx y hy e => inj x hx y hy ?_, kd, hkd, fun x => (hms x).trans ⟨fun hx => ?_,
    fun hx => ?_⟩, fun b hb i => ?_⟩
  · exact (hgq x hx).symm.trans ((congrArg (fun x => f₂ (f₁ x)) e).trans (hgq y hy))
  · obtain ⟨b, hb, e⟩ := List.mem_map.mp (has_iff.mp (List.all_eq_true.mp sub _ hx))
    exact List.mem_map.mpr ⟨b, hb, hf _ _ ((hgq _ (le b hb).2).trans e)⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hgq _ (le b hb).2 ▸ has_iff.mp (List.all_eq_true.mp sub' b hb)
  · obtain ⟨⟨t, o⟩, hf', e⟩ := List.any_eq_true.mp (List.all_eq_true.mp faces b hb)
    obtain ⟨rfl, rfl⟩ : t = b.2 ∧ o = ren q (era b.1 (Upto n)) := (and_iff.mp e).imp beq_iff.mp same_iff.mp
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (h₄ ▸ by decide : 0 < ms.length)
    have he := F.empty (List.mem_map_of_mem (f := f₁) hy)
    have he : [] ∈ (ws.map (List.map f₁)).map (List.map f₂) := List.mem_map.mpr ⟨[], he, rfl⟩
    have hw := (known_iff he).mp K _ hf' i
    have len : (era b.1 (Upto n)).length = n := by
      rw [era_eq]
      exact Nat.succ.inj ((without_length (range_nodup _) (upto.mpr (le b hb).2)).trans List.length_range)
    have letters : ∀ x ∈ (nth (.leaf []) ts b.2).at i, x < n := fun x hx =>
      Nat.le_of_ble_eq_true (List.all_eq_true.mp (Tree.all_at (List.all_eq_true.mp h₁ _ (mem_nth _ (le b hb).1)) i) x hx)
    have hw' : Face.at ts ⟨b.2, ren q (era b.1 (Upto n))⟩ i = (Kind.word ts n b.1 b.2 i).map (nth 0 q) := by
      show ((nth (.leaf []) ts b.2).at i).map _ = (((nth (.leaf []) ts b.2).at i).map _).map _
      rw [List.map_map]
      exact List.map_congr_left fun x hx => nth_ren (len.symm ▸ letters x hx)
    rw [hw', List.map_map] at hw
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hw
    have : u = (Kind.word ts n b.1 b.2 i).map fun x => g (nth 0 q x) := by
      refine (List.map_inj_right fun x y => hf x y).mp (.trans (.trans (List.map_map ..).symm e) ?_)
      rw [List.map_map]
      refine List.map_congr_left fun x hx => (hgq x ?_).symm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have inside {z : Nat} (h : z ∈ era b.1 (Upto n)) : z ≤ n := by
        rw [era_eq] at h
        exact upto.mp (mem_without.mp h).1
      exact inside (mem_nth 0 (len.symm ▸ letters y hy))
    exact this ▸ hu

end

end Cleap.Trace.Obs.FieldsEnv.Absent
