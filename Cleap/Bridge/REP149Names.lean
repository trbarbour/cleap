import Cleap.Bridge.REP149Open

/-!
# Cleap.Bridge.REP149Names: names and direction of such a table, and three words for one demand (step REP149)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. The search of `REP149Open` begins with the arrangement of the words of
three letters. Most arrangements differ only in the names of the letters, or in the direction. So one search is enough for
all of these.

* **`Exact p xs F`**: a table of step REP111 (`Lone`) in which no demand has three words. `exact_of`: a table whose extra lists
  are the empty one and an absent list `p` gives one.
* **`Exact.onto`**, **`Exact.back`**: it is one again under other names, and if all words are read backwards.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Bij

variable {α β : Type} [DecidableEq α] [DecidableEq β] {xs p : List α} {F : List α → Prop}

/-- **One word more than a bijective table**, and it comes once more only. -/
structure Exact (p xs : List α) (F : List α → Prop) : Prop where
  /-- It is such a table. -/
  lone : Lone p xs F
  /-- `p` without `m` doesn't come from three words. -/
  few : ∀ m ∈ xs, ∀ a b c, F a → F b → F c → a ≠ b → a ≠ c → b ≠ c → without m a = without m p →
    without m b = without m p → without m c = without m p → False

/-- **A table whose extra lists are the empty one and an absent one.** -/
theorem exact_of {ws : List (List α)} (S : Rest.Surplus ws xs [p, []]) (hx : xs.Nodup) (h₀ : xs ≠ []) (hd : ws.Nodup)
    (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) (a : p ∉ ws) : Exact p xs (· ∈ ws.erase []) where
  lone := lone_of S hx h₀ hd hp a
  few m hm x y z hx' hy hz xy xz yz ex ey ez := by
    obtain ⟨_, he, _⟩ := Support.Glued.empty_once (rs := [p, []]) S.all hx hd S.nodup h₀
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have f := perm_front he
    have h := (((f.map _).symm.trans (S.all m hm)).trans (List.Perm.swap ..)).cons_inv
    have h₁ := perm_front hx'
    have hy₁ := (List.mem_cons.mp (h₁.mem_iff.mp hy)).resolve_left xy.symm
    have h₂ := perm_front hy₁
    have hz₁ := (List.mem_cons.mp (h₁.mem_iff.mp hz)).resolve_left xz.symm
    have h₃ := perm_front ((List.mem_cons.mp (h₂.mem_iff.mp hz₁)).resolve_left yz.symm)
    have h₄ := ((h₁.trans ((h₂.trans (h₃.cons y)).cons x)).map (without m)).symm.trans h
    rw [List.map_cons, List.map_cons, List.map_cons, ex, ey, ez] at h₄
    have n := h₄.cons_inv.nodup_iff.mpr (Extra.targets_nodup hx m)
    exact (List.nodup_cons.mp n).1 List.mem_cons_self

namespace Exact

/-- **Other names.** A word that has another letter is left out as a whole. -/
theorem onto {σ : β → α} {ys q : List β} (h : Exact (q.map σ) xs F) (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y)
    (sub : ∀ x ∈ xs, ∃ y ∈ ys, σ y = x) (sub' : ∀ y ∈ ys, σ y ∈ xs) (hq : ∀ x ∈ q, x ∈ ys) :
    Exact q ys fun w => (∀ y ∈ w, y ∈ ys) ∧ F (w.map σ) := by
  have back {w : List α} (hw : F w) : ∃ v : List β, (∀ y ∈ v, y ∈ ys) ∧ v.map σ = w :=
    exists_word fun x hx => sub x ((h.lone.word w hw).2 x hx)
  have w_in {m : β} {w : List β} (hw : ∀ y ∈ w, y ∈ ys) : ∀ y ∈ without m w, y ∈ ys := fun y hy => hw y (mem_without.mp hy).1
  have down {m : β} (hm : m ∈ ys) {w v : List β} (hw : ∀ y ∈ w, y ∈ ys) (hv : ∀ y ∈ v, y ∈ ys)
      (e : without (σ m) (w.map σ) = without (σ m) (v.map σ)) : without m w = without m v := by
    rw [without_onto inj hm hw, without_onto inj hm hv] at e
    exact word_inj inj (w_in hw) (w_in hv) e
  have up {m : β} (hm : m ∈ ys) {w v : List β} (hw : ∀ y ∈ w, y ∈ ys) (hv : ∀ y ∈ v, y ∈ ys)
      (e : without m w = without m v) : without (σ m) (w.map σ) = without (σ m) (v.map σ) := by
    rw [without_onto inj hm hw, without_onto inj hm hv, e]
  refine ⟨⟨fun w hw => ⟨nodup_of_nodup_map (h.lone.word _ hw.2).1, hw.1⟩, fun m hm u hu hin => ?_,
    fun m hm w v hw hv e ne => ?_, fun m hm => ?_, fun h' => h.lone.none h'.2, fun h' => h.lone.absent h'.2⟩,
    fun m hm a b c ha hb hc ab ac bc ea eb ec => ?_⟩
  · have hin' : ∀ x ∈ u, x ∈ ys := fun x hx => (hin x hx).1
    obtain ⟨w, hw, e⟩ := h.lone.some (σ m) (sub' m hm) (u.map σ)
      (nodup_map hu fun x hx y hy => inj x (hin' x hx) y (hin' y hy)) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨sub' y (hin' y hy), fun e => (hin y hy).2 (inj y (hin' y hy) m hm e)⟩)
    obtain ⟨v, hv, rfl⟩ := back hw
    rw [without_onto inj hm hv] at e
    exact ⟨v, ⟨hv, hw⟩, word_inj inj (w_in hv) hin' e⟩
  · exact word_inj inj hw.1 hv.1 (h.lone.one (σ m) (sub' m hm) _ _ hw.2 hv.2 (up hm hw.1 hv.1 e)
      fun e' => ne (down hm hw.1 hq e'))
  · obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.lone.two (σ m) (sub' m hm)
    obtain ⟨w', iw, rfl⟩ := back hw
    obtain ⟨v', iv, rfl⟩ := back hv
    exact ⟨w', v', ⟨iw, hw⟩, ⟨iv, hv⟩, fun e => ne (by rw [e]), down hm iw hq e₁, down hm iv hq e₂⟩
  · have no {w v : List β} (hw : ∀ y ∈ w, y ∈ ys) (hv : ∀ y ∈ v, y ∈ ys) (ne : w ≠ v) : w.map σ ≠ v.map σ := fun e =>
      ne (word_inj inj hw hv e)
    exact h.few (σ m) (sub' m hm) _ _ _ ha.2 hb.2 hc.2 (no ha.1 hb.1 ab) (no ha.1 hc.1 ac) (no hb.1 hc.1 bc)
      (up hm ha.1 hq ea) (up hm hb.1 hq eb) (up hm hc.1 hq ec)

/-- **The other direction.** -/
theorem back (h : Exact p xs F) : Exact p.reverse xs fun w => F w.reverse := by
  have flip {m : α} {w v : List α} (e : without m w = without m v.reverse) : without m w.reverse = without m v := by
    rw [without_reverse, e, without_reverse, List.reverse_reverse]
  have ne {w v : List α} (n : w ≠ v) : w.reverse ≠ v.reverse := fun e => n (List.reverse_inj.mp e)
  refine ⟨⟨fun w hw => ⟨nodup_back.mp (h.lone.word _ hw).1, fun x hx => (h.lone.word _ hw).2 x (List.mem_reverse.mpr hx)⟩,
    fun m hm u hu hs => ?_, fun m hm w v hw hv e no => ?_, fun m hm => ?_, h.lone.none, fun h' => h.lone.absent ?_⟩,
    fun m hm a b c ha hb hc ab ac bc ea eb ec => ?_⟩
  · obtain ⟨w, hw, e⟩ := h.lone.some m hm u.reverse (nodup_back.mpr hu) fun x hx => hs x (List.mem_reverse.mp hx)
    exact ⟨w.reverse, by rwa [List.reverse_reverse], by rw [without_reverse, e, List.reverse_reverse]⟩
  · refine List.reverse_inj.mp (h.lone.one m hm _ _ hw hv (by rw [without_reverse, without_reverse, e]) fun e' => no ?_)
    rw [without_reverse] at e' ⊢
    rw [← e', List.reverse_reverse]
  · obtain ⟨w, v, hw, hv, ne', e₁, e₂⟩ := h.lone.two m hm
    exact ⟨w.reverse, v.reverse, by rwa [List.reverse_reverse], by rwa [List.reverse_reverse], ne ne',
      by rw [without_reverse, without_reverse, e₁], by rw [without_reverse, without_reverse, e₂]⟩
  · rwa [List.reverse_reverse] at h'
  · exact h.few m hm _ _ _ ha hb hc (ne ab) (ne ac) (ne bc) (flip ea) (flip eb) (flip ec)

end Exact

end Cleap.Trace.Obs.FieldsEnv.Bij
