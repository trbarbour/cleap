import Cleap.Bridge.REP72Family
import Cleap.Bridge.REP84Faces
import Cleap.Bridge.REP93Support

/-!
# Cleap.Bridge.REP111One: tables whose extra lists are the empty one and an absent one (step REP111)

doc/TASK-LEAN-AFTER-1033.md; doc/REVIEW-LEAN-AFTER-1033.md; doc/DESIGN.md D24, D33, Q22. A table without repeated tails
has the empty tail, and its extra lists are the empty list and a list `p` that isn't one of the tails.

* **`Lone p xs F`**: what is left without the empty tail, as a predicate on words. Erasing a letter `m` gives each word
  over the other letters once, and `p` without `m` once more. **`lone_of`**: such a table gives one.
* **`Lone.face`**: without a letter of `p`, its words are a bijective table without the empty word (`Fam`, step REP72).
* **`Lone.not_one`**, **`Lone.not_three`**: `p` doesn't have one letter, and it doesn't have three. This needs no search and
  holds for any number of fields.
* **`Lone.not_middle`**: if `p` has the two letters `a` and `b`, no letter `y` is in the middle both of `b, y, z` and of
  `a, y, z`.
* `Fam.turned`: a word of three letters is there in both directions. **`Fam.middle`**: only one of three letters is in the
  middle.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Bij

variable {α : Type} [DecidableEq α] {xs p : List α} {F : List α → Prop}

/-- **One word more than a bijective table, and neither that word nor the empty one is there.** -/
structure Lone (p xs : List α) (F : List α → Prop) : Prop where
  /-- The words have no letter twice, and letters of `xs` only. -/
  word : ∀ w, F w → w.Nodup ∧ ∀ x ∈ w, x ∈ xs
  /-- Each word without `m` comes from some word. -/
  some : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w, F w ∧ without m w = u
  /-- And from one only, except for `p` without `m`. -/
  one : ∀ m ∈ xs, ∀ w v, F w → F v → without m w = without m v → without m w ≠ without m p → w = v
  /-- That one comes from two. -/
  two : ∀ m ∈ xs, ∃ w v, F w ∧ F v ∧ w ≠ v ∧ without m w = without m p ∧ without m v = without m p
  /-- The empty word isn't there. -/
  none : ¬ F []
  /-- And `p` isn't. -/
  absent : ¬ F p

/-! ## From a table -/

omit [DecidableEq α] in
/-- Two members with the same value `u`: the value is there twice. -/
theorem two_front {β : Type} [DecidableEq β] {f : α → β} [DecidableEq α] {l : List α} {w v : α} (hw : w ∈ l) (hv : v ∈ l)
    (ne : w ≠ v) : ∃ r, (l.map f).Perm (f w :: f v :: r) := by
  have h₁ := perm_front hw
  have h₂ := perm_front ((List.mem_cons.mp (h₁.mem_iff.mp hv)).resolve_left ne.symm)
  exact ⟨_, (h₁.trans (h₂.cons w)).map f⟩

/-- A table with the surplus `e`, as a predicate. -/
theorem Surplus.lone {ws : List (List α)} (h : Surplus p ws xs) (hx : xs.Nodup) (hd : ws.Nodup) (h₀ : [] ∉ ws)
    (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) (a : p ∉ ws) : Lone p xs (· ∈ ws) where
  word w hw := ⟨h.nodup w hw, h.over w hw⟩
  some m hm u hu hs := List.mem_map.mp ((h.counts m hm).mem_iff.mpr (List.mem_cons_of_mem _ (mem_erased.mpr ⟨hu, hs⟩)))
  one m hm w v hw hv e ne := Decidable.byContradiction fun no => by
    obtain ⟨r, hr⟩ := two_front (f := without m) hw hv no
    have hr := hr.symm.trans (h.counts m hm)
    rw [← e] at hr
    have hu : without m w ∈ seqs (without m xs) xs.length :=
      (List.mem_cons.mp (hr.mem_iff.mp List.mem_cons_self)).resolve_left ne
    have hs := perm_front hu
    have hn := (List.nodup_cons.mp (hs.nodup_iff.mp (seqs_nodup _ (hx.sublist List.filter_sublist)))).1
    have := (hr.trans ((hs.cons _).trans (List.Perm.swap ..))).cons_inv.mem_iff.mp List.mem_cons_self
    exact (List.mem_cons.mp this).elim ne hn
  two m hm := by
    have hu : without m p ∈ seqs (without m xs) xs.length := mem_erased.mpr ⟨hp.1.sublist List.filter_sublist,
      fun x hx => ⟨hp.2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩
    have hs := (h.counts m hm).trans ((perm_front hu).cons _)
    obtain ⟨w, hw, e⟩ := List.mem_map.mp (hs.mem_iff.mpr List.mem_cons_self)
    have hf := perm_front hw
    have hs := ((hf.map _).symm.trans hs)
    rw [List.map_cons, e] at hs
    obtain ⟨v, hv, e'⟩ := List.mem_map.mp (hs.cons_inv.mem_iff.mpr List.mem_cons_self)
    exact ⟨w, v, hw, hf.mem_iff.mpr (List.mem_cons_of_mem _ hv),
      fun h => (List.nodup_cons.mp (hf.nodup_iff.mp hd)).1 (h ▸ hv), e, e'⟩
  none := h₀
  absent := a

/-- **A table whose extra lists are `p` and the empty one, with `p` absent.** The empty tail is there (step REP93), and
without it the others are as above. -/
theorem lone_of {ws : List (List α)} (S : Rest.Surplus ws xs [p, []]) (hx : xs.Nodup) (h₀ : xs ≠ []) (hd : ws.Nodup)
    (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) (a : p ∉ ws) : Lone p xs (· ∈ ws.erase []) := by
  obtain ⟨_, he, _⟩ := Support.Glued.empty_once (rs := [p, []]) S.all hx hd S.nodup h₀
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have f := perm_front he
  have all {w : List α} (h : w ∈ ws.erase []) : w ∈ ws := f.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have n := List.nodup_cons.mp (f.nodup_iff.mp hd)
  refine Surplus.lone ⟨fun w h => S.nodup w (all h), fun w h => S.over w (all h), fun m hm => ?_⟩ hx n.2 n.1 hp
    fun h => a (all h)
  exact (((f.map _).symm.trans (S.all m hm)).trans (List.Perm.swap ..)).cons_inv

/-! ## Short words -/

namespace Lone

variable (h : Lone p xs F)

include h

/-- **Without a letter of `p` the words are a bijective table.** -/
theorem face {x : α} (hx : x ∈ p) : Fam (without x xs) fun w => F w ∧ x ∉ w where
  word w hw := ⟨(h.word w hw.1).1, fun y hy => mem_without.mpr ⟨(h.word w hw.1).2 y hy, fun e => hw.2 (e ▸ hy)⟩⟩
  some m hm u hu hs := by
    obtain ⟨hm, ne⟩ := mem_without.mp hm
    obtain ⟨w, hw, e⟩ := h.some m hm u hu fun y hy => ⟨(mem_without.mp (hs y hy).1).1, (hs y hy).2⟩
    exact ⟨w, ⟨hw, fun hxw => (mem_without.mp (hs x (e ▸ mem_without.mpr ⟨hxw, ne.symm⟩)).1).2 rfl⟩, e⟩
  one m hm w v hw hv e := by
    obtain ⟨hm, ne⟩ := mem_without.mp hm
    exact h.one m hm w v hw.1 hv.1 e fun e' => hw.2 (mem_without.mp (e' ▸ mem_without.mpr ⟨hx, ne.symm⟩)).1
  none h' := h.none h'.1

/-- Each letter alone is a word. -/
theorem single {x : α} (hx : x ∈ xs) : F [x] := by
  obtain ⟨w, hw, e⟩ := h.some x hx [] .nil fun _ h => nomatch h
  rcases put_in (h.word w hw).1 e with rfl | ⟨r, q, e', rfl⟩
  · exact (h.none hw).elim
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
    exact hw

omit h [DecidableEq α] in
/-- The places for one more letter. -/
theorem split_one {x : α} {r q : List α} (h : [x] = r ++ q) : (r = [] ∧ q = [x]) ∨ (r = [x] ∧ q = []) := by
  match r, h with
  | [], h => exact .inl ⟨rfl, h.symm⟩
  | y :: r, h =>
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h'.symm
    exact .inr ⟨rfl, rfl⟩

omit h in
theorem from_one {m x : α} {w : List α} (hw : w.Nodup) (e : without m w = [x]) : w = [x] ∨ w = [m, x] ∨ w = [x, m] := by
  rcases put_in hw e with rfl | ⟨r, q, e', rfl⟩
  · exact .inl rfl
  · rcases split_one e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

omit h in
/-- What gives `x, y` without `m`. -/
theorem from_two {m x y : α} {w : List α} (hw : w.Nodup) (e : without m w = [x, y]) :
    w = [x, y] ∨ w = [m, x, y] ∨ w = [x, m, y] ∨ w = [x, y, m] := by
  rcases put_in hw e with rfl | ⟨r, q, e', rfl⟩
  · exact .inl rfl
  · match r, e' with
    | [], e' => cases e'; exact .inr (.inl rfl)
    | z :: r, e' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj e'
      rcases split_one e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))

omit h in
/-- What gives `x, y, z` without `m`. -/
theorem from_three {m x y z : α} {w : List α} (hw : w.Nodup) (e : without m w = [x, y, z]) :
    w = [x, y, z] ∨ w = [m, x, y, z] ∨ w = [x, m, y, z] ∨ w = [x, y, m, z] ∨ w = [x, y, z, m] := by
  rcases put_in hw e with rfl | ⟨r, q, e', rfl⟩
  · exact .inl rfl
  · match r, e' with
    | [], e' => cases e'; exact .inr (.inl rfl)
    | [_], e' => cases e'; exact .inr (.inr (.inl rfl))
    | t :: s :: r, e' =>
      obtain ⟨rfl, e₁⟩ := List.cons.inj e'
      obtain ⟨rfl, e₂⟩ := List.cons.inj e₁
      rcases split_one e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))

/-- **`p` doesn't have just one letter.** Without it, `p` would be empty, and the empty word would come from two words. -/
theorem not_one {x : α} (hx : x ∈ xs) (e : p = [x]) : False := by
  subst e
  exact h.absent (h.single hx)

/-- Two letters are a word only where `p` has just one letter besides. -/
theorem no_pair {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (no : without y p ≠ [x]) : ¬ F [x, y] := fun hf => by
  have e : without y [x, y] = [x] := by rw [without_other ne, without_same]; rfl
  have e' : without y [x] = [x] := without_other ne
  cases h.one y hy _ _ hf (h.single hx) (e.trans e'.symm) fun h => no (h.symm.trans e)

/-- **`p` doesn't have just three letters.** Without the first and without the last letter, `p` comes from two words each,
and among these four are two that are the same without the first. -/
theorem not_three {a b c : α} (hp : [a, b, c].Nodup) (hs : ∀ x ∈ [a, b, c], x ∈ xs) (e : p = [a, b, c]) : False := by
  subst e
  obtain ⟨ha, hp⟩ := List.nodup_cons.mp hp
  have ab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
  have ac : a ≠ c := fun e => ha (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have bc : b ≠ c := fun e => (List.nodup_cons.mp hp).1 (e ▸ List.mem_cons_self)
  have ma : a ∈ xs := hs a List.mem_cons_self
  have mb : b ∈ xs := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
  have mc : c ∈ xs := hs c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ea : without a [a, b, c] = [b, c] := by
    rw [without_same, without_other ab.symm, without_other ac.symm]; rfl
  have ec : without c [a, b, c] = [a, b] := by
    rw [without_other ac, without_other bc, without_same]; rfl
  -- Without `a` there are `b a c` and `b c a`, without `c` there are `c a b` and `a c b`.
  have one : F [c, a, b] := by
    obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.two c mc
    have no : ¬ F [a, b] := h.no_pair ma mb ab fun e => by
      rw [without_other ab, without_same, without_other bc.symm] at e; cases e
    rcases from_two (h.word w hw).1 (e₁.trans ec) with rfl | rfl | rfl | rfl
    · exact (no hw).elim
    · exact hw
    · rcases from_two (h.word v hv).1 (e₂.trans ec) with rfl | rfl | rfl | rfl
      · exact (no hv).elim
      · exact hv
      · exact (ne rfl).elim
      · exact (h.absent hv).elim
    · exact (h.absent hw).elim
  have two : F [a, c, b] := by
    obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.two c mc
    have no : ¬ F [a, b] := h.no_pair ma mb ab fun e => by
      rw [without_other ab, without_same, without_other bc.symm] at e; cases e
    rcases from_two (h.word w hw).1 (e₁.trans ec) with rfl | rfl | rfl | rfl
    · exact (no hw).elim
    · rcases from_two (h.word v hv).1 (e₂.trans ec) with rfl | rfl | rfl | rfl
      · exact (no hv).elim
      · exact (ne rfl).elim
      · exact hv
      · exact (h.absent hv).elim
    · exact hw
    · exact (h.absent hw).elim
  have e₁ : without a [c, a, b] = [c, b] := by rw [without_other ac.symm, without_same, without_other ab.symm]; rfl
  have e₂ : without a [a, c, b] = [c, b] := by rw [without_same, without_other ac.symm, without_other ab.symm]; rfl
  refine ac ?_
  have := h.one a ma _ _ one two (e₁.trans e₂.symm) fun e => bc (List.cons.inj ((ea.symm.trans e.symm).trans e₁)).1
  exact (List.cons.inj this).1.symm

/-- **Two letters**: the letter in the middle of `b, y, z` and the one of `a, y, z` are not both `y`. No word would give
`y, z, a` without `b`. -/
theorem not_middle {a b y z : α} (e : p = [a, b]) (hp : [a, b, y, z].Nodup) (hs : ∀ x ∈ [a, b, y, z], x ∈ xs)
    (h₁ : F [b, y, z]) (h₂ : F [z, y, a]) : False := by
  subst e
  obtain ⟨ha, hp⟩ := List.nodup_cons.mp hp
  obtain ⟨hb, hp⟩ := List.nodup_cons.mp hp
  have ab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
  have ay : a ≠ y := fun e => ha (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have az : a ≠ z := fun e => ha (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have bY : b ≠ y := fun e => hb (e ▸ List.mem_cons_self)
  have bz : b ≠ z := fun e => hb (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have yz : y ≠ z := fun e => (List.nodup_cons.mp hp).1 (e ▸ List.mem_cons_self)
  have ma : a ∈ xs := hs a List.mem_cons_self
  have mb : b ∈ xs := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
  have my : y ∈ xs := hs y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mz : z ∈ xs := hs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have pa : without a [a, b] = [b] := by rw [without_same, without_other ab.symm]; rfl
  have pb : without b [a, b] = [a] := by rw [without_other ab, without_same]; rfl
  have py : without y [a, b] = [a, b] := by rw [without_other ay, without_other bY]; rfl
  have pz : without z [a, b] = [a, b] := by rw [without_other az, without_other bz]; rfl
  -- Two words that are the same without a letter are the same.
  have clash {m : α} {u w v : List α} (hm : m ∈ xs) (hw : F w) (hv : F v) (e₁ : without m w = u) (e₂ : without m v = u)
      (no : without m [a, b] ≠ u) : w = v := h.one m hm w v hw hv (e₁.trans e₂.symm) fun e => no (e.symm.trans e₁)
  -- `b a` is a word.
  have ba : F [b, a] := by
    obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.two a ma
    rcases from_one (h.word w hw).1 (e₁.trans pa) with rfl | rfl | rfl
    · rcases from_one (h.word v hv).1 (e₂.trans pa) with rfl | rfl | rfl
      · exact (ne rfl).elim
      · exact (h.absent hv).elim
      · exact hv
    · exact (h.absent hw).elim
    · exact hw
  have nil {m : α} : without m ([] : List α) = [] := rfl
  have two {x t : α} (h : [a, b] = [x, t]) : a = x ∧ b = t := by cases h; exact ⟨rfl, rfl⟩
  -- So `y a b` is one.
  have yab : F [y, a, b] := by
    obtain ⟨w, hw, e⟩ := h.some b mb [y, a] (List.nodup_cons.mpr
      ⟨fun h => ay (List.mem_singleton.mp h).symm, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨my, bY.symm⟩
        · cases List.mem_singleton.mp hx; exact ⟨ma, ab⟩
    rcases from_two (h.word w hw).1 e with rfl | rfl | rfl | rfl
    · refine (h.no_pair my ma ay.symm ?_ hw).elim
      rw [pa]; exact fun h => bY (List.cons.inj h).1
    · cases clash my hw ba (u := [b, a]) (by simp only [without_same, without_other bY, without_other ay, nil])
        (by simp only [without_other bY, without_other ay, nil]) (by rw [py]; exact fun h => ab (two h).1)
    · cases clash my hw ba (u := [b, a]) (by simp only [without_same, without_other bY, without_other ay, nil])
        (by simp only [without_other bY, without_other ay, nil]) (by rw [py]; exact fun h => ab (two h).1)
    · exact hw
  have ya {w : List α} (hw : F w) (e : without z w = [y, a]) : w = [z, y, a] :=
    clash mz hw h₂ e (by simp only [without_same, without_other yz, without_other az, nil])
      (by rw [pz]; exact fun h => ay (two h).1)
  have yab' {w : List α} (hw : F w) (e : without z w = [y, a, b]) : w = [y, a, b] :=
    clash mz hw yab e (by simp only [without_other yz, without_other az, without_other bz, nil])
      (by rw [pz]; exact fun h => nomatch h)
  have byz {w : List α} (hw : F w) (e : without a w = [b, y, z]) : w = [b, y, z] :=
    clash ma hw h₁ e (by simp only [without_other ab.symm, without_other ay.symm, without_other az.symm, nil])
      (by rw [pa]; exact fun h => nomatch h)
  -- And `y b a z`.
  have ybaz : F [y, b, a, z] := by
    obtain ⟨w, hw, e⟩ := h.some b mb [y, a, z] (List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with h | h
        · exact ay h.symm
        · exact yz (List.mem_singleton.mp h), List.nodup_cons.mpr
        ⟨fun h => az (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨my, bY.symm⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨ma, ab⟩
          · cases List.mem_singleton.mp hx; exact ⟨mz, bz.symm⟩
    rcases from_three (h.word w hw).1 e with rfl | rfl | rfl | rfl | rfl
    · cases ya hw (by simp only [without_same, without_other yz, without_other az, nil]); exact (yz rfl).elim
    · cases byz hw (by simp only [without_same, without_other ab.symm, without_other ay.symm, without_other az.symm, nil])
    · exact hw
    · cases yab' hw (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])
    · cases yab' hw (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])
  have yba {w : List α} (hw : F w) (e : without z w = [y, b, a]) : w = [y, b, a, z] :=
    clash mz hw ybaz e (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])
      (by rw [pz]; exact fun h => nomatch h)
  -- Nothing is left for `y z a`.
  obtain ⟨w, hw, e⟩ := h.some b mb [y, z, a] (List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact yz h
      · exact ay (List.mem_singleton.mp h).symm, List.nodup_cons.mpr
      ⟨fun h => az (List.mem_singleton.mp h).symm, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨my, bY.symm⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨mz, bz.symm⟩
        · cases List.mem_singleton.mp hx; exact ⟨ma, ab⟩
  rcases from_three (h.word w hw).1 e with rfl | rfl | rfl | rfl | rfl
  · cases ya hw (by simp only [without_same, without_other yz, without_other az, nil]); exact yz rfl
  · cases byz hw (by simp only [without_same, without_other ab.symm, without_other ay.symm, without_other az.symm, nil])
  · cases yba hw (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])
    exact az rfl
  · cases yba hw (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])
    exact bz rfl
  · cases yab' hw (by simp only [without_same, without_other yz, without_other az, without_other bz, nil])

end Lone

/-- **In a bijective table, a word of three letters read backwards is a word too.** -/
theorem Fam.turned (h : Fam xs F) {a m b : α} (hf : F [a, m, b]) : F [b, m, a] := by
  obtain ⟨hn, hs⟩ := h.word _ hf
  obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
  have am : a ≠ m := fun e => ha (e ▸ List.mem_cons_self)
  have ab : a ≠ b := fun e => ha (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have mb : m ≠ b := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)
  have ma := hs a List.mem_cons_self
  have mm := hs m (List.mem_cons_of_mem _ List.mem_cons_self)
  have mB := hs b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nil {m : α} : without m ([] : List α) = [] := rfl
  obtain ⟨w, hw, e⟩ := h.some m mm [b, a] (List.nodup_cons.mpr
    ⟨fun h => ab (List.mem_singleton.mp h).symm, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨mB, mb.symm⟩
      · cases List.mem_singleton.mp hx; exact ⟨ma, am⟩
  rcases Lone.from_two (h.word w hw).1 e with rfl | rfl | rfl | rfl
  · exact (h.no_pair _ _ hw).elim
  · cases h.one a ma _ _ hw hf (by simp only [without_same, without_other ab.symm, without_other am.symm, nil])
    exact hw
  · exact hw
  · cases h.one b mB _ _ hw hf (by simp only [without_same, without_other ab, without_other mb, nil])
    exact hw

/-- The words with the letters of `a, m, b` and another one in the middle. -/
def others : List α → List (List α)
  | [a, m, b] => [[m, a, b], [a, b, m], [m, b, a], [b, a, m]]
  | _ => []

/-- **Only one of three letters is in the middle.** -/
theorem Fam.middle (h : Fam xs F) {w v : List α} (hw : F w) (hv : F v) (hm : v ∈ others w) : False := by
  have nil {m : α} : without m ([] : List α) = [] := rfl
  have key : ∀ {a m b : α}, F [a, m, b] → ¬ F [m, a, b] ∧ ¬ F [a, b, m] := fun {a m b} hf => by
    obtain ⟨hn, hs⟩ := h.word _ hf
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have am : a ≠ m := fun e => ha (e ▸ List.mem_cons_self)
    have mb : m ≠ b := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)
    have mm := hs m (List.mem_cons_of_mem _ List.mem_cons_self)
    constructor <;> intro hv
    · exact am (List.cons.inj (h.one m mm _ _ hf hv
        (by simp only [without_same, without_other am, without_other mb.symm, nil]))).1
    · exact mb (List.cons.inj (List.cons.inj (h.one m mm _ _ hf hv
        (by simp only [without_same, without_other am, without_other mb.symm, nil]))).2).1
  match w, hw, hm with
  | [a, m, b], hw, hm =>
    have h₁ := key hw
    have h₂ := key (h.turned hw)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h₁.1 hv
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h₁.2 hv
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h₂.1 hv
    cases List.mem_singleton.mp hm
    exact h₂.2 hv

end Cleap.Trace.Obs.FieldsEnv.Bij
