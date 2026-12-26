import Cleap.Bridge.REP38Parity

/-!
# Cleap.Bridge.REP46Cover: a check that makes a family of orders enough (step REP46)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. An order asks for some fields `g`, the result, and more fields:
the *tail*. After the result either nothing more tells the two programs apart, or a field `m` is known in both
(`one_known`, step REP38). In the second case `m` can be put into a tail or taken out of it (`Known.drop_iff`). So a tail
`t` needs no test of its own, if for every field `m` that is left some tested tail is the same up to `m`, and some tested
tail has `m`, in case `t` has it. The second condition is for the value: that `m` is known in both doesn't say that it is
one value.

* **`Passes`**: this condition for a list of tails, with all tails of step REP29 as targets. It mentions no program.
* `passes`, `covers`: two ways to compute it. The second compares fewer lists.
* **`Meets`**: the condition for a family of orders, at every list of fields before the result.
* **`enough`**: a family that meets it decides every client. This is about families of any kind, for bits in any nesting.
* `family`, `family_meets`: a family given by patterns over numbered fields, checked once for each number of fields left.

The converse of `enough` isn't claimed: a family may decide and not meet the condition.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

/-! ## The condition -/

section Condition

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The tail without the field `m`. -/
def without (m : α) (t : List α) : List α := t.filter fun x => !decide (x = m)

/-- The tail `t` follows from the tested tails `ws`, when `m` is the field that is known in both programs. -/
def Follows (ws : List (List α)) (t : List α) (m : α) : Prop :=
  (∃ w ∈ ws, without m w = without m t) ∧ (m ∈ t → ∃ w ∈ ws, m ∈ w)

/-- **The condition**: the result has a test, and each target follows, whichever of the fields `xs` is known. -/
def Passes (ws ts : List (List α)) (xs : List α) : Prop := [] ∈ ws ∧ ∀ m ∈ xs, ∀ t ∈ ts, Follows ws t m

/-- The same, computed. The tested tails without `m` are made once for each `m`. -/
def passes (ws ts : List (List α)) (xs : List α) : Bool :=
  ws.contains [] && xs.all fun m =>
    let us := ws.map (without m)
    let has := ws.any (·.contains m)
    ts.all fun t => us.contains (without m t) && (has || !t.contains m)

theorem passes_iff {ws ts : List (List α)} {xs : List α} : passes ws ts xs = true ↔ Passes ws ts xs := by
  unfold passes Passes Follows
  rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true]
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr Iff.rfl ?_)
  rw [List.all_eq_true]
  refine forall_congr' fun t => imp_congr Iff.rfl ?_
  rw [Bool.and_eq_true, List.contains_iff_mem, List.mem_map, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true']
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨w, hw, h⟩ | h) hm
    · exact ⟨w, hw, List.contains_iff_mem.mp h⟩
    · rw [List.contains_iff_mem.mpr hm] at h; cases h
  · intro h
    cases ht : t.contains m with
    | false => exact .inr rfl
    | true =>
      obtain ⟨w, hw, hm⟩ := h (List.contains_iff_mem.mp ht)
      exact .inl ⟨w, hw, List.contains_iff_mem.mpr hm⟩

/-- **A shorter check**: up to `m`, a tail is a list without repetitions over the other fields. So these lists are
compared, and not the tails themselves. -/
def covers (ws : List (List α)) (xs : List α) : Bool :=
  ws.contains [] && xs.all fun m =>
    let us := ws.map (without m)
    ws.any (·.contains m) && (seqs (without m xs) xs.length).all us.contains

/-- It implies the condition for any targets, with or without the tails that have every field. -/
theorem covers_passes {ws ts : List (List α)} {xs : List α} (h : covers ws xs = true)
    (ht : ∀ t ∈ ts, t ∈ seqs xs xs.length) : Passes ws ts xs := by
  unfold covers at h
  rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  refine ⟨h.1, fun m hm t hts => ?_⟩
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp (h.2 m hm)
  have hd := nodup_of_mem_seqs (ht t hts)
  have sub : (without m t).Sublist t := List.filter_sublist
  have mem : without m t ∈ seqs (without m xs) xs.length :=
    mem_seqs_of (hd.sublist sub) (fun x hx => List.mem_filter.mpr
      ⟨of_mem_seqs (ht t hts) x (sub.subset hx), (List.mem_filter.mp hx).2⟩)
      (Nat.le_trans sub.length_le (length_le_of_nodup hd (of_mem_seqs (ht t hts))))
  constructor
  · exact List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h₂ _ mem))
  · intro _
    obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h₁
    exact ⟨w, hw, List.contains_iff_mem.mp h⟩

theorem Passes.mono {ws ws' ts : List (List α)} {xs : List α} (h : Passes ws ts xs) (hs : ∀ w ∈ ws, w ∈ ws') :
    Passes ws' ts xs :=
  ⟨hs _ h.1, fun m hm t ht =>
    let ⟨⟨w, hw, e⟩, h₂⟩ := h.2 m hm t ht
    ⟨⟨w, hs w hw, e⟩, fun hmt => let ⟨w, hw, h⟩ := h₂ hmt; ⟨w, hs w hw, h⟩⟩⟩

theorem without_map {f : α → β} (hf : ∀ x y, f x = f y → x = y) (m : α) : ∀ t : List α,
    without (f m) (t.map f) = (without m t).map f
  | [] => rfl
  | x :: t => by
    have ih := without_map hf m t
    unfold without at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
    by_cases h : x = m
    · rw [decide_eq_true h, decide_eq_true (congrArg f h)]; rfl
    · rw [decide_eq_false h, decide_eq_false fun e => h (hf _ _ e)]; rfl

/-- The condition doesn't depend on the names of the fields. -/
theorem Follows.map {f : α → β} (hf : ∀ x y, f x = f y → x = y) {ws : List (List α)} {t : List α} {m : α}
    (h : Follows ws t m) : Follows (ws.map (List.map f)) (t.map f) (f m) := by
  obtain ⟨⟨w, hw, e⟩, h₂⟩ := h
  refine ⟨⟨w.map f, List.mem_map_of_mem hw, by rw [without_map hf, without_map hf, e]⟩, fun hm => ?_⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
  cases hf _ _ e
  obtain ⟨w, hw, h⟩ := h₂ hx
  exact ⟨w.map f, List.mem_map_of_mem hw, List.mem_map_of_mem h⟩

end Condition

/-! ## Why it is enough -/

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- **A field that is known in both makes no difference to a tail.** -/
theorem Known.drop_iff {P P' : ID → Option Nat} {D E : DecisionMap} {m : Leaf c} (h : Known d D E m) :
    ∀ (t g : List (Leaf c)), At d P P' D E (g ++ without m t) ↔ At d P P' D E (g ++ t)
  | [], _ => Iff.rfl
  | x :: t, g => by
    unfold without
    rw [List.filter_cons]
    by_cases hx : x = m
    · subst hx
      rw [decide_eq_true rfl]
      exact (h.drop_iff t g).trans ⟨h.put, h.take⟩
    · rw [decide_eq_false hx]
      have := h.drop_iff (P := P) (P' := P') t (g ++ [x])
      rwa [List.append_assoc, List.append_assoc] at this

/-- **A tail that follows from the tested ones needs no test.** -/
theorem follows_sound {g t : List (Leaf c)} {ws : List (List (Leaf c))} (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) [])) (hw : ∀ w ∈ ws, SameOn d e e' (order g w))
    (h : ∀ m, m ∉ g → Follows ws t m) : SameOn d e e' (order g t) := by
  refine one_known h₀ first fun {D E m} hm hT ⟨v, hv⟩ ⟨w, hw'⟩ aft => ?_
  obtain ⟨⟨u, hu, eq⟩, h₂⟩ := h m hm
  have T := aft u (hw u hu)
  by_cases hmu : m ∈ u
  · have K := known_of hT hv hw' hmu T
    exact (K.drop_iff t []).mp (eq ▸ (K.drop_iff u []).mpr T)
  by_cases hmt : m ∈ t
  · obtain ⟨u', hu', hmu'⟩ := h₂ hmt
    have K := known_of hT hv hw' hmu' (aft u' (hw u' hu'))
    exact (K.drop_iff t []).mp (eq ▸ (K.drop_iff u []).mpr T)
  · have keep : ∀ {s : List (Leaf c)}, m ∉ s → without m s = s := fun hs =>
      List.filter_eq_self.mpr fun x hx => by
        rw [decide_eq_false fun eq : x = m => hs (eq ▸ hx)]; rfl
    rw [keep hmu, keep hmt] at eq
    exact eq ▸ T

/-- The tails that the family `F` has for the fields `g`. -/
def tailsAt (F : List (List (Leaf c) × List (Leaf c))) (g : List (Leaf c)) : List (List (Leaf c)) :=
  (F.filter fun o => decide (o.1 = g)).map (·.2)

theorem mem_tailsAt {F : List (List (Leaf c) × List (Leaf c))} {g t : List (Leaf c)} : t ∈ tailsAt F g ↔ (g, t) ∈ F := by
  unfold tailsAt
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨g', t'⟩, h, rfl⟩
    obtain ⟨hF, e⟩ := List.mem_filter.mp h
    cases of_decide_eq_true e
    exact hF
  · exact fun h => ⟨_, List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

/-- **The condition for a family of orders**: at each list of fields before the result, for each tail of step REP29. -/
def Meets (F : List (List (Leaf c) × List (Leaf c))) : Prop :=
  ∀ g ∈ parts (Leaf.all c), Passes (tailsAt F g) (afters g) (rest g)

/-- What all clients can't tell apart, no order tells apart: also none that asks for every field. -/
theorem order_of_clients
    (h : ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) :
    ∀ g t : List (Leaf c), SameOn d e e' (order g t)
  | [], t => client_iff.mp (h (client res (t.map field)))
  | l :: g, t => client_iff.mp (h (client (.fst l) (order g t)))

/-- **A family that meets the condition decides every client** that shares the result of a piece in this environment. -/
theorem enough {F : List (List (Leaf c) × List (Leaf c))} (hF : Meets F) : (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  refine ⟨fun h => fields_iff.mp ?_, fun h o _ => order_of_clients h o.1 o.2⟩
  -- The result has a test after any fields, in any order.
  have none_ : ∀ g : List (Leaf c), SameOn d e e' (order g []) := fun g => by
    let s := (Leaf.all c).filter fun l => decide (l ∈ g)
    exact before (fun l hl => of_decide_eq_true (List.mem_filter.mp hl).2)
      (fun l hl => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true hl⟩)
      (h (s, []) (mem_tailsAt.mp (hF s (filter_parts _ _)).1))
  rintro ⟨g, t⟩ ho
  obtain ⟨g', hg, ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨t', ht, eq⟩ := List.mem_map.mp ho
  cases eq
  exact follows_sound (none_ g) (fun l _ => none_ _) (fun w hw => h (g, w) (mem_tailsAt.mp hw)) fun m hm =>
    (hF g hg).2 m (mem_rest.mpr hm) t ht

/-! ## Families given by patterns -/

/-- For each number of fields that are left, tails over these fields, by number. -/
abbrev Patterns : Type := (k : Nat) → List (List (Fin k))

/-- The numbers of the fields. -/
def digits (k : Nat) : List (Fin k) := List.finRange k
/-- The tails of step REP29 over numbered fields. -/
def targets (k : Nat) : List (List (Fin k)) :=
  (seqs (digits k) k).filter fun t => decide (t.length ≤ 1) || decide (t.length < k)

/-- The family: after each list of fields, and the result, the patterns for the fields that are left, in their order. -/
def family (T : Patterns) (c : Ty) : List (List (Leaf c) × List (Leaf c)) :=
  (parts (Leaf.all c)).flatMap fun g => (T (rest g).length).map fun w => (g, w.map (rest g).get)

/-- A list over the members of `xs`, by their places. -/
theorem places {α : Type} {xs : List α} : ∀ t : List α, (∀ x ∈ t, x ∈ xs) → ∃ w : List (Fin xs.length), w.map xs.get = t
  | [], _ => ⟨[], rfl⟩
  | x :: t, h => by
    obtain ⟨w, hw⟩ := places t fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨i, hi⟩ := List.get_of_mem (h x List.mem_cons_self)
    exact ⟨i :: w, by rw [List.map_cons, hw, hi]⟩

theorem get_inj {α : Type} {xs : List α} (h : xs.Nodup) (i j : Fin xs.length) (e : xs.get i = xs.get j) : i = j :=
  Fin.ext (h.getElem_inj.mp e)

theorem rest_nodup (g : List (Leaf c)) : (rest g).Nodup := (nodup_all c).sublist List.filter_sublist

/-- **Patterns that pass for each number of fields give a family that meets the condition**, in every nesting. -/
theorem family_meets {T : Patterns} (h : ∀ k ≤ (Leaf.all c).length, passes (T k) (targets k) (digits k) = true) :
    Meets (family T c) := by
  intro g hg
  have hk : (rest g).length ≤ (Leaf.all c).length := List.length_filter_le ..
  have H := passes_iff.mp (h _ hk)
  have mem : ∀ w ∈ T (rest g).length, w.map (rest g).get ∈ tailsAt (family T c) g := fun w hw =>
    mem_tailsAt.mpr (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)
  refine ⟨mem [] H.1, fun m hm t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp ht
  obtain ⟨w, rfl⟩ := places t (of_mem_seqs h₁)
  obtain ⟨i, rfl⟩ := List.get_of_mem hm
  have hn : w.Nodup := (List.pairwise_map.mp (nodup_of_mem_seqs h₁)).imp fun h e => h (congrArg _ e)
  have hw : w ∈ targets (rest g).length := by
    refine List.mem_filter.mpr ⟨mem_seqs (fun i => List.mem_finRange i) hn ?_, by rwa [List.length_map] at h₂⟩
    have := length_le_of_nodup hn fun i _ => List.mem_finRange i
    rwa [List.length_finRange] at this
  obtain ⟨⟨u, hu, e⟩, h₂⟩ := (H.2 i (List.mem_finRange i) w hw).map (get_inj (rest_nodup g))
  have sub : ∀ u ∈ (T (rest g).length).map (List.map (rest g).get), u ∈ tailsAt (family T c) g := fun u hu => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact mem w hw
  exact ⟨⟨u, sub u hu, e⟩, fun hm => let ⟨u, hu, h⟩ := h₂ hm; ⟨u, sub u hu, h⟩⟩

end Cleap.Trace.Obs.FieldsEnv
