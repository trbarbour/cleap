import Cleap.Bridge.REP41Shared

/-!
# Cleap.Bridge.REP41Draws: histories that draw every field, kept apart from the counts of values (step REP41)

doc/TASK-LEAN-AFTER-692.md, "REP41"; doc/DESIGN.md Q22. A program may draw the constructor and the fields of **all** the
constructors before it looks at any of them. Its histories are then more than the values, because a value stands once for each
way to draw the fields that it doesn't have. This module counts them, so that the two numbers can't be confused.

* `Draw t`: a history. `Draw.value`: its value. `draws`: all of them.
* `drawn` (`draws_length`): how many there are, a product where `Ty.size` has a sum.
* **`count_weight`: `v.weight` histories give the value `v`**, a product over the fields that were drawn and aren't in `v`.
* `count_histories`: the histories that satisfy a condition are the weights of the values that satisfy it, added up. So an
  observation's count can't be found from its histories by one common factor (see the tests).
-/

namespace Cleap.REP41

namespace Ty

mutual

/-- How many ways there are to draw everything, and a constructor. -/
def drawn : {k : Kind} → Ty k → Nat
  | _, .data cs => cs.drawn
  | _, .none => 0
  | _, .alt fs cs => fs.drawn * cs.unread + fs.drawn * cs.drawn
  | _, .nil => 1
  | _, .field t fs => t.drawn * fs.drawn

/-- How many ways there are to draw the fields of all the constructors, without choosing one. -/
def unread : {k : Kind} → Ty k → Nat
  | _, .data cs => cs.drawn
  | _, .none => 1
  | _, .alt fs cs => fs.drawn * cs.unread
  | _, .nil => 1
  | _, .field t fs => t.drawn * fs.drawn

end

end Ty

/-- **A history**: a constructor with a history for each of its fields, and one of the `unread` histories of the others. Nothing
looks at the latter, so they are only numbered. -/
inductive Draw : {k : Kind} → Ty k → Type
  | con {cs : Ty .alts} : Draw cs → Draw (.data cs)
  | here {fs : Ty .fields} {cs : Ty .alts} : Draw fs → Fin cs.unread → Draw (.alt fs cs)
  | there {fs : Ty .fields} {cs : Ty .alts} : Fin fs.drawn → Draw cs → Draw (.alt fs cs)
  | unit : Draw .nil
  | pair {t : Ty .type} {fs : Ty .fields} : Draw t → Draw fs → Draw (.field t fs)

/-- The value of a history. -/
def Draw.value : {k : Kind} → {t : Ty k} → Draw t → Val t
  | _, _, .con d => .con d.value
  | _, _, .here d _ => .here d.value
  | _, _, .there _ d => .there d.value
  | _, _, .unit => .unit
  | _, _, .pair d d' => .pair d.value d'.value

/-- Every history. -/
def draws : {k : Kind} → (t : Ty k) → List (Draw t)
  | _, .data cs => (draws cs).map .con
  | _, .none => []
  | _, .alt fs cs => ((draws fs).flatMap fun d => (List.finRange cs.unread).map (.here d))
      ++ (List.finRange fs.drawn).flatMap fun i => (draws cs).map (.there i)
  | _, .nil => [.unit]
  | _, .field t fs => (draws t).flatMap fun d => (draws fs).map (.pair d)

theorem mem_draws : ∀ {k : Kind} {t : Ty k} (d : Draw t), d ∈ draws t
  | _, _, .con d => List.mem_map_of_mem (mem_draws d)
  | _, _, .here d i => List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, mem_draws d, List.mem_map_of_mem (List.mem_finRange i)⟩)
  | _, _, .there i d =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem (mem_draws d)⟩)
  | _, _, .unit => List.mem_cons_self
  | _, _, .pair d d' => List.mem_flatMap.mpr ⟨d, mem_draws d, List.mem_map_of_mem (mem_draws d')⟩

theorem nodup_flatMap {α β γ : Type} {f : α → β → γ} (hf : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') {l : List α}
    {m : List β} (hl : l.Nodup) (hm : m.Nodup) : (l.flatMap fun a => m.map (f a)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ => nodup_map (fun _ _ h => (hf _ _ _ _ h).2) hm,
    hl.imp fun hn x hx y hy h => hn ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact (hf _ _ _ _ h).1

theorem draws_nodup : ∀ {k : Kind} (t : Ty k), (draws t).Nodup
  | _, .data cs => nodup_map (fun _ _ h => by cases h; rfl) (draws_nodup cs)
  | _, .none => List.nodup_nil
  | _, .alt fs cs => by
    refine List.nodup_append.mpr ⟨nodup_flatMap (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) (draws_nodup fs)
        (List.nodup_finRange _),
      nodup_flatMap (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) (List.nodup_finRange _) (draws_nodup cs), ?_⟩
    intro a ha b hb h
    obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h
  | _, .nil => List.pairwise_singleton _ _
  | _, .field t fs => nodup_flatMap (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) (draws_nodup t) (draws_nodup fs)

/-- The number of histories. -/
theorem draws_length : ∀ {k : Kind} (t : Ty k), (draws t).length = t.drawn
  | _, .data cs => by simp only [draws, Ty.drawn, List.length_map, draws_length cs]
  | _, .none => rfl
  | _, .alt fs cs => by
    simp only [draws, Ty.drawn, List.length_append, List.length_flatMap, List.length_map, REP24.sum_const, List.length_finRange,
      draws_length fs, draws_length cs]
  | _, .nil => rfl
  | _, .field t fs => by
    simp only [draws, Ty.drawn, List.length_flatMap, List.length_map, REP24.sum_const, draws_length t, draws_length fs]

/-! ## The weight of a value -/

/-- **How many histories give a value**: the ways to draw the fields that it doesn't have. -/
def Val.weight : {k : Kind} → {t : Ty k} → Val t → Nat
  | _, _, .con v => v.weight
  | _, .alt _ cs, .here v => v.weight * cs.unread
  | _, .alt fs _, .there v => fs.drawn * v.weight
  | _, _, .unit => 1
  | _, _, .pair v w => v.weight * w.weight

theorem sum_flatMap {α β : Type} (g : α → List β) (f : β → Nat) : ∀ l : List α,
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap g f l]; rfl

/-- Any sum over the histories, by their values. -/
theorem sum_draws : ∀ {k : Kind} {t : Ty k} (f : Val t → Nat),
    ((draws t).map fun d => f d.value).sum = ((all t).map fun v => f v * v.weight).sum
  | _, .data cs, f => by
    simp only [draws, all, List.map_map]; exact sum_draws fun v : Val cs => f (.con v)
  | _, .none, _ => rfl
  | _, .alt fs cs, f => by
    simp only [draws, all, List.map_append, List.sum_append, List.map_map]
    refine congr (congrArg HAdd.hAdd ?_) ?_
    · refine (sum_flatMap _ _ _).trans ?_
      have e (d : Draw fs) : (((List.finRange cs.unread).map (Draw.here d)).map fun d => f d.value).sum
          = f (.here d.value) * cs.unread := by
        rw [List.map_map]
        exact (REP24.sum_const (f (.here d.value)) _).trans (by rw [List.length_finRange, Nat.mul_comm])
      simp only [e]
      rw [sum_mul_right, sum_draws fun v : Val fs => f (.here v), ← sum_mul_right]
      exact congrArg List.sum (List.map_congr_left fun _ _ => Nat.mul_assoc _ _ _)
    · refine (sum_flatMap _ _ _).trans ?_
      have e (i : Fin fs.drawn) : (((draws cs).map (Draw.there i)).map fun d => f d.value).sum
          = ((all cs).map fun v => f (.there v) * v.weight).sum := by
        rw [List.map_map]; exact sum_draws fun v : Val cs => f (.there v)
      simp only [e]
      rw [REP24.sum_const, List.length_finRange, Nat.mul_comm, ← sum_mul_right]
      exact congrArg List.sum (List.map_congr_left fun _ _ => (Nat.mul_assoc ..).trans (congrArg _ (Nat.mul_comm ..)))
  | _, .nil, f => congrArg (· + 0) (Nat.mul_one (f .unit)).symm
  | _, .field t fs, f => by
    simp only [draws, all]
    rw [sum_flatMap, sum_flatMap]
    have e (d : Draw t) : (((draws fs).map (Draw.pair d)).map fun d => f d.value).sum
        = ((all fs).map fun w => f (.pair d.value w) * w.weight).sum := by
      rw [List.map_map]; exact sum_draws fun w : Val fs => f (.pair d.value w)
    simp only [e]
    rw [sum_draws fun v : Val t => ((all fs).map fun w => f (.pair v w) * w.weight).sum]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    rw [← sum_mul_right, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ => (Nat.mul_assoc ..).trans (congrArg _ (Nat.mul_comm ..)))

/-- **For any condition on the value, the histories that satisfy it are the weights of the values that do, added up.** -/
theorem count_histories {k : Kind} {t : Ty k} (G : Val t → Bool) :
    ((draws t).countP fun d => G d.value) = (((all t).filter G).map Val.weight).sum := by
  rw [REP24.countP_sum, sum_draws fun v => (G v).toNat]
  induction all t with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : G v with
    | true => rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, Bool.toNat_true, Nat.one_mul]
    | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), Bool.toNat_false, Nat.zero_mul, Nat.zero_add]

/-- All of them: the weights add up to the number of histories, where the values add up to `Ty.size`. -/
theorem drawn_eq {k : Kind} (t : Ty k) : t.drawn = ((all t).map Val.weight).sum := by
  have h := sum_draws fun _ : Val t => 1
  simp only [Nat.one_mul] at h
  rw [← h, REP24.sum_const, Nat.mul_one, draws_length]

/-- **How many histories give one value.** -/
theorem count_weight {k : Kind} {t : Ty k} (v : Val t) : ((draws t).countP fun d => same d.value v) = v.weight := by
  rw [count_histories fun w => same w v]
  have h : ∀ {l : List (Val t)}, l.Nodup → v ∈ l → l.filter (same · v) = [v] := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons w l ih =>
      intro hn hv
      have hn := List.nodup_cons.mp hn
      cases hw : same w v with
      | true =>
        cases eq_of_same w v hw
        have hz : l.countP (same · v) = 0 := REP24.countP_zero fun x hx h => hn.1 (eq_of_same x v h ▸ hx)
        rw [List.filter_cons_of_pos
          (p := (same · v)) hw, List.eq_nil_of_length_eq_zero (List.countP_eq_length_filter.symm.trans hz)]
      | false =>
        rw [List.filter_cons_of_neg (by rw [hw]; exact Bool.false_ne_true)]
        refine ih hn.2 ((List.mem_cons.mp hv).resolve_left fun h => ?_)
        rw [h, same_refl] at hw; cases hw
  rw [h (all_nodup t) (mem_all v)]; rfl

end Cleap.REP41
