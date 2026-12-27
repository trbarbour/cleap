import Cleap.Bridge.REP84Faces

/-!
# Cleap.Bridge.REP112Weigh: weights that show how many tails too many a table has (step REP112)

doc/TASK-LEAN-AFTER-1033.md; doc/DESIGN.md D24, D33, Q22. A table for the fields `xs` with the surplus `rs` (step REP84) has
one tail for each demand, that is, for each field `m` and each list `u` over the others, and one more for each list of `rs`
that is `u` without `m`.

Give each demand a weight, any whole number. A tail weighs as much as the demands together that it serves.

* **`Surplus.balance`**: the tails of the table weigh as much as all demands and the lists of `rs` together.
* **`Surplus.prune`**: some tails `F` are known to be there. If no other tail weighs more than zero, and no list of `rs`
  less than `- s`, then all demands weigh at most as much as `F` and `s` for each list of `rs`. So weights for which this is
  false show that `F` can't be completed. Nothing has to be known about the weights, about `rs`, or about how they were found.
* `Surplus.map`: other names for the fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Extra

/-! ## Sums -/

/-- The sum of `f` over a list. -/
def total {β : Type} (f : β → Int) : List β → Int
  | [] => 0
  | x :: l => f x + total f l

section
variable {β γ : Type} {f g : β → Int}

theorem total_append : ∀ {l k : List β}, total f (l ++ k) = total f l + total f k
  | [], _ => (Int.zero_add _).symm
  | x :: l, k => by
    show f x + total f (l ++ k) = f x + total f l + total f k
    rw [total_append, Int.add_assoc]

theorem total_perm {l k : List β} (h : l.Perm k) : total f l = total f k := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (f x + ·) ih
  | swap x y l => exact Int.add_left_comm ..
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_map {h : γ → β} : ∀ {l : List γ}, total f (l.map h) = total (fun x => f (h x)) l
  | [] => rfl
  | x :: _ => congrArg (f (h x) + ·) total_map

theorem total_congr : ∀ {l : List β}, (∀ x ∈ l, f x = g x) → total f l = total g l
  | [], _ => rfl
  | x :: l, h => by
    show f x + total f l = g x + total g l
    rw [h x List.mem_cons_self, total_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem total_add : ∀ {l : List β}, total (fun x => f x + g x) l = total f l + total g l
  | [] => rfl
  | x :: l => by
    show f x + g x + total _ l = f x + total f l + (g x + total g l)
    rw [total_add]; omega

theorem total_zero : ∀ {l : List β}, total (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => (Int.zero_add _).trans (total_zero (l := l))

/-- Two sums change places. -/
theorem total_swap {h : β → γ → Int} {k : List γ} : ∀ {l : List β},
    total (fun x => total (h x) k) l = total (fun y => total (fun x => h x y) l) k
  | [] => total_zero.symm
  | x :: l => by
    show total (h x) k + total _ l = _
    rw [total_swap, ← total_add]; rfl

theorem total_le {s : Int} : ∀ {l : List β}, (∀ x ∈ l, f x ≤ s) → total f l ≤ s * l.length
  | [], _ => Int.le_of_eq (Int.mul_zero s).symm
  | x :: l, h => by
    have := h x List.mem_cons_self
    have ih := total_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    show f x + total f l ≤ s * ((l.length + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.mul_add]
    omega

end

/-! ## Weights -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs : List α} (y : α → List α → Int)

/-- What a tail weighs: the demands that it serves, together. -/
def weigh (xs v : List α) : Int := total (fun m => y m (without m v)) xs

/-- What all demands weigh. -/
def load (xs : List α) : Int := total (fun m => total (y m) (Extra.targets xs m)) xs

/-- **Both sides weigh the same**, for any weights. -/
theorem Surplus.balance (S : Surplus ws xs rs) : total (weigh y xs) ws = total (weigh y xs) rs + load y xs := by
  unfold weigh load
  rw [total_swap, total_swap (l := rs), ← total_add]
  refine total_congr fun m hm => ?_
  rw [← total_map (f := y m), ← total_map (f := y m) (l := rs), total_perm (S.all m hm), total_append]

/-- **The pruning rule.** The table is made of the tails `F`, which are known, and of others `R`, which aren't. -/
theorem Surplus.prune (S : Surplus ws xs rs) {F R : List (List α)} (p : ws.Perm (F ++ R)) {s : Int}
    (rest : ∀ v ∈ R, weigh y xs v ≤ 0) (low : ∀ r ∈ rs, -s ≤ weigh y xs r) :
    load y xs ≤ total (weigh y xs) F + s * rs.length := by
  have b := S.balance y
  rw [total_perm p, total_append] at b
  have h₁ := total_le rest
  have h₂ : 0 ≤ total (weigh y xs) rs + s * rs.length := by
    clear b S
    induction rs with
    | nil => rw [List.length_nil]; show (0 : Int) ≤ 0 + s * 0; omega
    | cons r rs ih =>
      have := ih fun x hx => low x (List.mem_cons_of_mem _ hx)
      have := low r List.mem_cons_self
      show 0 ≤ weigh y xs r + total (weigh y xs) rs + s * ((rs.length + 1 : Nat) : Int)
      rw [Int.natCast_add, Int.mul_add]
      omega
  rw [Int.zero_mul] at h₁
  omega

end

/-! ## Names -/

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} {xs : List α}

theorem without_names (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) {m : α} (hm : m ∈ xs) : ∀ {v : List α}, (∀ x ∈ v, x ∈ xs) →
    without (f m) (v.map f) = (without m v).map f
  | [], _ => rfl
  | x :: v, h => by
    have ih := without_names hf hm fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons]
    by_cases e : x = m
    · rw [e, without_same, without_same, ih]
    · rw [without_other e, without_other fun e' => e (hf x (h x List.mem_cons_self) m hm e'), ih, List.map_cons]

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_names (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : ∀ {v : List α}, v.Nodup → (∀ x ∈ v, x ∈ xs) →
    (v.map f).Nodup
  | [], _, _ => .nil
  | x :: v, hn, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hx' => ?_, nodup_names hf hn fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx'
    exact hx (hf y (h y (List.mem_cons_of_mem _ hy)) x (h x List.mem_cons_self) e ▸ hy)

omit [DecidableEq α] [DecidableEq β] in
/-- A list of the names is a list of fields under these names. -/
theorem of_names : ∀ {u : List β}, (∀ x ∈ u, x ∈ xs.map f) → ∃ v : List α, v.map f = u ∧ ∀ x ∈ v, x ∈ xs
  | [], _ => ⟨[], rfl, nofun⟩
  | x :: u, h => by
    obtain ⟨v, rfl, hv⟩ := of_names fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (h x List.mem_cons_self)
    exact ⟨y :: v, rfl, fun z hz => (List.mem_cons.mp hz).elim (· ▸ hy) (hv z)⟩

omit [DecidableEq α] [DecidableEq β] in
theorem names_inj (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : ∀ {a b : List α}, (∀ x ∈ a, x ∈ xs) → (∀ x ∈ b, x ∈ xs) →
    a.map f = b.map f → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, ha, hb, e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    rw [hf x (ha x List.mem_cons_self) y (hb y List.mem_cons_self) e₁, names_inj hf
      (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) e₂]

/-- **Other names for the fields**, different ones for different fields of `xs`. -/
theorem Surplus.map {ws rs : List (List α)} (S : Surplus ws xs rs) (hn : xs.Nodup) (hr : ∀ r ∈ rs, ∀ x ∈ r, x ∈ xs)
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : Surplus (ws.map (List.map f)) (xs.map f) (rs.map (List.map f)) where
  nodup _ h := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact nodup_names hf (S.nodup v hv) (S.over v hv)
  over _ h x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (S.over v hv y hy)
  all _ h := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    have move {l : List (List α)} (hl : ∀ v ∈ l, ∀ x ∈ v, x ∈ xs) :
        (l.map (List.map f)).map (without (f m)) = (l.map (without m)).map (List.map f) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun v hv => without_names hf hm (hl v hv)
    rw [move S.over, move hr]
    refine ((S.all m hm).map _).trans ?_
    rw [List.map_append]
    refine .append_left _ (same_perm (targets_nodup (nodup_names hf hn fun _ h => h) _) ?_ fun u => ?_)
    · exact List.pairwise_map.mpr ((targets_nodup hn m).imp_of_mem fun ha hb ne e => ne (names_inj hf
        (fun x hx => ((mem_targets.mp ha).2 x hx).1) (fun x hx => ((mem_targets.mp hb).2 x hx).1) e))
    · rw [mem_targets, List.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨h₁, h₂⟩ := mem_targets.mp hv
        refine ⟨nodup_names hf h₁ fun x hx => (h₂ x hx).1, fun _ hx₀ => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
        exact ⟨List.mem_map_of_mem (h₂ x hx).1, fun e => (h₂ x hx).2 (hf x (h₂ x hx).1 m hm e)⟩
      · rintro ⟨h₁, h₂⟩
        obtain ⟨v, rfl, hv⟩ := of_names fun x hx => (h₂ x hx).1
        refine ⟨v, mem_targets.mpr ⟨(List.pairwise_map.mp h₁).imp fun h e => h (congrArg f e), fun x hx => ⟨hv x hx, ?_⟩⟩, rfl⟩
        exact fun e => (h₂ _ (List.mem_map_of_mem hx)).2 (congrArg f e)

end

end Cleap.Trace.Obs.FieldsEnv.Rest
