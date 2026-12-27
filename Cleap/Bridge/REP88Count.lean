import Cleap.Bridge.REP61Tight
import Cleap.Bridge.REP62Tight
import Cleap.Bridge.REP68Any

/-!
# Cleap.Bridge.REP88Count: how many families of the least size there are (step REP88)

doc/TASK-LEAN-AFTER-928.md; doc/DESIGN.md D24, D33, Q22. A set is a predicate here, so two lists with the same members give
one set, whatever their order and however often a member is there. `Counts P n` says that exactly `n` things satisfy `P`.

* **`tables`**: if there are `n` normalized tight tables for `k` letters, then there are `k! · n` tight tables for any `k`
  different fields. A table is the same as an order of the fields together with a normalized table.
* `Place`: the sets of tails that do for some fields that are left, with the least number of tails. **`place_iff`**: for two
  fields or more these are the tight tables. `place_none`, `place_one`: for none and for one there is one each. For one
  field it isn't the tight table.
* **`family_iff`**: a family of tidy orders is of the least size and decides every client exactly if it has such a set of
  tails after each choice of first fields, and these can be chosen one by one. **`families`**: so the numbers are
  multiplied.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Count

/-! ## To count -/

/-- **Exactly `n` things satisfy `P`.** -/
def Counts {γ : Type} (P : γ → Prop) (n : Nat) : Prop := ∃ T : List γ, T.Nodup ∧ (∀ x, x ∈ T ↔ P x) ∧ T.length = n

theorem length_le {γ : Type} : ∀ {S T : List γ}, S.Nodup → (∀ x ∈ S, x ∈ T) → S.length ≤ T.length
  | [], _, _, _ => Nat.zero_le _
  | x :: S, T, h, hs => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (hs x List.mem_cons_self)
    have := length_le (T := p ++ q) h fun y hy => by
      rcases List.mem_append.mp (hs y (List.mem_cons_of_mem _ hy)) with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact (hx hy).elim
        · exact List.mem_append_right _ h
    rw [List.length_append] at this
    rw [List.length_append, List.length_cons, List.length_cons]
    omega

section Counts
variable {γ δ : Type} {P : γ → Prop} {Q : δ → Prop} {m n : Nat}

/-- There is one number only. -/
theorem Counts.unique (h : Counts P m) (h' : Counts P n) : m = n := by
  obtain ⟨S, hS, eS, rfl⟩ := h
  obtain ⟨T, hT, eT, rfl⟩ := h'
  exact Nat.le_antisymm (length_le hS fun x hx => (eT x).mpr ((eS x).mp hx))
    (length_le hT fun x hx => (eS x).mpr ((eT x).mp hx))

theorem Counts.none (h : ∀ x, ¬ P x) : Counts P 0 := ⟨[], .nil, fun x => ⟨nofun, fun hx => (h x hx).elim⟩, rfl⟩

theorem Counts.one {a : γ} (h : ∀ x, P x ↔ x = a) : Counts P 1 :=
  ⟨[a], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun x => List.mem_singleton.trans (h x).symm, rfl⟩

theorem Counts.congr {P' : γ → Prop} (h : Counts P n) (e : ∀ x, P x ↔ P' x) : Counts P' n :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, fun x => (h₂ x).trans (e x), h₃⟩

/-- **One to one.** -/
theorem Counts.image (h : Counts P n) (f : γ → δ) (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (hf : ∀ y, Q y ↔ ∃ x, P x ∧ f x = y) : Counts Q n := by
  obtain ⟨T, hn, hm, rfl⟩ := h
  exact ⟨T.map f, nodup_map hn fun x hx y hy => inj x y ((hm x).mp hx) ((hm y).mp hy),
    fun y => List.mem_map.trans ((exists_congr fun x => and_congr_left' (hm x)).trans (hf y).symm), List.length_map _⟩

/-- **Two independent choices.** -/
theorem Counts.pairs (h : Counts P m) (h' : Counts Q n) : Counts (fun p : γ × δ => P p.1 ∧ Q p.2) (m * n) := by
  obtain ⟨S, hS, eS, rfl⟩ := h
  obtain ⟨T, hT, eT, rfl⟩ := h'
  refine ⟨S.flatMap fun x => T.map (x, ·), ?_, fun p => ?_, ?_⟩
  · clear eS
    induction S with
    | nil => exact .nil
    | cons x S ih =>
      obtain ⟨hx, hS⟩ := List.nodup_cons.mp hS
      refine List.nodup_append.mpr ⟨nodup_map hT fun _ _ _ _ e => (Prod.mk.inj e).2, ih hS, fun a ha b hb e => ?_⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', hx', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
      exact hx ((Prod.mk.inj e).1 ▸ hx')
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact ⟨(eS x).mp hx, (eT y).mp hy⟩
    · exact fun h => ⟨p.1, (eS _).mpr h.1, List.mem_map.mpr ⟨p.2, (eT _).mpr h.2, rfl⟩⟩
  · clear eS hS
    induction S with
    | nil => exact (Nat.zero_mul _).symm
    | cons x S ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

theorem counts_below : ∀ n, Counts (· < n) n
  | 0 => .none fun _ => Nat.not_lt_zero _
  | n + 1 => by
    obtain ⟨T, h₁, h₂, h₃⟩ := counts_below n
    refine ⟨n :: T, List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl n ((h₂ n).mp h), h₁⟩, fun x => ?_, congrArg (· + 1) h₃⟩
    rw [List.mem_cons, h₂, or_comm]
    exact Nat.lt_succ_iff_lt_or_eq.symm

end Counts

/-! ## Orders of the fields -/

/-- `1 · 2 · … · n`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem split_same {γ : Type} {x : γ} : ∀ {p q p' q' : List γ}, x ∉ p → x ∉ p' → p ++ x :: q = p' ++ x :: q' → p = p' ∧ q = q'
  | [], _, [], _, _, _, e => ⟨rfl, (List.cons.inj e).2⟩
  | [], _, y :: _, _, _, h', e => (h' ((List.cons.inj e).1 ▸ List.mem_cons_self)).elim
  | y :: _, _, [], _, h, _, e => (h ((List.cons.inj e).1 ▸ List.mem_cons_self)).elim
  | y :: p, _, z :: p', _, h, h', e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := split_same (fun h₁ => h (List.mem_cons_of_mem _ h₁)) (fun h₁ => h' (List.mem_cons_of_mem _ h₁)) e₂
    exact ⟨e₁ ▸ rfl, rfl⟩

/-- **`k` different things have `k!` orders.** -/
theorem counts_orders {γ : Type} : ∀ {xs : List γ}, xs.Nodup → Counts (fun ys : List γ => ys.Perm xs) (fact xs.length)
  | [], _ => .one fun _ => List.perm_nil
  | x :: xs, h => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    refine ((counts_orders h).pairs (counts_below (xs.length + 1))).image
      (fun p => p.1.take p.2 ++ x :: p.1.drop p.2) ?_ fun ys => ⟨fun hy => ?_, ?_⟩
    · rintro ⟨ys, i⟩ ⟨zs, j⟩ ⟨hy, hi⟩ ⟨hz, hj⟩ e
      dsimp only at hy hi hz hj e
      obtain ⟨e₁, e₂⟩ := split_same (fun h => hx (hy.mem_iff.mp (List.mem_of_mem_take h)))
        (fun h => hx (hz.mem_iff.mp (List.mem_of_mem_take h))) e
      have l := congrArg List.length e₁
      rw [List.length_take, List.length_take, hy.length_eq, hz.length_eq] at l
      have : i = j := by omega
      subst this
      rw [← List.take_append_drop i ys, e₁, e₂, List.take_append_drop]
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem (hy.mem_iff.mpr List.mem_cons_self)
      have hp : (p ++ q).Perm xs := (List.perm_middle.symm.trans hy).cons_inv
      refine ⟨(p ++ q, p.length), ⟨hp, ?_⟩, ?_⟩
      · have := hp.length_eq
        rw [List.length_append] at this
        show p.length < _
        omega
      · show (p ++ q).take p.length ++ x :: (p ++ q).drop p.length = _
        rw [List.take_left, List.drop_left]
    · rintro ⟨⟨zs, i⟩, ⟨hz, _⟩, rfl⟩
      exact List.perm_middle.trans ((List.take_append_drop i zs ▸ hz).cons x)

/-! ## Tables as sets -/

/-- The members of a list. Two lists have the same exactly if they differ only in the order and in repetitions. -/
abbrev members {γ : Type} (ws : List γ) : γ → Prop := fun w => w ∈ ws

variable {α : Type} [DecidableEq α]

/-- **The tight tables** of step REP61, as sets. -/
def Table (xs : List α) (F : List α → Prop) : Prop := ∃ ws, Tight ws xs ∧ F = members ws

/-- **The normalized ones**: the pairs run along `xs`. -/
def Normal (xs : List α) (F : List α → Prop) : Prop := ∃ ws, Tight ws xs ∧ Runs ws xs ∧ F = members ws

/-- The definitions of steps REP61 and REP62 agree, if the empty tail is there. -/
theorem tight_words {ws : List (List α)} {xs : List α} :
    Tight ws xs ↔ Search.Tight xs (· ∈ ws) ∧ [] ∈ ws ∧ ws.Nodup :=
  ⟨fun h => ⟨⟨fun w hw => ⟨h.nodup w hw, h.over w hw⟩, h.each, fun m hm w v hw hv => h.once m hm w hw v hv⟩,
      h.empty, h.distinct⟩,
    fun ⟨h, h₀, hn⟩ => ⟨h₀, hn, fun w hw => (h.word w hw).1, fun w hw => (h.word w hw).2, h.some,
      fun m hm w hw v hv => h.one m hm w v hw hv⟩⟩

/-! ## Other names -/

section Names
variable {β : Type} [DecidableEq β] {xs : List α} {ys : List β} {σ : β → α} {τ : α → β}

/-- `σ` and `τ` are names for each other's fields. -/
structure Names (xs : List α) (ys : List β) (σ : β → α) (τ : α → β) : Prop where
  to : ∀ y ∈ ys, σ y ∈ xs
  back : ∀ x ∈ xs, τ x ∈ ys
  left : ∀ y ∈ ys, τ (σ y) = y
  right : ∀ x ∈ xs, σ (τ x) = x

omit [DecidableEq α] [DecidableEq β] in
theorem Names.symm (N : Names xs ys σ τ) : Names ys xs τ σ := ⟨N.back, N.to, N.right, N.left⟩

omit [DecidableEq α] [DecidableEq β] in
theorem map_id' {f : α → α} : ∀ {w : List α}, (∀ x ∈ w, f x = x) → w.map f = w
  | [], _ => rfl
  | x :: w, h => by rw [List.map_cons, h x List.mem_cons_self, map_id' fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [DecidableEq α] [DecidableEq β] in
theorem Names.word (N : Names xs ys σ τ) {w : List β} (h : ∀ y ∈ w, y ∈ ys) : (w.map σ).map τ = w := by
  rw [List.map_map]; exact map_id' fun y hy => N.left y (h y hy)

omit [DecidableEq α] [DecidableEq β] in
/-- What is in a table with new names. -/
theorem Names.mem (N : Names xs ys σ τ) {ws : List (List α)} (hw : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs) {v : List β} :
    v ∈ ws.map (List.map τ) ↔ (∀ y ∈ v, y ∈ ys) ∧ v.map σ ∈ ws := by
  constructor
  · intro h
    obtain ⟨w, h', rfl⟩ := List.mem_map.mp h
    clear h
    refine ⟨fun y hy => ?_, (N.symm.word (hw w h')).symm ▸ h'⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact N.back x (hw w h' x hx)
  · exact fun h => List.mem_map.mpr ⟨_, h.2, N.word h.1⟩

/-- **A table stays tight**, if the names are different for these fields. -/
theorem Names.tight (N : Names xs ys σ τ) {ws : List (List α)} (h : Tight ws xs) : Tight (ws.map (List.map τ)) ys := by
  refine tight_words.mpr ⟨?_, List.mem_map.mpr ⟨[], h.empty, rfl⟩, nodup_map h.distinct fun w hw v hv e => ?_⟩
  · have := (tight_words.mp h).1.onto (σ := σ) (ys := ys) (fun x hx y hy e => by rw [← N.left x hx, e, N.left y hy]) N.to
    rwa [show (fun w => (∀ y ∈ w, y ∈ ys) ∧ w.map σ ∈ ws) = (· ∈ ws.map (List.map τ)) from
      funext fun w => propext (N.mem h.over).symm] at this
  · rw [← N.symm.word (h.over w hw), e, N.symm.word (h.over v hv)]

omit [DecidableEq α] [DecidableEq β] in
/-- And its pairs run along the new names. -/
theorem Names.runs {ws : List (List α)} (h : Runs ws xs) : Runs (ws.map (List.map τ)) (xs.map τ) :=
  List.pairwise_map.mpr (h.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)

omit [DecidableEq α] in
theorem getD_map {x₀ : α} (xs : List α) : (List.range xs.length).map (xs.getD · x₀) = xs := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h h' => ?_
  rw [List.getElem_map, List.getElem_range]
  exact (List.getElem_eq_getD x₀).symm

theorem idxOf_map {xs : List α} (hx : xs.Nodup) : xs.map (xs.idxOf ·) = List.range xs.length := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h h' => ?_
  rw [List.getElem_map, List.getElem_range]
  exact hx.idxOf_getElem i _

/-- The numbers `0`, `1`, `2`, … as names of the fields. -/
theorem numbers {xs : List α} (hx : xs.Nodup) (x₀ : α) :
    Names xs (List.range xs.length) (xs.getD · x₀) (xs.idxOf ·) where
  to i hi := by
    have h := List.mem_range.mp hi
    exact (List.getElem_eq_getD (h := h) x₀) ▸ List.getElem_mem h
  back x h := List.mem_range.mpr (List.idxOf_lt_length_of_mem h)
  left i hi := by
    have h := List.mem_range.mp hi
    show xs.idxOf (xs.getD i x₀) = i
    rw [← List.getElem_eq_getD (h := h) x₀]
    exact hx.idxOf_getElem i h
  right x h := by
    have h := List.idxOf_lt_length_of_mem h
    show xs.getD (xs.idxOf x) x₀ = x
    rw [← List.getElem_eq_getD (h := h) x₀]
    exact List.getElem_idxOf h

end Names

/-! ## All tables from the normalized ones -/

theorem range_pos {n : Nat} {i : Nat} (h : i ∈ List.range n) : i < n := List.mem_range.mp h

/-- The set `F` of words over numbers, with the fields `ys` in the place of the numbers. -/
def put (ys : List α) (F : List Nat → Prop) (w : List α) : Prop := (∀ x ∈ w, x ∈ ys) ∧ F (w.map (ys.idxOf ·))

/-- A normalized table over numbers becomes a table whose pairs run along `ys`. -/
theorem put_tight {ys : List α} (hy : ys.Nodup) (x₀ : α) {ws : List (List Nat)} (h : Tight ws (List.range ys.length))
    (hr : Runs ws (List.range ys.length)) : ∃ vs, Tight vs ys ∧ Runs vs ys ∧ put ys (members ws) = members vs := by
  have N := numbers hy x₀
  refine ⟨_, N.symm.tight h, ?_, funext fun w => propext (N.symm.mem h.over).symm⟩
  have := Names.runs (τ := (ys.getD · x₀)) hr
  rwa [getD_map] at this

/-- And each such table is one of these. -/
theorem put_all {ys : List α} (hy : ys.Nodup) (x₀ : α) {vs : List (List α)} (h : Tight vs ys) (hr : Runs vs ys) :
    ∃ F, Normal (List.range ys.length) F ∧ put ys F = members vs := by
  have N := numbers hy x₀
  have hr := Names.runs (τ := (ys.idxOf ·)) hr
  rw [idxOf_map hy] at hr
  refine ⟨_, ⟨_, N.tight h, hr, rfl⟩, funext fun w => propext ⟨fun hw => ?_, fun hw => ⟨h.over w hw, List.mem_map.mpr ⟨w, hw, rfl⟩⟩⟩⟩
  obtain ⟨v, hv, e⟩ := List.mem_map.mp hw.2
  rw [← N.symm.word hw.1, ← e, N.symm.word (h.over v hv)]
  exact hv

theorem put_inj {ys : List α} (hy : ys.Nodup) (x₀ : α) {F G : List Nat → Prop} (hF : Normal (List.range ys.length) F)
    (hG : Normal (List.range ys.length) G) (e : put ys F = put ys G) : F = G := by
  have N := numbers hy x₀
  have key : ∀ {F : List Nat → Prop}, Normal (List.range ys.length) F → ∀ v, F v ↔
      (∀ i ∈ v, i ∈ List.range ys.length) ∧ put ys F (v.map (ys.getD · x₀)) := by
    rintro F ⟨ws, h, _, rfl⟩ v
    constructor
    · intro hv
      have hi := h.over v hv
      refine ⟨hi, fun x hx => ?_, ?_⟩
      · obtain ⟨i, hj, rfl⟩ := List.mem_map.mp hx; exact N.to i (hi i hj)
      · rw [N.word hi]; exact hv
    · rintro ⟨hi, _, hv⟩
      rwa [N.word hi] at hv
  exact funext fun v => propext ((key hF v).trans (e ▸ (key hG v).symm))

/-- **The normalized tables don't depend on the names.** -/
theorem normal_any {xs : List α} (hx : xs.Nodup) (x₀ : α) {n : Nat} (h : Counts (Normal (List.range xs.length)) n) :
    Counts (Normal xs) n := by
  refine h.image (put xs) (fun F G hF hG => put_inj hx x₀ hF hG) fun G => ⟨?_, ?_⟩
  · rintro ⟨vs, h, hr, rfl⟩
    exact put_all hx x₀ h hr
  · rintro ⟨_, ⟨ws, h, hr, rfl⟩, rfl⟩
    obtain ⟨vs, h, hr, e⟩ := put_tight hx x₀ h hr
    exact ⟨vs, h, hr, e⟩

/-- **`k! · n` tables from `n` normalized ones.** The order of the fields can be read from a table (step REP61), so no table
is counted twice. -/
theorem tables {xs : List α} (hx : xs.Nodup) (h₁ : xs ≠ []) {n : Nat} (h : Counts (Normal (List.range xs.length)) n) :
    Counts (Table xs) (fact xs.length * n) := by
  obtain ⟨x₀, _, _⟩ := List.exists_cons_of_ne_nil h₁
  have same : ∀ {ys : List α}, ys.Perm xs → Counts (Normal (List.range ys.length)) n := fun p => p.length_eq ▸ h
  have nod : ∀ {ys : List α}, ys.Perm xs → ys.Nodup := fun p => p.nodup_iff.mpr hx
  refine ((counts_orders hx).pairs h).image (fun p => put p.1 p.2) ?_ fun G => ⟨?_, ?_⟩
  · rintro ⟨ys, F⟩ ⟨zs, G⟩ ⟨hy, hF⟩ ⟨hz, hG⟩ e
    dsimp only at hy hF hz hG e
    rw [← hy.length_eq] at hF
    rw [← hz.length_eq] at hG
    have e₀ : ys = zs := by
      obtain ⟨ws, hw, rw', rfl⟩ := hF
      obtain ⟨vs, hv, rv, rfl⟩ := hG
      obtain ⟨ws', t, r, e₁⟩ := put_tight (nod hy) x₀ hw rw'
      obtain ⟨vs', _, r', e₂⟩ := put_tight (nod hz) x₀ hv rv
      have m : ∀ w, w ∈ ws' ↔ w ∈ vs' := fun w => iff_of_eq (congrFun (e₁.symm.trans (e.trans e₂)) w)
      exact t.runs_unique (hy.trans hz.symm) (fun _ h => h) r (r'.imp fun h => (m _).mpr h)
    subst e₀
    rw [put_inj (nod hy) x₀ hF hG e]
  · rintro ⟨ws, h, rfl⟩
    have p := arrange_perm ws xs
    obtain ⟨F, hF, e⟩ := put_all (nod p) x₀ (h.congr fun x => p.mem_iff.symm) (h.arrange_runs hx fun _ h => h)
    exact ⟨(arrange ws xs, F), ⟨p, p.length_eq ▸ hF⟩, e⟩
  · rintro ⟨⟨ys, F⟩, ⟨hy, hF⟩, rfl⟩
    dsimp only at hy hF ⊢
    rw [← hy.length_eq] at hF
    obtain ⟨ws, h, r, rfl⟩ := hF
    obtain ⟨vs, h, _, e⟩ := put_tight (nod hy) x₀ h r
    exact ⟨vs, h.congr fun x => hy.mem_iff, e⟩

/-! ## The tails for one place -/

/-- **A set of tails that does for the fields `xs` that are left**: it meets the condition of step REP46, and there are no
more tails than that needs. Each tail has fields of `xs`, each at most once. -/
def Place (xs : List α) (F : List α → Prop) : Prop :=
  ∃ ws, (∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) ∧ Passes ws (wanted xs) xs ∧ ws.length ≤ low xs.length ∧ F = members ws

/-- **Two fields or more**: the tight tables. -/
theorem place_iff {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) {F : List α → Prop} : Place xs F ↔ Table xs F := by
  constructor
  · rintro ⟨ws, _, h, hl, rfl⟩
    exact ⟨ws, (tight_iff hx h₂).mpr ⟨h, hl⟩, rfl⟩
  · rintro ⟨ws, h, rfl⟩
    obtain ⟨h', hl⟩ := (tight_iff hx h₂).mp h
    exact ⟨ws, fun w hw => ⟨h.nodup w hw, h.over w hw⟩, h', hl, rfl⟩

/-- **No field is left**: the empty tail. -/
theorem place_none {F : List α → Prop} : Place [] F ↔ F = members [[]] := by
  have only : ∀ {ws : List (List α)}, (∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ []) → [] ∈ ws → members ws = members [[]] :=
    fun {ws} hw h₀ => funext fun w => propext ⟨fun h => ?_, fun h => List.mem_singleton.mp h ▸ h₀⟩
  · constructor
    · rintro ⟨ws, hw, h, _, rfl⟩
      exact only hw h.1
    · rintro rfl
      exact ⟨[[]], fun w hw => by cases List.mem_singleton.mp hw; exact ⟨.nil, nofun⟩, ⟨List.mem_singleton.mpr rfl, nofun⟩, Nat.le_refl _, rfl⟩
  · match w, hw w h with
    | [], _ => exact List.mem_singleton.mpr rfl
    | x :: _, h => exact nomatch h.2 x List.mem_cons_self

omit [DecidableEq α] in
theorem one_word {x : α} : ∀ {w : List α}, w.Nodup → (∀ y ∈ w, y ∈ [x]) → w = [] ∨ w = [x]
  | [], _, _ => .inl rfl
  | [y], _, h => .inr (List.mem_singleton.mp (h y List.mem_cons_self) ▸ rfl)
  | y :: z :: _, hn, h => by
    have e₁ := List.mem_singleton.mp (h y List.mem_cons_self)
    have e₂ := List.mem_singleton.mp (h z (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ((List.nodup_cons.mp hn).1 (e₁.trans e₂.symm ▸ List.mem_cons_self)).elim

/-- **One field is left**: the empty tail and the field. -/
theorem place_one {x : α} {F : List α → Prop} : Place [x] F ↔ F = members [[], [x]] := by
  have sm : ∀ {t : List α}, t ∈ seqs [x] 1 → t.Nodup ∧ ∀ y ∈ t, y ∈ [x] := fun h => ⟨nodup_of_mem_seqs h, of_mem_seqs h⟩
  constructor
  · rintro ⟨ws, hw, h, _, rfl⟩
    have hx : [x] ∈ ws := by
      have ht : [x] ∈ wanted [x] := List.mem_filter.mpr ⟨mem_seqs_of (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
        (fun _ h => h) (Nat.le_refl _), rfl⟩
      obtain ⟨v, hv, hm⟩ := (h.2 x List.mem_cons_self [x] ht).2 List.mem_cons_self
      rcases one_word (hw v hv).1 (hw v hv).2 with rfl | rfl
      · cases hm
      · exact hv
    refine funext fun w => propext ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases one_word (hw w h').1 (hw w h').2 with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact h.1
      · exact List.mem_singleton.mp h' ▸ hx
  · rintro rfl
    refine ⟨[[], [x]], fun w hw => ?_, ⟨List.mem_cons_self, fun m hm t ht => ?_⟩, Nat.le_refl _, rfl⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨.nil, nofun⟩
      · cases List.mem_singleton.mp hw; exact ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun _ h => h⟩
    · cases List.mem_singleton.mp hm
      obtain ⟨h₁, h₂⟩ := sm (List.mem_filter.mp ht).1
      rcases one_word h₁ h₂ with rfl | rfl
      · exact ⟨⟨_, List.mem_cons_self, rfl⟩, nofun⟩
      · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
          fun _ => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩⟩

/-- **The number of sets for a place**, from the numbers `N` of normalized tables. None and one are apart. -/
def ways (N : Nat → Nat) : Nat → Nat
  | 0 | 1 => 1
  | k + 2 => fact (k + 2) * N (k + 2)

theorem places {N : Nat → Nat} : ∀ {xs : List α}, xs.Nodup →
    (2 ≤ xs.length → Counts (Normal (List.range xs.length)) (N xs.length)) → Counts (Place xs) (ways N xs.length)
  | [], _, _ => .one fun _ => place_none
  | [_], _, _ => .one fun _ => place_one
  | _ :: _ :: _, hx, h =>
    have h₂ : 2 ≤ _ := Nat.le_add_left 2 _
    (tables hx nofun (h h₂)).congr fun _ => (place_iff hx h₂).symm

/-! ## A choice for each place -/

section Choice
variable {γ δ : Type} [DecidableEq γ]

/-- A set of pairs that has at each place `g` of the list a set with `P g`, and nothing elsewhere. -/
def Over (gs : List γ) (P : γ → (δ → Prop) → Prop) (G : γ × δ → Prop) : Prop :=
  (∀ g ∈ gs, P g fun t => G (g, t)) ∧ ∀ o, G o → o.1 ∈ gs

/-- **The places are independent**: the numbers are multiplied. -/
theorem counts_over {P : γ → (δ → Prop) → Prop} {f : γ → Nat} : ∀ {gs : List γ}, gs.Nodup →
    (∀ g ∈ gs, Counts (P g) (f g)) → Counts (Over gs P) (gs.map f).prod
  | [], _, _ => .one (a := fun _ => False) fun G =>
      ⟨fun h => funext fun o => propext ⟨fun ho => (List.not_mem_nil (h.2 o ho)).elim, False.elim⟩, fun e => ⟨fun _ hg => (List.not_mem_nil hg).elim, fun o ho => ((iff_of_eq (congrFun e o)).mp ho).elim⟩⟩
  | g :: gs, hn, h => by
    obtain ⟨hg, hn⟩ := List.nodup_cons.mp hn
    have ih := counts_over hn fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    rw [List.map_cons, List.prod_cons]
    refine ((h g List.mem_cons_self).pairs ih).image (fun p o => (o.1 = g ∧ p.1 o.2) ∨ p.2 o) ?_ fun G => ⟨fun hG => ?_, ?_⟩
    · rintro ⟨A, B⟩ ⟨A', B'⟩ ⟨_, hB⟩ ⟨_, hB'⟩ e
      dsimp only at hB hB' e
      have e := fun o => iff_of_eq (congrFun e o)
      refine Prod.ext (funext fun t => propext ⟨fun ht => ?_, fun ht => ?_⟩) (funext fun o => propext ⟨fun ho => ?_, fun ho => ?_⟩)
      · exact ((e (g, t)).mp (.inl ⟨rfl, ht⟩)).elim And.right fun h => (hg (hB'.2 _ h)).elim
      · exact ((e (g, t)).mpr (.inl ⟨rfl, ht⟩)).elim And.right fun h => (hg (hB.2 _ h)).elim
      · exact ((e o).mp (.inr ho)).elim (fun h => (hg (h.1 ▸ hB.2 _ ho)).elim) id
      · exact ((e o).mpr (.inr ho)).elim (fun h => (hg (h.1 ▸ hB'.2 _ ho)).elim) id
    · refine ⟨(fun t => G (g, t), fun o => o.1 ≠ g ∧ G o), ⟨hG.1 g List.mem_cons_self, fun g' hg' => ?_, fun o ho => ?_⟩, ?_⟩
      · have ne : g' ≠ g := fun e => hg (e ▸ hg')
        have : (fun t => g' ≠ g ∧ G (g', t)) = fun t => G (g', t) := funext fun t => propext (and_iff_right ne)
        exact this ▸ hG.1 g' (List.mem_cons_of_mem _ hg')
      · exact (List.mem_cons.mp (hG.2 o ho.2)).resolve_left ho.1
      · refine funext fun o => propext ⟨fun h => h.elim (fun h => ?_) And.right, fun h => ?_⟩
        · obtain ⟨e, h⟩ := h; rw [← e] at h; exact h
        · by_cases e : o.1 = g
          · exact .inl ⟨e, by rw [← e]; exact h⟩
          · exact .inr ⟨e, h⟩
    · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
      dsimp only at hA hB ⊢
      refine ⟨fun g' hg' => ?_, fun o ho => ho.elim (fun h => h.1 ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (hB.2 o h)⟩
      by_cases e : g' = g
      · subst e
        have : (fun t => (g' = g' ∧ A t) ∨ B (g', t)) = A := funext fun t => propext
          ⟨fun h => h.elim And.right fun h => (hg (hB.2 _ h)).elim, fun h => .inl ⟨rfl, h⟩⟩
        exact this.symm ▸ hA
      · have : (fun t => (g' = g ∧ A t) ∨ B (g', t)) = fun t => B (g', t) := funext fun t => propext
          ⟨fun h => h.elim (fun h => (e h.1).elim) id, .inr⟩
        exact this ▸ hB.1 g' ((List.mem_cons.mp hg').resolve_left e)

end Choice

/-! ## Families -/

open Coins.Any.Chain (IsOrder Decides decides_iff)

variable {c : Ty}

/-- **The families of the least size**, as sets: tidy orders that decide every client, and no more of them than the bound of
step REP46. -/
def Family (c : Ty) (G : List (Leaf c) × List (Leaf c) → Prop) : Prop :=
  ∃ F, (∀ o ∈ F, IsOrder o) ∧ Decides F ∧ F.length ≤ total low (Leaf.all c).length ∧ G = members F

theorem each_le {γ : Type} {a b : γ → Nat} : ∀ {gs : List γ}, (∀ g ∈ gs, a g ≤ b g) → (gs.map b).sum ≤ (gs.map a).sum →
    ∀ g ∈ gs, b g ≤ a g
  | [], _, _ => nofun
  | g :: gs, h, hs => by
    have h₀ := h g List.mem_cons_self
    have h' := fun g hg => h g (List.mem_cons_of_mem _ hg)
    have : ∀ {gs : List γ}, (∀ g ∈ gs, a g ≤ b g) → (gs.map a).sum ≤ (gs.map b).sum := fun {gs} => by
      induction gs with
      | nil => exact fun _ => Nat.le_refl _
      | cons x gs ih =>
        intro h
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact Nat.add_le_add (h x List.mem_cons_self) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))
    have := this h'
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at hs
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · omega
    · exact each_le h' (by omega) g' hg'

/-- One list for all places. -/
theorem gather {P : List (Leaf c) → (List (Leaf c) → Prop) → Prop} {a : List (Leaf c) → Nat}
    {Q : List (Leaf c) → List (Leaf c) → Prop} : ∀ {gs : List (List (Leaf c))} {G : List (Leaf c) × List (Leaf c) → Prop},
    (∀ g ∈ gs, ∀ A, P g A → ∃ ws : List (List (Leaf c)), (∀ w ∈ ws, Q g w) ∧ ws.length ≤ a g ∧ A = members ws) →
    Over gs P G → gs.Nodup → ∃ F, (∀ o ∈ F, o.1 ∈ gs ∧ Q o.1 o.2) ∧ F.length ≤ (gs.map a).sum ∧ G = members F
  | [], G, _, hG, _ => ⟨[], nofun, Nat.le_refl _, funext fun o =>
      propext ⟨fun h => (List.not_mem_nil (hG.2 o h)).elim, fun h => (List.not_mem_nil h).elim⟩⟩
  | g :: gs, G, h, hG, hn => by
    obtain ⟨hg, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨ws, hw, hl, e⟩ := h g List.mem_cons_self _ (hG.1 g List.mem_cons_self)
    have rest : Over gs P fun o => o.1 ≠ g ∧ G o := ⟨fun g' hg' => by
        have ne : g' ≠ g := fun e => hg (e ▸ hg')
        have : (fun t => g' ≠ g ∧ G (g', t)) = fun t => G (g', t) := funext fun t => propext (and_iff_right ne)
        exact this ▸ hG.1 g' (List.mem_cons_of_mem _ hg'), fun o ho => (List.mem_cons.mp (hG.2 o ho.2)).resolve_left ho.1⟩
    obtain ⟨F, hF, hl', e'⟩ := gather (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) rest hn
    refine ⟨ws.map (g, ·) ++ F, fun o ho => ?_, ?_, funext fun o => propext ?_⟩
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨w, h', rfl⟩ := List.mem_map.mp ho
        exact ⟨List.mem_cons_self, hw w h'⟩
      · exact ⟨List.mem_cons_of_mem _ (hF o ho).1, (hF o ho).2⟩
    · rw [List.length_append, List.length_map, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hl hl'
    · have e₁ : ∀ t, G (g, t) ↔ t ∈ ws := fun t => iff_of_eq (congrFun e t)
      have e₂ : ∀ o, (o.1 ≠ g ∧ G o) ↔ o ∈ F := fun o => iff_of_eq (congrFun e' o)
      show G o ↔ o ∈ _
      rw [List.mem_append, ← e₂]
      constructor
      · intro ho
        by_cases h : o.1 = g
        · subst h; exact .inl (List.mem_map.mpr ⟨o.2, (e₁ _).mp ho, rfl⟩)
        · exact .inr ⟨h, ho⟩
      · rintro (h | h)
        · obtain ⟨w, h', rfl⟩ := List.mem_map.mp h; exact (e₁ w).mpr h'
        · exact h.2

/-- **A family of the least size is a free choice of tails at each place.** -/
theorem family_iff {G : List (Leaf c) × List (Leaf c) → Prop} :
    Family c G ↔ Over (parts (Leaf.all c)) (fun g => Place (rest g)) G := by
  constructor
  · rintro ⟨F, hF, hd, hl, rfl⟩
    have hM := (decides_iff hF).mp hd
    have hs : ∀ g ∈ parts (Leaf.all c), (tailsAt F g).length ≤ low (rest g).length :=
      each_le (fun g hg => (hM g hg).length (rest_nodup g))
        (Nat.le_trans (sum_tails (parts_nodup (nodup_all c)) F) (sum_parts (c := c) low ▸ hl))
    refine ⟨fun g hg => ⟨tailsAt F g, fun w hw => ?_, hM g hg, hs g hg, funext fun t => propext mem_tailsAt.symm⟩,
      fun o ho => (hF o ho).before⟩
    have := hF _ (mem_tailsAt.mp hw)
    exact ⟨this.nodup, fun x hx => mem_rest.mpr (this.apart x hx)⟩
  · intro hG
    obtain ⟨F, hF, hl, e⟩ := gather (a := fun g => low (rest g).length) (Q := fun g w => w.Nodup ∧ ∀ x ∈ w, x ∈ rest g)
      (fun g _ A h => let ⟨ws, h₁, _, h₃, h₄⟩ := h; ⟨ws, h₁, h₃, h₄⟩) hG (parts_nodup (nodup_all c))
    have ho : ∀ o ∈ F, IsOrder o := fun o ho =>
      ⟨(hF o ho).1, (hF o ho).2.1, fun l hl => mem_rest.mp ((hF o ho).2.2 l hl)⟩
    refine ⟨F, ho, (decides_iff ho).mpr fun g hg => ?_, sum_parts (c := c) low ▸ hl, e⟩
    obtain ⟨ws, _, h, _, e'⟩ := hG.1 g hg
    refine Passes.mono h fun w hw => mem_tailsAt.mpr ?_
    have : G (g, w) := (congrFun e' w).mpr hw
    exact (iff_of_eq (congrFun e _)).mp this

/-- The product of `f k` over the parts of `n` things, where `k` things are left. -/
def product (f : Nat → Nat) (n : Nat) : Nat := ((sizes n).map fun j => f (n - j)).prod

/-- **The number of families**, from the numbers `N` of normalized tables. -/
theorem families {N : Nat → Nat} (h : ∀ k, 2 ≤ k → k ≤ (Leaf.all c).length → Counts (Normal (List.range k)) (N k)) :
    Counts (Family c) (product (ways N) (Leaf.all c).length) := by
  have e : product (ways N) (Leaf.all c).length = ((parts (Leaf.all c)).map fun g => ways N (rest g).length).prod := by
    unfold product
    rw [← parts_sizes, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g hg => congrArg (ways N) (rest_length hg).symm)
  exact e ▸ (counts_over (parts_nodup (nodup_all c)) fun g _ =>
    places (rest_nodup g) fun h₂ => h _ h₂ (List.length_filter_le ..)).congr fun _ => family_iff.symm

end Cleap.Trace.Obs.FieldsEnv.Count
