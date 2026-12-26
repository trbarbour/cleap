import Cleap.Bridge.REP37Region

/-!
# Cleap.Bridge.REP37Runtime: the runtime's search over a world with bits (step REP37)

doc/TASK-LEAN-AFTER-654.md, "REP37". `Cleap.Bridge.REP37Region` counts the completions of a path that is `Linked`. This module
says which terms have only such paths, and counts their values.

* `linkedTree_of_within`: a term that asks only for the choices of the world and the bits below them has a linked tree, at every
  fuel. An equality of two choices may already have decided constructors on both sides; the runtime then makes their bits
  equal, one by one, and that is linked too.
* **`searchAt_count`**: the assignments under which a term means `v` are the shares of the answers `v`.
* `searchAt_family` is the same for any list of coherent valuations; steps REP24, REP28 and this one differ only in that list.
-/

namespace Cleap.REP37

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## One step of the runtime's map keeps it linked -/

/-- What an entry may say. -/
def Fine (W : World) (e : ID × Decision) : Prop := ∃ ars, At W e.1 ars ∧
  ((∃ k a, e.2 = .ctor k a ∧ nth ars k = some a) ∨ ∃ j, e.2 = .alias j ∧ At W j ars)

theorem linked_cons {W : World} {e : ID × Decision} {D : DecisionMap} (h : Fine W e) (hD : Linked W D) : Linked W (e :: D) :=
  fun x hx => (List.mem_cons.mp hx).elim (fun hx => hx ▸ h) (hD x)

theorem linked_nil (W : World) : Linked W [] := fun _ h => nomatch h

theorem linked_reverse {W : World} {D : DecisionMap} (h : Linked W D) : Linked W D.reverse :=
  fun e he => h e (List.mem_reverse.mp he)

theorem fine_ctor {W : World} {i : ID} {ars : List Nat} {k a : Nat} (hi : At W i ars) (hk : nth ars k = some a) :
    Fine W (i, .ctor k a) := ⟨ars, hi, .inl ⟨k, a, rfl, hk⟩⟩

theorem fine_alias {W : World} {i j : ID} {ars : List Nat} (hi : At W i ars) (hj : At W j ars) : Fine W (i, .alias j) :=
  ⟨ars, hi, .inr ⟨j, rfl, hj⟩⟩

theorem aliasArgs_linked {W : World} {next : DecisionMap → ID → ID → Option DecisionMap}
    (hr : ∀ {D D' : DecisionMap} {i j : ID} {ars : List Nat}, Linked W D → At W i ars → At W j ars → next D i j = some D' →
      Linked W D') {i j : ID} {a : Nat} (hi : ∀ t, t < a → At W (.arg t i) [0, 0]) (hj : ∀ t, t < a → At W (.arg t j) [0, 0]) :
    ∀ (ts : List Nat) {D D' : DecisionMap}, (∀ t ∈ ts, t < a) → Linked W D → DecisionMap.aliasArgs next i j ts D = some D' →
      Linked W D'
  | [], _, _, _, hD, h => by cases h; exact hD
  | t :: ts, _, _, ht, hD, h => by
    simp only [DecisionMap.aliasArgs] at h
    split at h
    · rename_i h₁
      have := ht t List.mem_cons_self
      exact aliasArgs_linked hr hi hj ts (fun t h => ht t (List.mem_cons_of_mem _ h)) (hr hD (hi t this) (hj t this) h₁) h
    · cases h

section Map

variable {W : World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hD : Linked W D)

/-- A bit below an ID whose constructor has it. -/
theorem At.child {i : ID} {ars : List Nat} {k a t : Nat} (hi : At W i ars) (hk : nth ars k = some a) (ht : t < a) :
    At W (.arg t i) [0, 0] := by
  cases hi with
  | root h => exact .field h hk ht
  | field => rw [flat_bit k a hk] at ht; exact absurd ht (Nat.not_lt_zero t)

include hW hD

/-- **The representative of an ID has the same arities.** -/
theorem canon_at {i : ID} {ars : List Nat} (hi : At W i ars) : At W (D.canon i) ars := by
  have go : ∀ (f : Nat) {i : ID} {ars : List Nat}, At W i ars → At W (D.canonF f i) ars := by
    intro f
    induction f with
    | zero => intro i ars hi; exact hi
    | succ f ih =>
      have look : ∀ {i : ID} {ars : List Nat}, At W i ars → At W (DecisionMap.canonLook D (D.canonF f) i) ars := by
        intro i ars hi
        unfold DecisionMap.canonLook
        split
        · rename_i j hj
          obtain ⟨ars', hi', h⟩ := hD _ (DecisionMap.lookup_mem hj)
          rcases h with ⟨_, _, e, _⟩ | ⟨j', e, hj'⟩
          · cases e
          · cases e
            exact ih (hi.unique hW hi' ▸ hj')
        · exact hi
      intro i ars hi
      cases hi with
      | root h => exact look (.root h)
      | field h hk ht => exact look ((look (.root h)).child hk ht)
  unfold DecisionMap.canon
  split
  · exact go _ hi
  · exact hi

omit hD in
theorem addAlias_linked : ∀ (f : Nat) {D D' : DecisionMap} {i j : ID} {ars : List Nat}, Linked W D → At W i ars → At W j ars →
    DecisionMap.addAliasF f D i j = some D' → Linked W D' := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro D D' i j ars hD hi hj h
    have ci := canon_at hW hD hi
    have cj := canon_at hW hD hj
    simp only [DecisionMap.addAliasF] at h
    split at h
    · cases h; exact hD
    · split at h
      · split at h
        · cases h
        · cases h; exact linked_cons (fine_alias ci cj) hD
      · split at h
        · cases h
        · cases h; exact linked_cons (fine_alias cj ci) hD
      · rename_i k a k' a' hl _
        split at h
        · -- Both constructors are known, and equal: the bits become equal, one by one.
          obtain ⟨ars', hi', h'⟩ := hD _ (DecisionMap.lookup_mem hl)
          obtain rfl := ci.unique hW hi'
          have hk : nth ars k = some a := by
            rcases h' with ⟨_, _, e, hk⟩ | ⟨_, e, _⟩
            · cases e; exact hk
            · cases e
          exact aliasArgs_linked ih (fun t ht => ci.child hk ht) (fun t ht => cj.child hk ht) _
            (fun t ht => List.mem_range.mp ht) hD h
        · cases h
      · cases h

theorem addBind_linked {b : ID × Decision} (hb : Fine W b) {D' : DecisionMap} (h : D.addBind b = some D') : Linked W D' := by
  obtain ⟨i, d⟩ := b
  obtain ⟨ars, hi, ⟨k, a, e, hk⟩ | ⟨j, e, hj⟩⟩ := hb
  · dsimp only at e hi
    subst e
    simp only [DecisionMap.addBind] at h
    split at h
    · cases h; exact linked_cons (fine_ctor (canon_at hW hD hi) hk) hD
    · split at h
      · cases h; exact hD
      · cases h
    · cases h
  · dsimp only at e hi
    subst e
    exact addAlias_linked hW _ hD hi hj h

omit hD in
theorem addBinds_linked : ∀ (bs : Binds) {D D' : DecisionMap}, Linked W D → Linked W bs → D.addBinds bs = some D' →
    Linked W D'
  | [], _, _, hD, _, h => by cases h; exact hD
  | b :: bs, D, D', hD, hb, h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · rename_i D₁ h₁
      exact addBinds_linked bs (addBind_linked hW hD (hb b List.mem_cons_self) h₁)
        (fun e he => hb e (List.mem_cons_of_mem _ he)) h
    · cases h

theorem missing_linked {bs : Binds} (hb : Linked W bs) {i : ID} {D' : DecisionMap}
    (h : checkConstraint D (.bind bs) = .missing i D') : Linked W D' := by
  simp only [checkConstraint] at h
  split at h
  · cases h
  · rename_i D₁ h₁
    have := addBinds_linked hW bs hD hb h₁
    split at h
    · cases h
    · split at h
      · cases h; exact this
      · cases h

end Map

/-! ## Terms within a world -/

/-- **The term asks only for the choices of `W` and the bits below them.** Each choice has the arities that `W` gives it. An
unknown is a bit. A guard posts tests and equalities of IDs of `W`. -/
inductive Within (W : World) : Bool.L → Prop
  | false : Within W .false
  | true : Within W .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : At W i ars →
      (∀ k a, nth ars k = some a → Within W (alts k)) → Within W (.choice i ars alts)
  | fail : Within W .fail
  | hole {i : ID} : At W i [0, 0] → Within W (.hole i)
  | guard {g : ID} {c : Constraint} {x : Bool.L} : (∀ bs, c = .bind bs → Linked W bs) → Within W x → Within W (.guard g c x)
  | cut : Within W .cut

/-- What a probe hands to the search. -/
def Hands (W : World) : Probe Bool.L → Prop
  | .need i ars => At W i ars
  | .assume _ D' => Linked W D'
  | _ => True

theorem branchMaps_linked {W : World} {i : ID} {ars : List Nat} (hi : At W i ars) {D : DecisionMap} (hD : Linked W D) :
    ∀ (l : List Nat) (k : Nat), (∀ q a, nth l q = some a → nth ars (k + q) = some a) → ∀ E ∈ branchMaps i D k l, Linked W E
  | [], _, _, _, h => nomatch h
  | a :: l, k, hl, E, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact linked_cons (fine_ctor hi (hl 0 a rfl)) hD
    · exact branchMaps_linked hi hD l (k + 1) (fun q a h => by rw [Nat.add_right_comm]; exact hl (q + 1) a h) E h

/-- Every map that the search of `t` can build is linked. -/
def LinkedTree {α : Type} [Normalize α] (W : World) (t : α) : Prop := ∀ d, ∀ D ∈ levels t d, Linked W D

section Tree

variable {W : World} (hW : (W.map Prod.fst).Nodup)
include hW

theorem probe_hands {D : DecisionMap} (hD : Linked W D) {t : Bool.L} (ht : Within W t) : Hands W (Bool.L.probe D t) := by
  induction ht with
  | false | true | fail | cut => trivial
  | @choice i ars alts hi _ ih =>
    simp only [Bool.L.probe]
    split
    · exact canon_at hW hD hi
    · rename_i d _
      cases hp : d.pick ars with
      | none => trivial
      | some k =>
        cases d with
        | alias => cases hp
        | ctor k' a =>
          simp only [Decision.pick] at hp
          split at hp
          · cases hp; exact ih _ _ (by assumption)
          · cases hp
  | hole => simp only [Bool.L.probe, Bool.L.resolve]; split <;> trivial
  | @guard g c x hc _ ih =>
    simp only [Bool.L.probe]
    cases hp : checkConstraint D c with
    | ok => exact ih
    | bad | atom => trivial
    | missing j D' =>
      cases c with
      | bind bs => exact missing_linked hW hD (hc bs rfl) hp
      | atom => cases hp

/-- **Every node of the tree is linked**, at every depth. The term may come from any fuel. -/
theorem linkedTree_of_within {t : Bool.L} (ht : Within W t) : LinkedTree W t := by
  intro d
  induction d with
  | zero => intro D hD; cases List.mem_singleton.mp hD; exact linked_nil W
  | succ d ih =>
    intro E hE
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    have hD := ih D hD
    have hp := probe_hands hW hD ht
    change E ∈ children D (Bool.L.probe D t) at hE
    cases h : Bool.L.probe D t with
    | need i ars =>
      rw [h] at hE hp
      exact branchMaps_linked hp hD ars 0 (fun q a h => by rw [Nat.zero_add]; exact h) E hE
    | assume i D' =>
      rw [h] at hE hp
      cases List.mem_singleton.mp hE; exact hp
    | _ => rw [h] at hE; cases hE

end Tree

/-! ## Counting values -/

section Count

variable {α β : Type} [Normalize α] [OpenSteps α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β]

/-- **A count over any list of coherent valuations**: those that give `v` are, path by path, those of the answers `v`. -/
theorem searchAt_family {γ : Type} (l : List γ) (σ : γ → Valuation) (hσ : ∀ x, Coherent (σ x)) {P : Program α} {n budget : Nat}
    (hG : Simulates.Good [] (P n Supply.root)) (hq : (searchAt P n budget).flags.budgetCut = false)
    {g : Answer α → β} (hg : Reads g (searchAt P n budget).answers) (v : β) :
    (l.countP fun x => decide (Semantics.sem (σ x) (P n Supply.root) = .value v)) =
      ((occurrences g v (searchAt P n budget).answers).map fun a => l.countP fun x => satB (σ x) a.map).sum := by
  obtain ⟨h₁, _, h₃⟩ := searchAt_round P n budget
  rw [h₁] at hg ⊢
  rw [h₃] at hq
  have hw : (round (P n Supply.root) budget).2 = [] := by
    cases hr : (round (P n Supply.root) budget).2 with
    | nil => rfl
    | cons => rw [hr] at hq; cases hq
  unfold occurrences
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse, count_swap (fun x (a : Answer α) => satB (σ x) a.map), countP_sum]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have hg : Reads g (round (P n Supply.root) budget).1.answers := fun a ha => hg a (List.mem_reverse.mpr ha)
  have le : ((occurrences g v (round (P n Supply.root) budget).1.answers).countP fun a => satB (σ x) a.map) ≤ 1 :=
    countP_le_one (((answers_forks budget).sublist List.filter_sublist).imp fun h h₁ h₂ =>
      h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))
  cases hv : decide (Semantics.sem (σ x) (P n Supply.root) = .value v) with
  | false =>
    refine (countP_zero fun a ha hs => ?_).symm
    obtain ⟨ha, hv'⟩ := List.mem_filter.mp ha
    have := answer_sem hG budget ha (hσ x) ((satB_iff _ _).mp hs)
    rw [hg a ha, of_decide_eq_true hv'] at this
    exact of_decide_eq_false hv this
  | true =>
    refine Nat.le_antisymm ?_ le
    rcases placed hG budget (hσ x) (of_decide_eq_true hv) with ⟨a, ha, hs, hi⟩ | ⟨D, hD, _⟩
    · exact List.countP_pos_iff.mpr ⟨a, List.mem_filter.mpr
        ⟨ha, decide_eq_true (Sem.value.inj ((hg a ha (σ x)).symm.trans hi))⟩, (satB_iff _ _).mpr hs⟩
    · rw [hw] at hD; cases hD

/-- The assignments under which a program means `v`. -/
def valued (W : World) (t : α) (v : β) : Nat := (all W).countP fun ρ => decide (Semantics.sem (val ρ) t = .value v)

/-- The shares of a list of answers. -/
def shares (W : World) (l : List (Answer α)) : Nat := (l.map fun a => share W a.map).sum

/-- **The assignments under which a program means `v` are the shares of its answers `v`**, if the node budget sufficed. A bit
counts only on the paths where its constructor was taken. -/
theorem searchAt_count {W : World} (hW : (W.map Prod.fst).Nodup) (hne : ∀ e ∈ W, e.2 ≠ []) {P : Program α} {n budget : Nat}
    (hL : LinkedTree W (P n Supply.root)) (hG : Simulates.Good [] (P n Supply.root))
    (hq : (searchAt P n budget).flags.budgetCut = false) {g : Answer α → β} (hg : Reads g (searchAt P n budget).answers) (v : β) :
    valued W (P n Supply.root) v = shares W (occurrences g v (searchAt P n budget).answers) := by
  refine (searchAt_family (all W) val val_coherent hG hq hg v).trans (congrArg List.sum (List.map_congr_left fun a ha => ?_))
  have ha := (List.mem_filter.mp ha).1
  rw [(searchAt_round P n budget).1] at ha
  have h := round_nodes (P n Supply.root) budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mp ha))))
  exact region_share hW hne (levels_wellScoped hG h) (h.elim fun d hd => hL d _ hd)

end Count

/-! ## Why the earlier link can't say this -/

/-- **The link of step REP28 has no constructor with an argument**: no world of that kind holds a path that took one. -/
theorem not_linked_before {W : REP24.World} {i : ID} {k a : Nat} {D : DecisionMap} (h : (i, Decision.ctor k (a + 1)) ∈ D) :
    ¬ REP28.Linked W D := fun hl => by
  rcases hl _ h with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e

/-- A world of that kind, as one of this kind: none of its alternatives has an argument. -/
def widen (W : List (Supply × Nat)) : World := W.map fun e => (e.1, List.replicate e.2 0)

theorem size_flat : ∀ n, size (List.replicate n 0) = n
  | 0 => rfl
  | n + 1 => by
    show 2 ^ 0 + size (List.replicate n 0) = _
    rw [size_flat n, Nat.pow_zero, Nat.add_comm]

/-- Its shares are those of step REP24. -/
theorem share_widen (D : DecisionMap) : ∀ {W : List (Supply × Nat)},
    REP28.Linked (W.map fun e => (.prog e.1, e.2)) D → share (widen W) D = REP24.share (W.map fun e => (.prog e.1, e.2)) D := by
  intro W hD
  have one : ∀ p n, factor D p (List.replicate n 0) = if (D.lookup (.prog p)).isSome then 1 else n := fun p n => by
    unfold factor
    cases h : D.lookup (.prog p) with
    | none => exact size_flat n
    | some d => cases d with
      | alias => rfl
      | ctor k a =>
        rcases hD _ (DecisionMap.lookup_mem h) with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e
        rfl
  clear hD
  induction W with
  | nil => rfl
  | cons e W ih =>
    show factor D e.1 _ * share (widen W) D = (if _ then 1 else e.2) * REP24.share _ D
    rw [one, ih]

/-- **Every path that was linked before is linked here.** -/
theorem linked_widen {D : DecisionMap} {W : List (Supply × Nat)} (h : REP28.Linked (W.map fun e => (.prog e.1, e.2)) D) :
    Linked (widen W) D := fun e he => by
  have at_ : ∀ {i : ID} {n : Nat}, (i, n) ∈ (W.map fun e => ((.prog e.1, e.2) : ID × Nat)) → At (widen W) i (List.replicate n 0) := by
    intro i n h
    obtain ⟨⟨p, m⟩, hm, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .root (List.mem_map_of_mem (f := fun e : Supply × Nat => (e.1, List.replicate e.2 0)) hm)
  have get : ∀ {n k : Nat}, k < n → nth (List.replicate n 0) k = some 0 := by
    intro n
    induction n with
    | zero => exact fun h => absurd h (Nat.not_lt_zero _)
    | succ n ih => exact fun {k} h => match k with
      | 0 => rfl
      | k + 1 => ih (Nat.lt_of_succ_lt_succ h)
  rcases h e he with ⟨k, n, e', hi, hk⟩ | ⟨j, n, e', hi, hj⟩
  · exact ⟨_, at_ hi, .inl ⟨k, 0, e', get hk⟩⟩
  · exact ⟨_, at_ hi, .inr ⟨j, e', at_ hj⟩⟩

end Cleap.REP37
