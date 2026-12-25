import Cleap.Bridge.REP24Count
library_module bridge

/-!
# Cleap.Bridge.REP28Guard: the count of assignments under one finite guard (step REP28)

doc/TASK-LEAN-AFTER-588.md, "REP28"; doc/DESIGN.md D24, Q22. Step REP24 counted the assignments of a finite world of choices
by the paths of a search that never posts a guard. This module adds a guard, in two ways.

**A guard beside the program**: any decidable predicate `G` on total assignments. It says nothing of a search.

* A path's part (`part W G D`) is the number of its completions that satisfy `G`. No assignment is in the parts of two paths
  (`one_part`).
* The assignments that satisfy `G` and give the value `v` are the parts of the occurrences of `v`, if no path waits
  (`count_guarded`). If some wait, or if fuel cut some, there are bounds (`bounds_guarded`, `bounds_later`).
* Together with the assignments that have no place, the parts add up to those that satisfy `G` (`parts_total`), and an
  assignment without a place has no value (`unplaced_no_value`).

**A guard that the runtime posts**: a list of bindings, that is, equalities and tests of choices.

* An equality of two choices with the same number of alternatives is one entry of the map, as a decision is. So a path still
  stands for **the product of the alternatives of the choices without an entry** (`region_share`), and REP24's formula holds
  for the runtime's own search (`searchAt_guarded`).
* If the guard comes first, the paths hold exactly the assignments that satisfy it (`guard_first`).
* **What can't be posted** (`meet_sat`): the assignments that satisfy a list of bindings are closed under any pointwise
  operation that keeps equal arguments. "At least one of two bits" and "two bits differ" aren't.
-/

namespace Cleap.REP28

open KicsLean Cleap.REP24

/-! ## A guard beside the program -/

/-- The assignments that satisfy a guard. -/
def satisfying (W : World) (G : Total W → Bool) : Nat := (all W).countP G

/-- **The part of a path**: its completions that satisfy the guard. -/
def part (W : World) (G : Total W → Bool) (D : DecisionMap) : Nat := (all W).countP fun ρ => satB ρ.val D && G ρ

/-- The completions of a path. -/
def region (W : World) (D : DecisionMap) : Nat := (all W).countP fun ρ => satB ρ.val D

/-- The guard that every assignment satisfies. -/
def always {W : World} : Total W → Bool := fun _ => true

theorem part_always (W : World) (D : DecisionMap) : part W always D = region W D :=
  List.countP_congr fun _ _ => by simp only [always, Bool.and_true]

/-- The parts of a list of maps. -/
def parts (W : World) (G : Total W → Bool) (l : List DecisionMap) : Nat := (l.map (part W G)).sum

theorem parts_append (W : World) (G : Total W → Bool) (l l' : List DecisionMap) :
    parts W G (l ++ l') = parts W G l + parts W G l' := by
  unfold parts; rw [List.map_append, List.sum_append]

/-- The parts, assignment by assignment. -/
theorem parts_swap (W : World) (G : Total W → Bool) (l : List DecisionMap) :
    parts W G l = ((all W).map fun ρ => l.countP fun D => satB ρ.val D && G ρ).sum :=
  count_swap (fun (ρ : Total W) D => satB ρ.val D && G ρ) (all W) l

theorem countP_and {γ : Type} (p : γ → Bool) (b : Bool) (l : List γ) :
    (l.countP fun x => p x && b) = if b = true then l.countP p else 0 := by
  cases b with
  | true => rw [ite_eq_left rfl]; exact List.countP_congr fun _ _ => by rw [Bool.and_true]
  | false => rw [ite_eq_right Bool.false_ne_true]; exact countP_zero fun _ _ h => by rw [Bool.and_false] at h; cases h

section Tree

variable {α : Type} [Normalize α]

/-- **No assignment is in the parts of two paths**, whatever the program and the guard. -/
theorem one_part [OpenSteps α] {W : World} (G : Total W → Bool) (t : α) (budget : Nat) (ρ : Total W) :
    ((everywhere (round t budget)).countP fun D => satB ρ.val D && G ρ) ≤ 1 :=
  Nat.le_trans (List.countP_mono_left fun _ _ h => (Bool.and_eq_true _ _ ▸ h).1) (at_most_one t budget ρ.val)

/-- The assignments that satisfy the guard and no map of the round: the program's own guards refused them. -/
def unplaced (W : World) (G : Total W → Bool) (t : α) (budget : Nat) : Nat :=
  (all W).countP fun ρ => G ρ && (everywhere (round t budget)).all fun D => !satB ρ.val D

/-- **The balance**: answers, failures, cuts, waiting paths and the assignments without a place, each cut down by the guard,
add up to the assignments that satisfy it. -/
theorem parts_total [OpenSteps α] (W : World) (G : Total W → Bool) (t : α) (budget : Nat) :
    parts W G (everywhere (round t budget)) + unplaced W G t budget = satisfying W G := by
  unfold unplaced satisfying
  rw [parts_swap, countP_sum, countP_sum G, ← sum_add]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
  rw [countP_and]
  cases G ρ with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, Bool.true_and]
    have h₁ := at_most_one t budget ρ.val
    cases h : (everywhere (round t budget)).all fun D => !satB ρ.val D with
    | true =>
      rw [countP_zero fun D hD hs => by
        have := List.all_eq_true.mp h D hD
        rw [hs] at this; cases this]
      rfl
    | false =>
      have : 0 < (everywhere (round t budget)).countP (satB ρ.val) := by
        refine Decidable.byContradiction fun h₀ => ?_
        rw [List.all_eq_true.mpr fun D hD => ?_] at h
        · cases h
        · cases hb : satB ρ.val D with
          | true => exact (h₀ (List.countP_pos_iff.mpr ⟨D, hD, hb⟩)).elim
          | false => rfl
      rw [Nat.le_antisymm h₁ this]; rfl

variable {β : Type} [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β]

/-- **The assignments that satisfy the guard and give the value `v`**, by the library's meaning. No search is mentioned. -/
def valuedIf (W : World) (G : Total W → Bool) (t : α) (v : β) : Nat :=
  (all W).countP fun ρ => G ρ && decide (Semantics.sem ρ.val t = .value v)

omit [Normalize α] [NonDet α] [Simulates α β] in
theorem valuedIf_always (W : World) (t : α) (v : β) : valuedIf W always t v = valued W t v :=
  List.countP_congr fun _ _ => by simp only [always, Bool.true_and]

/-- The parts of a list of answers. -/
def partsOf (W : World) (G : Total W → Bool) (l : List (Answer α)) : Nat := parts W G (l.map Answer.map)

omit [Normalize α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
theorem partsOf_swap (W : World) (G : Total W → Bool) (l : List (Answer α)) :
    partsOf W G l = ((all W).map fun ρ => l.countP fun a => satB ρ.val a.map && G ρ).sum := by
  unfold partsOf
  rw [parts_swap]
  exact congrArg List.sum (List.map_congr_left fun ρ _ => by rw [List.countP_map]; rfl)

omit [DecidableEq β] in
/-- An assignment without a place has no value. -/
theorem unplaced_no_value {t : α} (hG : Simulates.Good [] t) (budget : Nat) {W : World} (ρ : Total W)
    (h : ((everywhere (round t budget)).all fun D => !satB ρ.val D) = true) (v : β) : Semantics.sem ρ.val t ≠ .value v := by
  intro hv
  have no : ∀ D ∈ everywhere (round t budget), (ρ.val ⊨ D) → False := fun D hD hs => by
    have := List.all_eq_true.mp h D hD
    rw [(satB_iff _ _).mpr hs] at this; cases this
  rcases placed hG budget ρ.coherent hv with ⟨a, ha, hs, _⟩ | ⟨D, hD, hs⟩
  · exact no _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha))) hs
  · exact no D (List.mem_append_right _ hD) hs

omit [NonDet α] [Semantics α β] [Simulates α β] in
/-- One count between two sums over paths, from what happens at each assignment. -/
private theorem squeeze [OpenSteps α] {t : α} (budget : Nat) {W : World} (G : Total W → Bool) {g : Answer α → β} {v : β}
    (q : Total W → Bool) (rest : List DecisionMap)
    (low : ∀ ρ : Total W, ∀ a ∈ (round t budget).1.answers, g a = v → (ρ.val ⊨ a.map) → q ρ = true)
    (high : ∀ ρ : Total W, q ρ = true →
      (∃ a ∈ (round t budget).1.answers, g a = v ∧ (ρ.val ⊨ a.map)) ∨ ∃ D ∈ rest, ρ.val ⊨ D) :
    partsOf W G (occurrences g v (round t budget).1.answers) ≤ ((all W).countP fun ρ => G ρ && q ρ) ∧
    ((all W).countP fun ρ => G ρ && q ρ) ≤
      partsOf W G (occurrences g v (round t budget).1.answers) + parts W G rest := by
  rw [partsOf_swap, parts_swap, ← sum_add, countP_sum]
  refine ⟨sum_le fun ρ _ => ?_, sum_le fun ρ _ => ?_⟩
  · rw [countP_and]
    cases G ρ with
    | false => exact Nat.zero_le _
    | true =>
      rw [ite_eq_left rfl, Bool.true_and]
      rcases Nat.eq_zero_or_pos ((occurrences g v (round t budget).1.answers).countP fun a => satB ρ.val a.map) with h | h
      · rw [h]; exact Nat.zero_le _
      · obtain ⟨a, ha, hs⟩ := List.countP_pos_iff.mp h
        obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
        rw [low ρ a ha (of_decide_eq_true hv) ((satB_iff _ _).mp hs)]
        exact countP_le_one (((answers_forks budget).sublist List.filter_sublist).imp fun h h₁ h₂ =>
          h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))
  · rw [countP_and, countP_and]
    cases G ρ with
    | false => exact Nat.zero_le _
    | true =>
      simp only [ite_true, Bool.true_and]
      cases hq : q ρ with
      | false => exact Nat.zero_le _
      | true =>
        rcases high ρ hq with ⟨a, ha, hv, hs⟩ | ⟨D, hD, hs⟩
        · exact Nat.le_trans (List.countP_pos_iff.mpr
            ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hv⟩, (satB_iff _ _).mpr hs⟩) (Nat.le_add_right _ _)
        · exact Nat.le_trans (List.countP_pos_iff.mpr ⟨D, hD, (satB_iff _ _).mpr hs⟩) (Nat.le_add_left _ _)

variable [OpenSteps α] {W : World} (G : Total W → Bool) {t : α} (hG : Simulates.Good [] t) (budget : Nat)
  {g : Answer α → β} (hg : Reads g (round t budget).1.answers) (v : β)

include hG hg in
/-- **Counting under a guard while paths wait**: the parts of the occurrences of `v` are a lower bound, and with the parts of
the waiting paths an upper bound. The program may have guards and unknowns of its own. -/
theorem bounds_guarded :
    partsOf W G (occurrences g v (round t budget).1.answers) ≤ valuedIf W G t v ∧
    valuedIf W G t v ≤ partsOf W G (occurrences g v (round t budget).1.answers) + parts W G (round t budget).2 := by
  refine squeeze budget G _ _ (fun ρ a ha hv hs => ?_) fun ρ hq => ?_
  · rw [answer_sem hG budget ha ρ.coherent hs, hg a ha, hv]; exact decide_eq_true rfl
  · rcases placed hG budget ρ.coherent (of_decide_eq_true hq) with ⟨a, ha, hs, hi⟩ | h
    · exact .inl ⟨a, ha, Sem.value.inj ((hg a ha ρ.val).symm.trans hi), hs⟩
    · exact .inr h

include hG hg in
/-- **The assignments that satisfy the guard and give `v` are the parts of the occurrences of `v`**, if no path waits. The
fuel is fixed: a path that it cut has no value there. -/
theorem count_guarded (hq : (round t budget).2 = []) :
    valuedIf W G t v = partsOf W G (occurrences g v (round t budget).1.answers) := by
  have h := bounds_guarded G hG budget hg v
  rw [hq] at h
  exact Nat.le_antisymm h.2 h.1

omit [NonDet α] [Simulates α β] [DecidableEq β] [Semantics α β] [Normalize α] [OpenSteps α] in
theorem partsOf_reverse (l : List (Answer α)) : partsOf W G l.reverse = partsOf W G l := by
  unfold partsOf parts; rw [List.map_reverse, List.map_reverse, List.sum_reverse]

omit hG hg budget in
/-- **For the runtime's round**, with a node budget that sufficed. -/
theorem searchAt_part {P : Program α} {n budget : Nat} (hG : Simulates.Good [] (P n Supply.root))
    (hq : (searchAt P n budget).flags.budgetCut = false) (hg : Reads g (searchAt P n budget).answers) :
    valuedIf W G (P n Supply.root) v = partsOf W G (occurrences g v (searchAt P n budget).answers) := by
  obtain ⟨h₁, _, h₃⟩ := searchAt_round P n budget
  rw [h₁] at hg ⊢
  rw [h₃] at hq
  unfold occurrences
  rw [List.filter_reverse, partsOf_reverse]
  refine count_guarded G hG budget (fun a ha => hg a (List.mem_reverse.mpr ha)) v ?_
  cases hr : (round (P n Supply.root) budget).2 with
  | nil => rfl
  | cons => rw [hr] at hq; cases hq

/-! ## A cut keeps its part -/

omit hG [OpenSteps α] [DecidableEq β] in
/-- Every node of a good program's search tree is a well-scoped map. -/
theorem levels_wellScoped (hG : Simulates.Good [] t) {D : DecisionMap} : (∃ d, D ∈ levels t d) → D.WellScoped := by
  rintro ⟨d, hD⟩
  induction d generalizing D with
  | zero => cases List.mem_singleton.mp hD; exact DecisionMap.wellScoped_nil
  | succ d ih =>
    obtain ⟨E, hE, hD⟩ := List.mem_flatMap.mp hD
    exact Simulates.children_ws (ih hE) hG (ScopeIn.nil _) D hD

omit hG [OpenSteps α] [DecidableEq β] in
/-- **Where a value of a later level is now.** Let `t'` be the program with more fuel. A valuation that gives `t'` the value
`v` satisfies the map of an answer of `t` with the instance `v`, or of a path that fuel cut, or of one that waits. It is never
filed under a failure. -/
theorem placed_later {t' : α} (hb : ProbeBelow t t') (hG' : Simulates.Good [] t') {σ : Valuation} (hc : Coherent σ)
    (hv : Semantics.sem σ t' = .value v) :
    (∃ a ∈ (round t budget).1.answers, (σ ⊨ a.map) ∧ Instance σ a.value v) ∨
      ∃ D ∈ (round t budget).1.cut ++ (round t budget).2, σ ⊨ D := by
  have goes : ∀ D : DecisionMap, D.WellScoped ∧ (σ ⊨ D) → (∃ a, Normalize.probe D t' = .value a) ∨
      ∃ E ∈ kids t' D, E.WellScoped ∧ (σ ⊨ E) := fun D ⟨hw, hs⟩ =>
    Simulates.simulate hw hc hs hG' (ScopeIn.nil D) (ScopeSat.nil σ) hv
  obtain ⟨D, hD, hI⟩ := round_covers t budget (fun D => D.WellScoped ∧ (σ ⊨ D))
    ⟨DecisionMap.wellScoped_nil, fun _ h => (nomatch h)⟩ fun D hI => by
      rcases hb D with hp | hp
      · exact .inl (by rw [hp]; trivial)
      · rcases goes D hI with ⟨a, ha⟩ | h
        · exact .inl (by rw [← hp, ha]; trivial)
        · exact .inr (by unfold kids at h ⊢; rw [← hp]; exact h)
  have hh := round_honest t budget
  rcases List.mem_append.mp hD with hD | hD
  · rcases List.mem_append.mp hD with hD | hD
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
      refine .inl ⟨a, ha, hI.2, ?_⟩
      have hp : Normalize.probe a.map t' = .value a.value := by
        rcases hb a.map with h | h
        · rw [hh.answers a ha] at h; cases h
        · rw [h, hh.answers a ha]
      exact (Simulates.agree (hI.1.models hc hI.2) (Simulates.good_scoped hG') (ScopeSat.nil σ) hp).symm.trans hv
    · rcases List.mem_append.mp hD with hD | hD
      · have hp : Normalize.probe D t' = .fail := by
          rcases hb D with h | h
          · rw [hh.failed D hD] at h; cases h
          · rw [h, hh.failed D hD]
        rcases goes D hI with ⟨a, ha⟩ | ⟨E, hE, _⟩
        · rw [hp] at ha; cases ha
        · rw [kids_of_ends (by rw [hp]; trivial)] at hE; cases hE
      · exact .inr ⟨D, List.mem_append_left _ hD, hI.2⟩
  · exact .inr ⟨D, List.mem_append_right _ hD, hI.2⟩

include hG hg in
/-- **What a cut level says of every later one**: the parts of the occurrences of `v` stay a lower bound for the count with
more fuel, and they are an upper bound once the parts of the cut and of the waiting paths are added. -/
theorem bounds_later {t' : α} (hb : ProbeBelow t t') (hG' : Simulates.Good [] t') :
    partsOf W G (occurrences g v (round t budget).1.answers) ≤ valuedIf W G t' v ∧
    valuedIf W G t' v ≤ partsOf W G (occurrences g v (round t budget).1.answers) +
      parts W G ((round t budget).1.cut ++ (round t budget).2) := by
  refine squeeze budget G _ _ (fun ρ a ha hv hs => ?_) fun ρ hq => ?_
  · refine decide_eq_true ?_
    have hw : ∃ d, a.map ∈ levels t d := round_nodes t budget a.map
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
    have hp : Normalize.probe a.map t' = .value a.value := by
      have := (round_honest t budget).answers a ha
      rcases hb a.map with h | h
      · rw [this] at h; cases h
      · rw [h, this]
    rw [Simulates.agree ((levels_wellScoped hG hw).models ρ.coherent hs) (Simulates.good_scoped hG') (ScopeSat.nil _) hp,
      hg a ha, hv]
  · rcases placed_later budget v hb hG' ρ.coherent (of_decide_eq_true hq) with ⟨a, ha, hs, hi⟩ | h
    · exact .inl ⟨a, ha, Sem.value.inj ((hg a ha ρ.val).symm.trans hi), hs⟩
    · exact .inr h

end Tree

end Cleap.REP28
