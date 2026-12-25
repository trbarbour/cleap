import KicsLean.CountDerivations
import KicsLean.SplitComplete
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.REP24Regions: where a round of the search puts each valuation (step REP24)

doc/TASK-LEAN-AFTER-554.md, "REP24"; doc/DESIGN.md D23, D24, D33, Q22.

A search node is a decision map `D`. It stands for a **region**: the valuations `σ` with `σ ⊨ D`. The runtime's search keeps
only the answers and two flags. `tour` is the same search with a full account: the maps of the answers, of the failures and of
the cuts by fuel, and the maps still waiting when the node budget ran out (`searchAt_round` ties it to `searchAt`).

* **Paths fork** (`Forks`): any two maps of the account agree up to one demand, and there they give one choice different
  alternatives. So the order of the demands is part of what tells them apart, and their regions are disjoint
  (`Forks.apart`, `round_forks`, `at_most_one`). No premise on the program.
* **A valuation with a value has its place** (`placed`): under a coherent `σ` a good program with the value `v` has exactly one
  map of the account that `σ` satisfies, and it is that of an answer with the instance `v`, or it is still waiting. Unknowns
  and guards are allowed.
* **One valuation, one occurrence** (`same_occurrence`): two derivations whose regions share a valuation are the same.
-/

namespace Cleap.REP24

open KicsLean

/-! ## Paths that fork -/

/-- **Two paths fork**: up to some point they demanded the same choices and got the same alternatives; then both demanded `i`,
and got different ones. (A map has its newest entry first, so the common start is a common tail.) -/
def Forks (D D' : DecisionMap) : Prop :=
  ∃ r i k a k' a', k ≠ k' ∧ ((i, .ctor k a) :: r) <:+ D ∧ ((i, .ctor k' a') :: r) <:+ D'

namespace Forks

variable {D D' E E' : DecisionMap}

theorem symm (h : Forks D D') : Forks D' D :=
  let ⟨r, i, k, a, k', a', hk, h₁, h₂⟩ := h
  ⟨r, i, k', a', k, a, hk.symm, h₂, h₁⟩

/-- Later demands don't bring them together again. -/
theorem grow (h : Forks D D') (g : D <:+ E) (g' : D' <:+ E') : Forks E E' :=
  let ⟨r, i, k, a, k', a', hk, h₁, h₂⟩ := h
  ⟨r, i, k, a, k', a', hk, h₁.trans g, h₂.trans g'⟩

/-- **The regions of two paths that fork are disjoint.** -/
theorem apart {σ : Valuation} (h : Forks D D') (h₁ : σ ⊨ D) (h₂ : σ ⊨ D') : False := by
  obtain ⟨r, i, k, a, k', a', hk, s, s'⟩ := h
  obtain ⟨_, e, _⟩ := Decision.holds_ctor_iff.mp (h₁ _ (s.subset List.mem_cons_self))
  obtain ⟨_, e', _⟩ := Decision.holds_ctor_iff.mp (h₂ _ (s'.subset List.mem_cons_self))
  rw [e] at e'
  cases e'
  exact hk rfl

/-- In the order of the demands: a common start, and then one choice with two alternatives. -/
theorem trace (h : Forks D D') : ∃ p i k a k' a', k ≠ k' ∧
    (p ++ [(i, Decision.ctor k a)]) <+: D.reverse ∧ (p ++ [(i, Decision.ctor k' a')]) <+: D'.reverse := by
  obtain ⟨r, i, k, a, k', a', hk, s, s'⟩ := h
  refine ⟨r.reverse, i, k, a, k', a', hk, ?_, ?_⟩
  · rw [← List.reverse_cons]; exact List.reverse_prefix.mpr s
  · rw [← List.reverse_cons]; exact List.reverse_prefix.mpr s'

end Forks

theorem suffix_of_grows {D D' : DecisionMap} (h : Grows D D') : D <:+ D' := by
  induction h with
  | refl => exact List.suffix_refl _
  | step i d _ _ ih => exact ih.trans (List.suffix_cons _ _)

theorem branchMaps_forks (i : ID) (D : DecisionMap) :
    ∀ (ars : List Nat) (k : Nat), (branchMaps i D k ars).Pairwise Forks
  | [], _ => .nil
  | a :: ars, k => by
    refine List.pairwise_cons.mpr ⟨fun E hE => ?_, branchMaps_forks i D ars (k + 1)⟩
    obtain ⟨k', a', hk, rfl⟩ := branchMaps_mem hE
    exact ⟨D, i, k, a, k', a', Nat.ne_of_lt hk, List.suffix_refl _, List.suffix_refl _⟩

section Tree

variable {α : Type} [Normalize α]

theorem kids_forks (t : α) (D : DecisionMap) : (kids t D).Pairwise Forks := by
  unfold kids
  cases Normalize.probe D t with
  | need i ars => exact branchMaps_forks i D ars 0
  | assume i D' => exact List.pairwise_singleton _ _
  | _ => exact .nil

theorem kids_suffix [OpenSteps α] {t : α} {D E : DecisionMap} (h : E ∈ kids t D) : D <:+ E :=
  suffix_of_grows (kids_grows h)

end Tree

/-! ## The account -/

/-- The finished paths of a round: answers, failures, and cuts by fuel. -/
structure Account (α : Type) where
  answers : List (Answer α)
  failed : List DecisionMap
  cut : List DecisionMap

namespace Account

variable {α : Type}

def empty : Account α := ⟨[], [], []⟩

/-- The maps of the finished paths. -/
def maps (l : Account α) : List DecisionMap := l.answers.map Answer.map ++ (l.failed ++ l.cut)

/-- File a node under what its probe says. A choice or a guard finishes nothing. -/
def file (l : Account α) (D : DecisionMap) : Probe α → Account α
  | .value v => { l with answers := ⟨v, D⟩ :: l.answers }
  | .fail => { l with failed := D :: l.failed }
  | .cut => { l with cut := D :: l.cut }
  | .need .. | .assume .. => l

end Account

/-- Whether a probe finishes its path. -/
def Ends {α : Type} : Probe α → Prop
  | .need .. | .assume .. => False
  | _ => True

instance {α : Type} : (p : Probe α) → Decidable (Ends p)
  | .value _ | .fail | .cut => isTrue trivial
  | .need .. | .assume .. => isFalse id

section File

variable {α : Type} (l : Account α) (D : DecisionMap)

theorem file_maps_of_ends {p : Probe α} (h : Ends p) : (l.file D p).maps.Perm (D :: l.maps) := by
  cases p with
  | value v => exact List.Perm.refl _
  | fail => exact List.perm_middle
  | cut =>
    show (l.answers.map Answer.map ++ (l.failed ++ D :: l.cut)).Perm _
    rw [← List.append_assoc]
    refine List.perm_middle.trans ?_
    rw [List.append_assoc]
    exact .refl _
  | need => exact h.elim
  | assume => exact h.elim

theorem file_of_not_ends {p : Probe α} (h : ¬ Ends p) : l.file D p = l := by
  cases p with
  | need | assume => rfl
  | _ => exact (h trivial).elim

end File

section Tour

variable {α : Type} [Normalize α]

theorem kids_of_ends {t : α} {D : DecisionMap} (h : Ends (Normalize.probe D t)) : kids t D = [] := by
  unfold kids
  cases hp : Normalize.probe D t with
  | need | assume => rw [hp] at h; exact h.elim
  | _ => rfl

/-- **The search `bfs`, with a full account**: the finished paths, and those that wait when the budget is spent. -/
def tour (t : α) : Nat → List DecisionMap → List DecisionMap → Account α → Account α × List DecisionMap
  | 0, front, back, l => (l, front ++ back.reverse)
  | b + 1, D :: front, back, l => tour t b front ((kids t D).reverse ++ back) (l.file D (Normalize.probe D t))
  | b + 1, [], back, l => match back.reverse with
    | [] => (l, [])
    | D :: front => tour t b front (kids t D).reverse (l.file D (Normalize.probe D t))

/-- **What one step keeps, the round keeps.** A step takes the first waiting map, files it, and puts its children last. -/
theorem tour_keeps (t : α) (J : Account α → List DecisionMap → Prop)
    (step : ∀ l D rest, J l (D :: rest) → J (l.file D (Normalize.probe D t)) (rest ++ kids t D)) :
    ∀ (b : Nat) (front back : List DecisionMap) (l : Account α), J l (front ++ back.reverse) →
      J (tour t b front back l).1 (tour t b front back l).2
  | 0, _, _, _, h => h
  | b + 1, D :: front, back, l, h => by
    simp only [tour]
    apply tour_keeps t J step b
    rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]
    exact step l D _ h
  | b + 1, [], back, l, h => by
    simp only [tour]
    split
    · rename_i hb; rw [hb] at h; exact h
    · rename_i D front hb
      apply tour_keeps t J step b
      rw [List.reverse_reverse]
      rw [hb] at h
      exact step l D front h

/-- `tour` is the runtime's search: the same answers, and its flags say whether a path was cut or waits. -/
theorem bfs_tour (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) (l : Account α),
    r.answers = l.answers → r.flags.narrowingCut = !l.cut.isEmpty → r.flags.budgetCut = false →
      (bfs t b front back r).answers = (tour t b front back l).1.answers ∧
      (bfs t b front back r).flags.narrowingCut = !(tour t b front back l).1.cut.isEmpty ∧
      (bfs t b front back r).flags.budgetCut = !(tour t b front back l).2.isEmpty := by
  have step : ∀ (D : DecisionMap) (r : Result α) (l : Account α), r.answers = l.answers →
      r.flags.narrowingCut = (!l.cut.isEmpty) → r.flags.budgetCut = false →
      (record D r (Normalize.probe D t)).answers = (l.file D (Normalize.probe D t)).answers ∧
      (record D r (Normalize.probe D t)).flags.narrowingCut = (!(l.file D (Normalize.probe D t)).cut.isEmpty) ∧
      (record D r (Normalize.probe D t)).flags.budgetCut = false := by
    intro D r l h₁ h₂ h₃
    cases Normalize.probe D t with
    | value v => exact ⟨congrArg _ h₁, h₂, h₃⟩
    | cut => exact ⟨h₁, rfl, h₃⟩
    | _ => exact ⟨h₁, h₂, h₃⟩
  intro b
  induction b with
  | zero =>
    intro front back r l h₁ h₂ h₃
    cases front with
    | cons D front => exact ⟨h₁, h₂, rfl⟩
    | nil => cases back with
      | nil => exact ⟨h₁, h₂, h₃⟩
      | cons D back =>
        refine ⟨h₁, h₂, ?_⟩
        show true = !([] ++ (D :: back).reverse).isEmpty
        rw [List.nil_append, List.reverse_cons]
        cases back.reverse <;> rfl
  | succ b ih =>
    intro front back r l h₁ h₂ h₃
    cases front with
    | cons D front =>
      obtain ⟨s₁, s₂, s₃⟩ := step D r l h₁ h₂ h₃
      simp only [bfs, tour, visit]
      exact ih _ _ _ _ s₁ s₂ s₃
    | nil =>
      simp only [bfs, tour]
      cases back.reverse with
      | nil => exact ⟨h₁, h₂, h₃⟩
      | cons D front =>
        obtain ⟨s₁, s₂, s₃⟩ := step D r l h₁ h₂ h₃
        exact ih _ _ _ _ s₁ s₂ s₃

/-- **The account of one round** from the root: the finished paths and the waiting ones. -/
def round (t : α) (budget : Nat) : Account α × List DecisionMap := tour t budget [[]] [] .empty

/-- All maps of a round's account. -/
def everywhere (r : Account α × List DecisionMap) : List DecisionMap := r.1.maps ++ r.2

/-- **The account is that of the runtime's round.** -/
theorem searchAt_round (P : Program α) (n budget : Nat) :
    (searchAt P n budget).answers = (round (P n Supply.root) budget).1.answers.reverse ∧
    (searchAt P n budget).flags.narrowingCut = !(round (P n Supply.root) budget).1.cut.isEmpty ∧
    (searchAt P n budget).flags.budgetCut = !(round (P n Supply.root) budget).2.isEmpty :=
  let ⟨h₁, h₂, h₃⟩ := bfs_tour (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩ .empty rfl rfl rfl
  ⟨congrArg List.reverse h₁, h₂, h₃⟩

theorem round_keeps (t : α) (budget : Nat) (J : Account α → List DecisionMap → Prop) (start : J .empty [[]])
    (step : ∀ l D rest, J l (D :: rest) → J (l.file D (Normalize.probe D t)) (rest ++ kids t D)) :
    J (round t budget).1 (round t budget).2 :=
  tour_keeps t J step budget [[]] [] .empty start

/-- What the account says of a finished path is what the probe said. -/
structure Honest (t : α) (l : Account α) : Prop where
  answers : ∀ a ∈ l.answers, Normalize.probe a.map t = .value a.value
  failed : ∀ D ∈ l.failed, Normalize.probe D t = .fail
  cut : ∀ D ∈ l.cut, Normalize.probe D t = .cut

theorem round_honest (t : α) (budget : Nat) : Honest t (round t budget).1 := by
  refine round_keeps t budget (fun l _ => Honest t l)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ fun l D rest h => ?_
  cases hp : Normalize.probe D t with
  | value v =>
    refine ⟨fun a ha => ?_, h.failed, h.cut⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp
    · exact h.answers a ha
  | fail =>
    refine ⟨h.answers, fun E hE => ?_, h.cut⟩
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hp
    · exact h.failed E hE
  | cut =>
    refine ⟨h.answers, h.failed, fun E hE => ?_⟩
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hp
    · exact h.cut E hE
  | _ => exact h

/-- Each map of a round is a node of the search tree. -/
theorem round_nodes (t : α) (budget : Nat) : ∀ D ∈ everywhere (round t budget), ∃ d, D ∈ levels t d := by
  refine round_keeps t budget (fun l q => ∀ D ∈ l.maps ++ q, ∃ d, D ∈ levels t d)
    (fun D hD => ⟨0, hD⟩) fun l D rest h E hE => ?_
  have hD := h D (List.mem_append_right _ List.mem_cons_self)
  rcases List.mem_append.mp hE with hE | hE
  · by_cases he : Ends (Normalize.probe D t)
    · rcases List.mem_cons.mp ((file_maps_of_ends l D he).mem_iff.mp hE) with rfl | hE
      · exact hD
      · exact h E (List.mem_append_left _ hE)
    · rw [file_of_not_ends l D he] at hE
      exact h E (List.mem_append_left _ hE)
  · rcases List.mem_append.mp hE with hE | hE
    · exact h E (List.mem_append_right _ (List.mem_cons_of_mem _ hE))
    · obtain ⟨d, hd⟩ := hD
      exact ⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hE⟩⟩

/-! ## Paths fork, so regions are disjoint -/

/-- **Any two paths of a round fork**, finished or waiting, whatever the program, the fuel and the budget. -/
theorem round_forks [OpenSteps α] (t : α) (budget : Nat) : (everywhere (round t budget)).Pairwise Forks := by
  refine round_keeps t budget (fun l q => (l.maps ++ q).Pairwise Forks) (List.pairwise_singleton _ _)
    fun l D rest h => ?_
  by_cases he : Ends (Normalize.probe D t)
  · rw [kids_of_ends he, List.append_nil]
    refine (List.Perm.pairwise_iff (fun h => h.symm) ?_).mpr h
    exact ((file_maps_of_ends l D he).append_right rest).trans List.perm_middle.symm
  · rw [file_of_not_ends l D he]
    rw [List.pairwise_append, List.pairwise_cons] at h
    obtain ⟨hl, ⟨hD, hr⟩, hx⟩ := h
    refine List.pairwise_append.mpr ⟨hl, List.pairwise_append.mpr ⟨hr, kids_forks t D, fun A hA E hE => ?_⟩,
      fun A hA B hB => ?_⟩
    · exact (hD A hA).symm.grow (List.suffix_refl _) (kids_suffix hE)
    · rcases List.mem_append.mp hB with hB | hB
      · exact hx A hA B (List.mem_cons_of_mem _ hB)
      · exact (hx A hA D List.mem_cons_self).grow (List.suffix_refl _) (kids_suffix hB)

theorem countP_zero {γ : Type} {p : γ → Bool} : ∀ {l : List γ}, (∀ x ∈ l, p x = true → False) → l.countP p = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [List.countP_cons, countP_zero fun y hy => h y (List.mem_cons_of_mem _ hy),
      ite_eq_right fun hx => h x List.mem_cons_self hx]

theorem countP_le_one {γ : Type} {p : γ → Bool} : ∀ {l : List γ},
    l.Pairwise (fun x y => p x = true → p y = true → False) → l.countP p ≤ 1
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.countP_cons]
    cases hx : p x with
    | false => exact countP_le_one h.2
    | true =>
      rw [countP_zero fun y hy hp => h.1 y hy hx hp]
      exact Nat.le_refl _

/-- **A valuation satisfies at most one map of a round.** -/
theorem at_most_one [OpenSteps α] (t : α) (budget : Nat) (σ : Valuation) :
    (everywhere (round t budget)).countP (satB σ) ≤ 1 :=
  countP_le_one ((round_forks t budget).imp fun h h₁ h₂ => h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))

/-- **One valuation, one occurrence**: two derivations whose regions share a valuation are the same, with their value and the
order of their demands. They may come from different rounds of one program at one fuel. -/
theorem same_occurrence [OpenSteps α] {t : α} {a b : Answer α} (ha : HasDerivation t a) (hb : HasDerivation t b)
    {σ : Valuation} (h₁ : σ ⊨ a.map) (h₂ : σ ⊨ b.map) : a = b := by
  refine (ha.eq_or_differ hb).resolve_right fun ⟨i, k, x, k', x', hk, hl, hl'⟩ => ?_
  obtain ⟨_, e, _⟩ := Decision.holds_ctor_iff.mp (h₁ _ (DecisionMap.lookup_mem hl))
  obtain ⟨_, e', _⟩ := Decision.holds_ctor_iff.mp (h₂ _ (DecisionMap.lookup_mem hl'))
  rw [e] at e'
  cases e'
  exact hk rfl

/-- A property that every open node hands to one of its children stays with some path. -/
theorem round_covers (t : α) (budget : Nat) (I : DecisionMap → Prop) (start : I [])
    (step : ∀ D, I D → Ends (Normalize.probe D t) ∨ ∃ E ∈ kids t D, I E) :
    ∃ D ∈ everywhere (round t budget), I D := by
  refine round_keeps t budget (fun l q => ∃ D ∈ l.maps ++ q, I D) ⟨[], List.mem_singleton_self _, start⟩
    fun l D rest ⟨E, hE, hI⟩ => ?_
  have keep : ∀ {F}, F ∈ l.maps → F ∈ (l.file D (Normalize.probe D t)).maps := fun {F} hF => by
    by_cases he : Ends (Normalize.probe D t)
    · exact (file_maps_of_ends l D he).mem_iff.mpr (List.mem_cons_of_mem _ hF)
    · rw [file_of_not_ends l D he]; exact hF
  rcases List.mem_append.mp hE with hE | hE
  · exact ⟨E, List.mem_append_left _ (keep hE), hI⟩
  · rcases List.mem_cons.mp hE with rfl | hE
    · rcases step E hI with he | ⟨F, hF, hI⟩
      · exact ⟨E, List.mem_append_left _ ((file_maps_of_ends l E he).mem_iff.mpr List.mem_cons_self), hI⟩
      · exact ⟨F, List.mem_append_right _ (List.mem_append_right _ hF), hI⟩
    · exact ⟨E, List.mem_append_right _ (List.mem_append_left _ hE), hI⟩

end Tour

/-! ## A valuation with a value has its place -/

section Meaning

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]

/-- **The answers of a round are right under every valuation of their region.** -/
theorem answer_sem {t : α} (hG : Simulates.Good [] t) (budget : Nat) {a : Answer α}
    (ha : a ∈ (round t budget).1.answers) {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ a.map) :
    Semantics.sem σ t = Semantics.sem σ a.value := by
  have hw : a.map.WellScoped := by
    refine round_keeps t budget (fun l q => ∀ D ∈ l.maps ++ q, D.WellScoped)
      (fun D hD => by cases List.mem_singleton.mp hD; exact DecisionMap.wellScoped_nil)
      (fun l D rest h E hE => ?_) a.map
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
    have hD := h D (List.mem_append_right _ List.mem_cons_self)
    rcases List.mem_append.mp hE with hE | hE
    · by_cases he : Ends (Normalize.probe D t)
      · rcases List.mem_cons.mp ((file_maps_of_ends l D he).mem_iff.mp hE) with rfl | hE
        · exact hD
        · exact h E (List.mem_append_left _ hE)
      · rw [file_of_not_ends l D he] at hE
        exact h E (List.mem_append_left _ hE)
    · rcases List.mem_append.mp hE with hE | hE
      · exact h E (List.mem_append_right _ (List.mem_cons_of_mem _ hE))
      · exact Simulates.children_ws hD hG (ScopeIn.nil _) E hE
  exact Simulates.agree (hw.models hc hs) (Simulates.good_scoped hG) (ScopeSat.nil σ)
    ((round_honest t budget).answers a ha)

/-- **A valuation under which the program has a value** satisfies the map of an answer, with that value as its instance, or a
map that still waits. By `at_most_one` it is the only one. It is never filed under a failure or a cut. -/
theorem placed {t : α} (hG : Simulates.Good [] t) (budget : Nat) {σ : Valuation} {v : β} (hc : Coherent σ)
    (hv : Semantics.sem σ t = .value v) :
    (∃ a ∈ (round t budget).1.answers, (σ ⊨ a.map) ∧ Instance σ a.value v) ∨
      ∃ D ∈ (round t budget).2, σ ⊨ D := by
  have goes : ∀ D : DecisionMap, D.WellScoped ∧ (σ ⊨ D) → (∃ a, Normalize.probe D t = .value a) ∨
      ∃ E ∈ kids t D, E.WellScoped ∧ (σ ⊨ E) := fun D ⟨hw, hs⟩ =>
    Simulates.simulate hw hc hs hG (ScopeIn.nil D) (ScopeSat.nil σ) hv
  obtain ⟨D, hD, hI⟩ := round_covers t budget (fun D => D.WellScoped ∧ (σ ⊨ D))
    ⟨DecisionMap.wellScoped_nil, fun _ h => (nomatch h)⟩ fun D hI => by
      rcases goes D hI with ⟨a, ha⟩ | h
      · exact .inl (by rw [ha]; trivial)
      · exact .inr h
  have never : ∀ {p : Probe α}, Normalize.probe D t = p → Ends p → (∀ a, p ≠ .value a) → False := by
    intro p hp he hn
    rcases goes D hI with ⟨a, ha⟩ | ⟨E, hE, _⟩
    · exact hn a (hp.symm.trans ha)
    · rw [kids_of_ends (hp ▸ he)] at hE; cases hE
  have hh := round_honest t budget
  rcases List.mem_append.mp hD with hD | hD
  · rcases List.mem_append.mp hD with hD | hD
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
      exact .inl ⟨a, ha, hI.2, (answer_sem hG budget ha hc hI.2).symm.trans hv⟩
    · rcases List.mem_append.mp hD with hD | hD
      · exact (never (hh.failed D hD) trivial fun _ h => nomatch h).elim
      · exact (never (hh.cut D hD) trivial fun _ h => nomatch h).elim
  · exact .inr ⟨D, hD, hI.2⟩

end Meaning

end Cleap.REP24
