import KicsLean.Search
theorem CleapLibraryModule.KicsLean.Levels.runtime : True := trivial

/-!
# KicsLean.Levels: breadth-first search visits the tree level by level (step F1, F1.3)

doc/TASK-F1.md, K1, K5, T6.

`levels t d` is the list of search nodes (decision maps) at depth `d` of the tree of `t`,
in the order breadth-first search meets them: the root `[]` at depth 0, then the children
of each node of depth `d`, in order. A **derivation** of a value `x` at depth `d` is a node
of `levels t d` whose probe is `value x` (K1).

* `bfs_front`: processing a whole front of the queue, with enough budget, is the search of
  the concatenated children with the records of the front made;
* `bfs_levels`: with a budget of at least `levelCount t d` (the number of nodes up to depth
  `d`), every derivation up to depth `d` is reported;
* under `BranchingUpTo A t d` (every node above depth `d` has at most `A` children, K5),
  `levelCount t d ≤ width A d := 1 + A + … + A ^ d` (`levelCount_le_width`).

So a round finds a derivation of depth `d` as soon as its budget reaches `width A d`,
whatever the fuel, which is the step the fair schedule needs (`KicsLean.FairDiscovery`).
Without a bound on branching there is no such budget: `Cleap.Tests.Fairness.wide`.
-/

namespace KicsLean

variable {α : Type} [Normalize α]

/-- The children of a node in the tree of `t`. -/
def kids (t : α) (D : DecisionMap) : List DecisionMap := children D (Normalize.probe D t)

/-- The nodes at depth `d` of the tree of `t`, in breadth-first order. -/
def levels (t : α) : Nat → List DecisionMap
  | 0 => [[]]
  | d + 1 => (levels t d).flatMap (kids t)

/-- The number of nodes at depth at most `d`. -/
def levelCount (t : α) : Nat → Nat
  | 0 => (levels t 0).length
  | d + 1 => levelCount t d + (levels t (d + 1)).length

/-- A derivation of `x` at depth `d` in the tree of `t` (K1). -/
def Derivation (t : α) (d : Nat) (D : DecisionMap) (x : α) : Prop :=
  D ∈ levels t d ∧ Normalize.probe D t = .value x

/-- Every node above depth `d` has at most `A` children (K5). -/
def BranchingUpTo (A : Nat) (t : α) (d : Nat) : Prop :=
  ∀ j, j < d → ∀ D ∈ levels t j, (kids t D).length ≤ A

/-- Every node has at most `A` children. -/
def BoundedBranching (A : Nat) (t : α) : Prop := ∀ D, (kids t D).length ≤ A

theorem BoundedBranching.upTo {A : Nat} {t : α} (h : BoundedBranching A t) (d : Nat) :
    BranchingUpTo A t d := fun _ _ D _ => h D

/-- `1 + A + … + A ^ d`. -/
def width (A : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => 1 + A * width A d

/-! ## The queue, a front at a time -/

/-- The record of a list of nodes, in order. -/
def recordAll (t : α) : List DecisionMap → Result α → Result α
  | [], r => r
  | D :: Ds, r => recordAll t Ds (record D r (Normalize.probe D t))

/-- An empty front: the back, reversed, becomes the front. -/
theorem bfs_nil_front (t : α) (b : Nat) (back : List DecisionMap) (r : Result α) :
    bfs t b [] back r = bfs t b back.reverse [] r := by
  cases b with
  | zero =>
    cases back with
    | nil => rfl
    | cons D back =>
      cases h : (D :: back).reverse with
      | nil => simp at h
      | cons E front => rfl
  | succ b =>
    cases h : back.reverse with
    | nil =>
      have : back = [] := List.reverse_eq_nil_iff.mp h
      subst this; rfl
    | cons D front =>
      simp only [bfs, h, List.append_nil]

/-- Processing the front `xs` of the queue, with budget for all of it: the children of `xs`
join the back in order and `xs` is recorded. -/
theorem bfs_front (t : α) :
    ∀ (xs : List DecisionMap) (b : Nat) (back : List DecisionMap) (r : Result α),
      bfs t (b + xs.length) xs back r =
        bfs t b [] ((xs.flatMap (kids t)).reverse ++ back) (recordAll t xs r)
  | [], b, back, r => by simp [recordAll]
  | D :: xs, b, back, r => by
    rw [show b + (D :: xs).length = (b + xs.length) + 1 by simp; omega]
    simp only [bfs, visit]
    rw [bfs_front t xs b]
    simp [recordAll, kids, List.flatMap_cons, List.reverse_append, List.append_assoc]

/-- An answer once recorded stays. -/
theorem bfs_keeps (t : α) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) (a : Answer α),
      a ∈ r.answers → a ∈ (bfs t b front back r).answers := by
  intro b
  induction b with
  | zero => intro front back r a ha; cases front <;> cases back <;> exact ha
  | succ b ih =>
    intro front back r a ha
    have hrec : ∀ D p, a ∈ (record D r p).answers := by
      intro D p; cases p <;> simp [record, ha]
    cases front with
    | cons D front => exact ih _ _ _ a (hrec D _)
    | nil =>
      simp only [bfs]
      split
      · exact ha
      · exact ih _ _ _ a (hrec _ _)

theorem recordAll_keeps (t : α) :
    ∀ (xs : List DecisionMap) (r : Result α) (a : Answer α), a ∈ r.answers →
      a ∈ (recordAll t xs r).answers
  | [], _, _, ha => ha
  | D :: xs, r, a, ha => by
    apply recordAll_keeps t xs
    cases h : Normalize.probe D t <;> simp [record, ha]

/-- Recording a list records each value in it. -/
theorem recordAll_mem (t : α) :
    ∀ (xs : List DecisionMap) (r : Result α) {D : DecisionMap} {x : α}, D ∈ xs →
      Normalize.probe D t = .value x → ⟨x, D⟩ ∈ (recordAll t xs r).answers
  | [], _, _, _, h, _ => by cases h
  | E :: xs, r, D, x, hD, hx => by
    rcases List.mem_cons.mp hD with rfl | hD
    · apply recordAll_keeps t xs
      simp [record, hx]
    · exact recordAll_mem t xs _ hD hx

/-- The search from the root, after the levels up to `d` with budget for all of them: the
next level is the front, and every level up to `d` is recorded. -/
theorem bfs_levels_state (t : α) :
    ∀ (d b : Nat) (r : Result α),
      ∃ r', (∀ j, j ≤ d → ∀ D x, D ∈ levels t j → Normalize.probe D t = .value x →
          ⟨x, D⟩ ∈ r'.answers) ∧
        bfs t (b + levelCount t d) [[]] [] r = bfs t b (levels t (d + 1)) [] r'
  | 0, b, r => by
    refine ⟨recordAll t [[]] r, ?_, ?_⟩
    · intro j hj D x hD hx
      have : j = 0 := Nat.le_zero.mp hj
      subst this
      exact recordAll_mem t [[]] r hD hx
    · show bfs t (b + [[]].length) [[]] [] r = _
      rw [bfs_front, bfs_nil_front]
      simp [levels]
  | d + 1, b, r => by
    obtain ⟨r', hr', heq⟩ := bfs_levels_state t d (b + (levels t (d + 1)).length) r
    refine ⟨recordAll t (levels t (d + 1)) r', ?_, ?_⟩
    · intro j hj D x hD hx
      rcases Nat.lt_or_ge j (d + 1) with h | h
      · exact recordAll_keeps t _ _ _ (hr' j (Nat.le_of_lt_succ h) D x hD hx)
      · have : j = d + 1 := Nat.le_antisymm hj h
        subst this
        exact recordAll_mem t _ r' hD hx
    · have : b + levelCount t (d + 1) = b + (levels t (d + 1)).length + levelCount t d := by
        simp only [levelCount]; omega
      rw [this, heq, bfs_front, bfs_nil_front]
      simp [levels]

/-- **Breadth-first search visits level by level.** With a budget of at least the number of
nodes up to depth `d`, every derivation up to depth `d` is an answer of the round. -/
theorem bfs_levels (t : α) {d B : Nat} (hB : levelCount t d ≤ B) {j : Nat} (hj : j ≤ d)
    {D : DecisionMap} {x : α} (h : Derivation t j D x) (r : Result α) :
    ⟨x, D⟩ ∈ (bfs t B [[]] [] r).answers := by
  obtain ⟨r', hr', heq⟩ := bfs_levels_state t d (B - levelCount t d) r
  rw [show B = B - levelCount t d + levelCount t d by omega, heq]
  exact bfs_keeps t _ _ _ _ _ (hr' j hj D x h.1 h.2)

/-! ## Counting -/

theorem flatMap_length_le {A : Nat} (f : DecisionMap → List DecisionMap) :
    ∀ (xs : List DecisionMap), (∀ D ∈ xs, (f D).length ≤ A) →
      (xs.flatMap f).length ≤ A * xs.length
  | [], _ => by simp
  | D :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h D List.mem_cons_self
    have h2 := flatMap_length_le f xs (fun E hE => h E (List.mem_cons_of_mem _ hE))
    rw [Nat.mul_succ]
    omega

/-- Nodes per level under bounded branching: at most `A ^ j`. -/
theorem levels_length_le {A : Nat} {t : α} {d : Nat} (h : BranchingUpTo A t d) :
    ∀ j, j ≤ d → (levels t j).length ≤ A ^ j
  | 0, _ => by simp [levels]
  | j + 1, hj => by
    simp only [levels]
    have ih := levels_length_le h j (Nat.le_of_succ_le hj)
    have := flatMap_length_le (kids t) (levels t j) (h j (Nat.lt_of_succ_le hj))
    rw [Nat.pow_succ]
    calc _ ≤ A * (levels t j).length := this
      _ ≤ A * A ^ j := Nat.mul_le_mul_left _ ih
      _ = A ^ j * A := Nat.mul_comm _ _

/-- `1 + A + … + A ^ (d + 1) = (1 + … + A ^ d) + A ^ (d + 1)`. -/
theorem width_succ (A : Nat) : ∀ d, width A (d + 1) = width A d + A ^ (d + 1)
  | 0 => by simp [width, Nat.add_comm]
  | d + 1 => by
    show 1 + A * width A (d + 1) = (1 + A * width A d) + A ^ (d + 2)
    rw [width_succ A d, Nat.mul_add, show A ^ (d + 2) = A * A ^ (d + 1) from by rw [Nat.pow_succ, Nat.mul_comm]]
    omega

/-- **The budget a derivation of depth `d` needs**, under bounded branching. -/
theorem levelCount_le_width {A : Nat} {t : α} {d : Nat} (h : BranchingUpTo A t d) :
    levelCount t d ≤ width A d := by
  have : ∀ j, j ≤ d → levelCount t j ≤ width A j := by
    intro j
    induction j with
    | zero => intro _; simp [levelCount, levels, width]
    | succ j ih =>
      intro hj
      simp only [levelCount]
      rw [width_succ]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hj)) (levels_length_le h (j + 1) hj)
  exact this d (Nat.le_refl _)

/-- A round of `searchAt` reports every derivation up to depth `d` once its budget reaches
`width A d`. -/
theorem searchAt_levels (P : Program α) (n : Nat) {A d budget : Nat}
    (hA : BranchingUpTo A (P n Supply.root) d) (hb : width A d ≤ budget) {j : Nat} (hj : j ≤ d)
    {D : DecisionMap} {x : α} (h : Derivation (P n Supply.root) j D x) :
    ⟨x, D⟩ ∈ (searchAt P n budget).answers := by
  simp only [searchAt, List.mem_reverse]
  exact bfs_levels _ (Nat.le_trans (levelCount_le_width hA) hb) hj h _

end KicsLean
