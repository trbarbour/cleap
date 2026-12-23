import KicsLean.Levels
import KicsLean.CapsuleCount
theorem CleapLibraryModule.KicsLean.Parallel.runtime : True := trivial

/-!
# Parallel search, first slice (step C4)

doc/TASK-C4.md; doc/DESIGN.md D25, D33, L7; doc/REVIEW-D23-25.md question 7 (accepted: a
deterministic budget split, results merged as a bag, a test that permutes the order in which
workers finish); doc/REVIEW-39-53.md §5 (a deterministic split can still starve a branch).

**The round.** `parSearchAt P n d budget sched` searches the tree of `P n s₀` in two phases.
The nodes above depth `d` are visited sequentially (`prefixNodes`), and each costs one unit of
the budget. Every node at depth `d` then becomes a worker, which runs the ordinary breadth-first
search (`bfs`) from that node with its own share of the remaining budget (`split`: equal
shares, the remainder to the first workers). The workers' results are merged in the order in
which they finish, given by a `Schedule`: any function that permutes a list, with its proof.
`parSearchAtTasks` is the same round with each worker in a `Task.spawn`.

**Theorems.**
* `split_length`, `split_sum`, `split_share_ge`: the shares, one per worker, add up to the
  budget, and each is at least `budget / k`.
* `parSearchAt_schedule`: the round's answers are the same bag, and its flags and node count
  are equal, for every completion order (`Bag.ofList` corollary `parSearchAt_bag`).
* `parSearchAtTasks_eq`: the version with tasks is the model.
* `parSearchAt_agrees`: when neither the parallel round nor the sequential round at the same
  budget stops for budget, their answers are permutations of each other, and their flags and
  node counts are equal. The key lemma is `bfs_trace`: a breadth-first run that does not stop
  for budget records exactly the nodes of the subtrees of its queue, in some order.

Not claimed: that the parallel round finishes whenever the sequential one does (the even split
can starve a branch; exhibit `starved` in the tests), fairness, or any speed-up.
-/

namespace KicsLean

variable {α : Type} [Normalize α]

/-! ## Subtrees -/

/-- The nodes of the subtree of `D`, to depth `n` (depth-first order). -/
def subtree (t : α) : Nat → DecisionMap → List DecisionMap
  | 0, _ => []
  | n + 1, D => D :: (kids t D).flatMap (subtree t n)

/-- The subtree of `D` lies within depth `n`: one more level adds nothing. -/
def Full (t : α) (n : Nat) (D : DecisionMap) : Prop := subtree t n D = subtree t (n + 1) D

theorem flatMap_sublist {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, List.Sublist (f x) (g x)) → List.Sublist (l.flatMap f) (l.flatMap g)
  | [], _ => List.Sublist.slnil
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h x List.mem_cons_self)
      (flatMap_sublist l fun y hy => h y (List.mem_cons_of_mem x hy))

theorem flatMap_eq_of_sublist {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, List.Sublist (f x) (g x)) → l.flatMap f = l.flatMap g →
      ∀ x ∈ l, f x = g x
  | [], _, _, x, hx => nomatch hx
  | y :: l, h, he, x, hx => by
    simp only [List.flatMap_cons] at he
    have hy := h y List.mem_cons_self
    have hl := flatMap_sublist l fun z hz => h z (List.mem_cons_of_mem y hz)
    have hlen := congrArg List.length he
    rw [List.length_append, List.length_append] at hlen
    have h1 := hy.length_le
    have h2 := hl.length_le
    have hfy : f y = g y := hy.eq_of_length (by omega)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfy
    · rw [hfy] at he
      exact flatMap_eq_of_sublist l (fun z hz => h z (List.mem_cons_of_mem y hz))
        (List.append_cancel_left he) x hx

theorem flatMap_congr' {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr' l fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem subtree_sublist (t : α) : ∀ (n : Nat) (D : DecisionMap),
    List.Sublist (subtree t n D) (subtree t (n + 1) D)
  | 0, _ => List.nil_sublist _
  | n + 1, D => by
    show List.Sublist (D :: (kids t D).flatMap (subtree t n))
      (D :: (kids t D).flatMap (subtree t (n + 1)))
    exact (flatMap_sublist _ fun c _ => subtree_sublist t n c).cons_cons D

theorem Full.child {t : α} {n : Nat} {D : DecisionMap} (h : Full t (n + 1) D) :
    ∀ c ∈ kids t D, Full t n c := by
  have h' : (kids t D).flatMap (subtree t n) = (kids t D).flatMap (subtree t (n + 1)) :=
    List.cons.inj h |>.2
  exact flatMap_eq_of_sublist _ (fun c _ => subtree_sublist t n c) h'

theorem Full.of_kids {t : α} {n : Nat} {D : DecisionMap} (h : ∀ c ∈ kids t D, Full t n c) :
    Full t (n + 1) D := by
  show D :: (kids t D).flatMap (subtree t n) = D :: (kids t D).flatMap (subtree t (n + 1))
  rw [flatMap_congr' _ h]

theorem Full.succ {t : α} : ∀ {n : Nat} {D : DecisionMap}, Full t n D → Full t (n + 1) D
  | 0, D, h => nomatch (h : ([] : List DecisionMap) = [D] ++ _)
  | _ + 1, _, h => Full.of_kids fun c hc => Full.succ (h.child c hc)

/-- A full subtree is the same at every larger depth. -/
theorem Full.eq {t : α} {n : Nat} {D : DecisionMap} (h : Full t n D) :
    ∀ m, n ≤ m → subtree t m D = subtree t n D := by
  intro m hm
  induction m with
  | zero =>
    have : n = 0 := Nat.le_zero.mp hm
    subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_ge m n with hlt | hge
    · have : n = m + 1 := Nat.le_antisymm hm hlt
      subst this; rfl
    · have hf : Full t m D := by
        clear ih hm
        induction hge with
        | refl => exact h
        | step _ ih' => exact ih'.succ
      rw [← hf, ih hge]

/-! ## Recording a list of nodes, in closed form -/

/-- The answers of a list of nodes, in order. -/
def valsOf (t : α) (Ds : List DecisionMap) : List (Answer α) :=
  Ds.filterMap fun D => match Normalize.probe D t with
    | .value v => some ⟨v, D⟩
    | _ => none

/-- Whether a node of the list meets a `cut`. -/
def cutIn (t : α) (Ds : List DecisionMap) : Bool :=
  Ds.any fun D => match Normalize.probe D t with
    | .cut => true
    | _ => false

theorem recordAll_closed (t : α) : ∀ (Ds : List DecisionMap) (r : Result α),
    (recordAll t Ds r).answers = (valsOf t Ds).reverse ++ r.answers ∧
      (recordAll t Ds r).flags =
        { r.flags with narrowingCut := r.flags.narrowingCut || cutIn t Ds } ∧
      (recordAll t Ds r).nodes = r.nodes + Ds.length
  | [], r => ⟨rfl, by cases r; simp [cutIn, recordAll], rfl⟩
  | D :: Ds, r => by
    obtain ⟨ha, hf, hn⟩ := recordAll_closed t Ds (record D r (Normalize.probe D t))
    show (recordAll t Ds (record D r (Normalize.probe D t))).answers = _ ∧
      (recordAll t Ds (record D r (Normalize.probe D t))).flags = _ ∧
      (recordAll t Ds (record D r (Normalize.probe D t))).nodes = _
    rw [ha, hf, hn]
    cases hp : Normalize.probe D t <;>
      simp [record, valsOf, cutIn, hp, Nat.add_assoc, Nat.add_comm 1]

/-! ## A breadth-first run records its queue's subtrees -/

/-- The nodes of the subtrees of a queue. -/
def visited (t : α) (n : Nat) (Q : List DecisionMap) : List DecisionMap := Q.flatMap (subtree t n)

omit [Normalize α] in
theorem record_budgetCut (D : DecisionMap) (r : Result α) (p : Probe α) :
    (record D r p).flags.budgetCut = r.flags.budgetCut := by
  cases p <;> rfl

/-- **The trace of a breadth-first run.** If the run does not stop for budget, every queued
subtree lies within the remaining budget's depth, and the run is the record of a permutation of
the queued subtrees' nodes. -/
theorem bfs_trace (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
    (bfs t b front back r).flags.budgetCut = false →
      (∀ E ∈ front ++ back.reverse, Full t b E) ∧
      ∃ Ds, List.Perm Ds (visited t b (front ++ back.reverse)) ∧
        bfs t b front back r = recordAll t Ds r := by
  intro b
  induction b with
  | zero =>
    intro front back r h
    cases front with
    | cons D front => exact absurd h (by simp [bfs])
    | nil =>
      cases back with
      | cons D back => exact absurd h (by simp [bfs])
      | nil => exact ⟨fun _ h => (nomatch h), [], List.Perm.nil, rfl⟩
  | succ b ih =>
    /- The step for a nonempty front. -/
    have step : ∀ (D : DecisionMap) (front back : List DecisionMap) (r : Result α),
        (bfs t b front ((kids t D).reverse ++ back) (record D r (Normalize.probe D t))).flags.budgetCut
          = false →
        (∀ E ∈ D :: (front ++ back.reverse), Full t (b + 1) E) ∧
        ∃ Ds, List.Perm Ds (visited t (b + 1) (D :: (front ++ back.reverse))) ∧
          bfs t b front ((kids t D).reverse ++ back) (record D r (Normalize.probe D t)) =
            recordAll t Ds r := by
      intro D front back r h
      obtain ⟨hfull, Ds, hperm, heq⟩ := ih front ((kids t D).reverse ++ back) _ h
      rw [List.reverse_append, List.reverse_reverse] at hfull hperm
      have hQ : ∀ E ∈ front ++ back.reverse, Full t b E := fun E hE =>
        hfull E (by rw [← List.append_assoc]; exact List.mem_append_left _ hE)
      have hK : ∀ E ∈ kids t D, Full t b E := fun E hE =>
        hfull E (by rw [← List.append_assoc]; exact List.mem_append_right _ hE)
      refine ⟨?_, D :: Ds, ?_, heq⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact Full.of_kids hK
        · exact (hQ E hE).succ
      · have hv : visited t (b + 1) (D :: (front ++ back.reverse)) =
            D :: ((kids t D).flatMap (subtree t b) ++ visited t b (front ++ back.reverse)) := by
          unfold visited
          rw [List.flatMap_cons, flatMap_congr' (front ++ back.reverse) fun E hE => (hQ E hE).symm]
          rfl
        rw [hv]
        refine List.Perm.cons D (hperm.trans ?_)
        unfold visited
        rw [← List.append_assoc, List.flatMap_append]
        exact List.perm_append_comm
    intro front back r h
    cases front with
    | cons D front =>
      simp only [bfs, visit] at h ⊢
      have := step D front back r h
      simpa only [List.cons_append, kids] using this
    | nil =>
      rw [bfs_nil_front] at h ⊢
      cases hb : back.reverse with
      | nil => exact ⟨fun _ h => by simp at h, [], by simp [visited], by simp [bfs, recordAll]⟩
      | cons D front =>
        rw [hb] at h
        simp only [bfs, visit] at h ⊢
        have := step D front [] r h
        simpa only [List.nil_append, List.reverse_nil, List.append_nil, kids] using this

/-! ## Levels from a queue -/

/-- The nodes at depth `d` below a queue. -/
def levelsFrom (t : α) (Q : List DecisionMap) : Nat → List DecisionMap
  | 0 => Q
  | d + 1 => (levelsFrom t Q d).flatMap (kids t)

theorem levelsFrom_root (t : α) : ∀ d, levelsFrom t [[]] d = levels t d
  | 0 => rfl
  | d + 1 => by
    show (levelsFrom t [[]] d).flatMap (kids t) = (levels t d).flatMap (kids t)
    rw [levelsFrom_root t d]

/-- The nodes above depth `d`, level by level. -/
def prefixNodes (t : α) (d : Nat) : List DecisionMap := (List.range d).flatMap (levels t)

theorem visited_succ (t : α) (n : Nat) : ∀ Q : List DecisionMap,
    List.Perm (visited t (n + 1) Q) (Q ++ visited t n (Q.flatMap (kids t)))
  | [] => List.Perm.nil
  | D :: Q => by
    have ih := visited_succ t n Q
    unfold visited at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_append, List.cons_append]
    show List.Perm (D :: ((kids t D).flatMap (subtree t n) ++ Q.flatMap (subtree t (n + 1)))) _
    refine List.Perm.cons D ?_
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem visited_levels (t : α) (Q : List DecisionMap) : ∀ d n,
    List.Perm (visited t (n + d) Q)
      ((List.range d).flatMap (levelsFrom t Q) ++ visited t n (levelsFrom t Q d))
  | 0, n => by simp [levelsFrom]
  | d + 1, n => by
    rw [show n + (d + 1) = (n + 1) + d by omega]
    refine (visited_levels t Q d (n + 1)).trans ?_
    rw [List.range_succ, List.flatMap_append, List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact visited_succ t n _

/-- Every node at depth `d` of a tree full at depth `n + d` is full at depth `n`. -/
theorem Full.levels {t : α} : ∀ {d n : Nat}, Full t (n + d) [] → ∀ E ∈ levels t d, Full t n E
  | 0, _, h, E, hE => by
    have : E = [] := List.mem_singleton.mp hE
    subst this; exact h
  | d + 1, n, h, E, hE => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    have hD' : Full t (n + 1) D :=
      Full.levels (d := d) (n := n + 1) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h) D hD
    exact hD'.child E hE

/-! ## Answers, cuts and lengths over joined lists -/

theorem valsOf_append (t : α) (A B : List DecisionMap) :
    valsOf t (A ++ B) = valsOf t A ++ valsOf t B := List.filterMap_append

theorem valsOf_flatMap {β : Type} (t : α) (f : β → List DecisionMap) :
    ∀ l : List β, valsOf t (l.flatMap f) = l.flatMap fun x => valsOf t (f x)
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, valsOf_append, valsOf_flatMap t f l]

theorem cutIn_append (t : α) (A B : List DecisionMap) :
    cutIn t (A ++ B) = (cutIn t A || cutIn t B) := List.any_append

theorem cutIn_flatMap {β : Type} (t : α) (f : β → List DecisionMap) :
    ∀ l : List β, cutIn t (l.flatMap f) = l.any fun x => cutIn t (f x)
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, cutIn_append, cutIn_flatMap t f l, List.any_cons]

theorem perm_flatMap_congr {β γ : Type} {f g : β → List γ} :
    ∀ l : List β, (∀ x ∈ l, List.Perm (f x) (g x)) → List.Perm (l.flatMap f) (l.flatMap g)
  | [], _ => List.Perm.nil
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact List.Perm.append (h x List.mem_cons_self)
      (perm_flatMap_congr l fun y hy => h y (List.mem_cons_of_mem x hy))

theorem any_congr' {β : Type} {p q : β → Bool} :
    ∀ l : List β, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.any_cons, h x List.mem_cons_self,
      any_congr' l fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- The sum of a list of naturals (local, to keep the proofs elementary). -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: l => x + natSum l

theorem natSum_perm {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) : natSum l₁ = natSum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [natSum, ih]
  | swap x y l => simp only [natSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem length_flatMap' {β γ : Type} (f : β → List γ) :
    ∀ l : List β, (l.flatMap f).length = natSum (l.map fun x => (f x).length)
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, natSum, length_flatMap' f l]

theorem natSum_congr {β : Type} {f g : β → Nat} :
    ∀ l : List β, (∀ x ∈ l, f x = g x) → natSum (l.map f) = natSum (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, natSum, h x List.mem_cons_self,
      natSum_congr l fun y hy => h y (List.mem_cons_of_mem x hy)]

/-! ## The budget split -/

/-- **Deterministic shares**: `k` shares of `budget`, equal up to one, the larger ones first. -/
def split (budget k : Nat) : List Nat :=
  if k = 0 then []
  else List.replicate (budget % k) (budget / k + 1) ++ List.replicate (k - budget % k) (budget / k)

theorem split_length (budget k : Nat) : (split budget k).length = k := by
  unfold split
  split
  · rename_i h; exact h.symm
  · rename_i h
    have := Nat.mod_lt budget (Nat.pos_of_ne_zero h)
    simp only [List.length_append, List.length_replicate]
    omega

theorem natSum_replicate (n a : Nat) : natSum (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [List.replicate_succ, natSum, ih, Nat.succ_mul]; omega

theorem natSum_append (A B : List Nat) : natSum (A ++ B) = natSum A + natSum B := by
  induction A with
  | nil => simp [natSum]
  | cons x A ih => simp only [List.cons_append, natSum, ih]; omega

/-- **The shares add up to the budget** (for at least one worker). -/
theorem split_sum (budget k : Nat) (hk : k ≠ 0) : natSum (split budget k) = budget := by
  unfold split
  rw [ite_eq_right hk, natSum_append, natSum_replicate, natSum_replicate]
  have hm := Nat.mod_lt budget (Nat.pos_of_ne_zero hk)
  have hd := Nat.div_add_mod budget k
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (budget % k), ← Nat.add_assoc,
    ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hm)]
  exact hd

/-- **Every share is at least `budget / k`.** -/
theorem split_share_ge (budget k : Nat) : ∀ s ∈ split budget k, budget / k ≤ s := by
  intro s hs
  unfold split at hs
  split at hs
  · cases hs
  · rcases List.mem_append.mp hs with h | h
    · rw [List.eq_of_mem_replicate h]; exact Nat.le_succ _
    · rw [List.eq_of_mem_replicate h]; exact Nat.le_refl _

/-! ## The parallel round -/

/-- The empty result. -/
def emptyResult : Result α := ⟨[], Flags.none, 0⟩

omit [Normalize α] in
theorem emptyResult_answers : (emptyResult : Result α).answers = [] := rfl
omit [Normalize α] in
theorem emptyResult_nodes : (emptyResult : Result α).nodes = 0 := rfl
omit [Normalize α] in
theorem emptyResult_flags : (emptyResult : Result α).flags = Flags.none := rfl

/-- Merge two results: answers joined, flags or-ed, nodes added. -/
def Result.merge (a b : Result α) : Result α :=
  ⟨a.answers ++ b.answers,
    ⟨a.flags.narrowingCut || b.flags.narrowingCut, a.flags.budgetCut || b.flags.budgetCut,
      a.flags.undecided || b.flags.undecided⟩,
    a.nodes + b.nodes⟩

/-- Merge results in the order given (the order in which the workers finish): answers joined
once, flags or-ed, nodes added. -/
def mergeAll (r : Result α) (ws : List (Result α)) : Result α :=
  ⟨r.answers ++ ws.flatMap (·.answers),
    ⟨r.flags.narrowingCut || ws.any (·.flags.narrowingCut),
      r.flags.budgetCut || ws.any (·.flags.budgetCut),
      r.flags.undecided || ws.any (·.flags.undecided)⟩,
    r.nodes + natSum (ws.map (·.nodes))⟩

/-- **A completion order**: a way to permute the workers' results, with its proof. -/
structure Schedule where
  order : {β : Type} → List β → List β
  perm : ∀ {β : Type} (l : List β), List.Perm (order l) l

/-- Workers finish in the order they were started. -/
def Schedule.inOrder : Schedule := ⟨fun l => l, fun _ => List.Perm.refl _⟩

/-- Workers finish in the reverse order. -/
def Schedule.reversed : Schedule := ⟨List.reverse, fun _ => List.reverse_perm _⟩

/-- The prefix above depth `k` below `level`, built level by level, with the frontier at
depth `k`. It refuses (`none`) as soon as the prefix would exceed the budget, so a fork depth
beyond the budget's reach costs no more than the budget. -/
def prefixUpTo (t : α) (budget : Nat) :
    Nat → List DecisionMap → List DecisionMap → Option (List DecisionMap × List DecisionMap)
  | 0, acc, level => some (acc, level)
  | _ + 1, acc, [] => some (acc, [])
  | k + 1, acc, D :: level =>
    if acc.length + (D :: level).length ≤ budget then
      prefixUpTo t budget k (acc ++ D :: level) ((D :: level).flatMap (kids t))
    else none

theorem levels_nil {t : α} {j : Nat} (h : levels t j = []) : ∀ i, levels t (j + i) = []
  | 0 => h
  | i + 1 => by
    show (levels t (j + i)).flatMap (kids t) = []
    rw [levels_nil h i]; rfl

theorem flatMap_levels_nil {t : α} {j : Nat} (h : levels t j = []) :
    ∀ k, (List.range' j k).flatMap (levels t) = []
  | 0 => rfl
  | k + 1 => by
    rw [List.range'_succ, List.flatMap_cons, h, List.nil_append]
    exact flatMap_levels_nil (by have := levels_nil h 1; exact this) k

theorem prefixUpTo_some (t : α) (budget : Nat) : ∀ (k j : Nat) (acc pre fr : List DecisionMap),
    prefixUpTo t budget k acc (levels t j) = some (pre, fr) →
      pre = acc ++ (List.range' j k).flatMap (levels t) ∧ fr = levels t (j + k)
  | 0, j, acc, pre, fr, h => by
    simp only [prefixUpTo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, rfl⟩
  | k + 1, j, acc, pre, fr, h => by
    cases hl : levels t j with
    | nil =>
      rw [hl] at h
      simp only [prefixUpTo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rw [flatMap_levels_nil hl, List.append_nil], (levels_nil hl (k + 1)).symm⟩
    | cons D rest =>
    rw [hl] at h
    simp only [prefixUpTo] at h
    split at h
    · rw [← hl] at h
      obtain ⟨h1, h2⟩ := prefixUpTo_some t budget k (j + 1) (acc ++ levels t j) pre fr h
      refine ⟨?_, ?_⟩
      · rw [h1, List.range'_succ, List.flatMap_cons, List.append_assoc]
      · rw [h2, show j + 1 + k = j + (k + 1) by omega]
    · cases h

theorem prefixUpTo_root {t : α} {budget d : Nat} {pre fr : List DecisionMap}
    (h : prefixUpTo t budget d [] [[]] = some (pre, fr)) :
    pre = prefixNodes t d ∧ fr = levels t d := by
  obtain ⟨h1, h2⟩ := prefixUpTo_some t budget d 0 [] pre fr h
  refine ⟨?_, by rw [h2, Nat.zero_add]⟩
  rw [h1, List.nil_append, prefixNodes, List.range_eq_range']

/-- The workers: the nodes of a frontier, each with its share of what is left. -/
def workersOf (fr : List DecisionMap) (rest : Nat) : List (DecisionMap × Nat) :=
  fr.zip (split rest fr.length)

/-- The workers of the round at depth `d`. -/
def workers (t : α) (d budget : Nat) : List (DecisionMap × Nat) :=
  workersOf (levels t d) (budget - (prefixNodes t d).length)

/-- One worker: breadth-first search from its node with its share. -/
def runWorker (t : α) (w : DecisionMap × Nat) : Result α := bfs t w.2 [w.1] [] emptyResult

/-- **The parallel round** at depth `d`. If the budget doesn't cover the prefix, the round is
the sequential one. -/
def parRound (t : α) (d budget : Nat) (sched : Schedule) : Result α :=
  match prefixUpTo t budget d [] [[]] with
  | some (pre, fr) =>
    mergeAll (recordAll t pre emptyResult)
      (sched.order ((workersOf fr (budget - pre.length)).map (runWorker t)))
  | none => bfs t budget [[]] [] emptyResult

/-- The same round with each worker in a task. -/
def parRoundTasks (t : α) (d budget : Nat) (sched : Schedule) : Result α :=
  match prefixUpTo t budget d [] [[]] with
  | some (pre, fr) =>
    mergeAll (recordAll t pre emptyResult)
      (sched.order (((workersOf fr (budget - pre.length)).map fun w =>
        Task.spawn fun _ => runWorker t w).map Task.get))
  | none => bfs t budget [[]] [] emptyResult

/-- **The version with tasks is the model.** -/
theorem parRoundTasks_eq (t : α) (d budget : Nat) (sched : Schedule) :
    parRoundTasks t d budget sched = parRound t d budget sched := by
  unfold parRoundTasks parRound
  split
  · rw [List.map_map]; rfl
  · rfl

/-- One round of parallel search at fuel `n`. -/
def parSearchAt (P : Program α) (n d budget : Nat) (sched : Schedule) : Result α :=
  parRound (P n Supply.root) d budget sched

/-! ## Merging is independent of completion order -/

omit [Normalize α] in
theorem mergeAll_closed (r : Result α) (ws : List (Result α)) :
    (mergeAll r ws).answers = r.answers ++ ws.flatMap (·.answers) ∧
      (mergeAll r ws).flags =
        ⟨r.flags.narrowingCut || ws.any (·.flags.narrowingCut),
          r.flags.budgetCut || ws.any (·.flags.budgetCut),
          r.flags.undecided || ws.any (·.flags.undecided)⟩ ∧
      (mergeAll r ws).nodes = r.nodes + natSum (ws.map (·.nodes)) :=
  ⟨rfl, rfl, rfl⟩

/-- Results equal up to the order of their answers. -/
def Result.Equiv (a b : Result α) : Prop :=
  List.Perm a.answers b.answers ∧ a.flags = b.flags ∧ a.nodes = b.nodes

omit [Normalize α] in
theorem mergeAll_perm (r : Result α) {ws ws' : List (Result α)} (h : List.Perm ws ws') :
    (mergeAll r ws).Equiv (mergeAll r ws') := by
  obtain ⟨ha, hf, hn⟩ := mergeAll_closed r ws
  obtain ⟨ha', hf', hn'⟩ := mergeAll_closed r ws'
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, ha']; exact List.Perm.append_left _ (List.Perm.flatMap_right _ h)
  · rw [hf, hf', Bag.perm_any _ h, Bag.perm_any _ h, Bag.perm_any _ h]
  · rw [hn, hn', natSum_perm (List.Perm.map _ h)]

/-- **The round does not depend on the completion order**: any two schedules give the same
answers up to order, the same flags and the same node count. -/
theorem parSearchAt_schedule (P : Program α) (n d budget : Nat) (s s' : Schedule) :
    (parSearchAt P n d budget s).Equiv (parSearchAt P n d budget s') := by
  unfold parSearchAt parRound
  split
  · exact mergeAll_perm _ (((s.perm _).trans (s'.perm _).symm))
  · exact ⟨List.Perm.refl _, rfl, rfl⟩

/-- The bag of answers is the same for any two completion orders. -/
theorem parSearchAt_bag (P : Program α) (n d budget : Nat) (s s' : Schedule) :
    Bag.ofList (parSearchAt P n d budget s).answers = Bag.ofList (parSearchAt P n d budget s').answers :=
  Bag.ofList_perm (parSearchAt_schedule P n d budget s s').1

/-! ## Agreement with the sequential round -/

theorem any_false_mem {β : Type} {p : β → Bool} :
    ∀ {l : List β}, l.any p = false → ∀ x ∈ l, p x = false
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact any_false_mem h.2 x hx

theorem any_false_of {β : Type} {p : β → Bool} :
    ∀ {l : List β}, (∀ x ∈ l, p x = false) → l.any p = false
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.any_cons, h y List.mem_cons_self,
      any_false_of fun x hx => h x (List.mem_cons_of_mem y hx), Bool.or_false]

/-- A run from the empty result that doesn't stop for budget, in closed form. -/
theorem bfs_closed (t : α) (b : Nat) (front back : List DecisionMap)
    (h : (bfs t b front back emptyResult).flags.budgetCut = false) :
    (∀ E ∈ front ++ back.reverse, Full t b E) ∧
    List.Perm (bfs t b front back emptyResult).answers (valsOf t (visited t b (front ++ back.reverse))) ∧
    (bfs t b front back emptyResult).flags = ⟨cutIn t (visited t b (front ++ back.reverse)), false, false⟩ ∧
    (bfs t b front back emptyResult).nodes = (visited t b (front ++ back.reverse)).length := by
  obtain ⟨hfull, Ds, hperm, heq⟩ := bfs_trace t b front back emptyResult h
  obtain ⟨ha, hf, hn⟩ := recordAll_closed t Ds emptyResult
  rw [emptyResult_answers] at ha
  rw [emptyResult_nodes] at hn
  refine ⟨hfull, ?_, ?_, ?_⟩
  · rw [heq, ha, List.append_nil]
    exact (List.reverse_perm _).trans (List.Perm.filterMap _ hperm)
  · rw [heq, hf]
    show (⟨false || cutIn t Ds, false, false⟩ : Flags) = _
    rw [Bool.false_or]
    unfold cutIn
    rw [Bag.perm_any _ hperm]
  · rw [heq, hn, Nat.zero_add, hperm.length_eq]

theorem Full.add {t : α} {n : Nat} {D : DecisionMap} (h : Full t n D) : ∀ m, Full t (n + m) D
  | 0 => h
  | m + 1 => (Full.add h m).succ

theorem visited_root (t : α) (n : Nat) : visited t n [[]] = subtree t n [] := by
  simp [visited]

/-- **The node lists agree**: the sequential round's subtree is the prefix and the workers'
subtrees, up to order. -/
theorem nodes_agree (t : α) (d budget : Nat) (hseq : Full t budget [])
    (hw : ∀ w ∈ workers t d budget, Full t w.2 w.1) :
    List.Perm (visited t budget [[]])
      (prefixNodes t d ++ (workers t d budget).flatMap fun w => subtree t w.2 w.1) := by
  have hd : Full t (budget + d) [] := hseq.add d
  have e1 : visited t budget [[]] = visited t (budget + d) [[]] := by
    rw [visited_root, visited_root, hseq.eq (budget + d) (Nat.le_add_right _ _)]
  rw [e1]
  refine (visited_levels t [[]] d budget).trans ?_
  have e2 : (List.range d).flatMap (levelsFrom t [[]]) = prefixNodes t d := by
    unfold prefixNodes
    exact flatMap_congr' _ fun j _ => levelsFrom_root t j
  rw [e2, levelsFrom_root]
  refine List.Perm.append_left _ ?_
  have hlen : (levels t d).length ≤
      (split (budget - (prefixNodes t d).length) (levels t d).length).length := by
    rw [split_length]; exact Nat.le_refl _
  have e3 : levels t d = (workers t d budget).map Prod.fst := (List.map_fst_zip hlen).symm
  have e4 : visited t budget (levels t d) =
      (workers t d budget).flatMap fun w => subtree t budget w.1 := by
    unfold visited
    conv => lhs; rw [e3]
    rw [List.flatMap_map]
  rw [e4, flatMap_congr' _ fun w hw' => ?_]
  have hm : w.1 ∈ levels t d := (List.of_mem_zip hw').1
  have hb : Full t budget w.1 := Full.levels hd w.1 hm
  rw [← hb.eq (budget + w.2) (Nat.le_add_right _ _), (hw w hw').eq (budget + w.2) (Nat.le_add_left _ _)]

/-- **Agreement with the sequential round.** When neither the parallel round nor the
sequential round at the same budget stops for budget, their answers are permutations of each
other, and their flags and node counts are equal. -/
theorem parRound_agrees (t : α) (d budget : Nat) (sched : Schedule)
    (hp : (parRound t d budget sched).flags.budgetCut = false)
    (hs : (bfs t budget [[]] [] emptyResult).flags.budgetCut = false) :
    (parRound t d budget sched).Equiv (bfs t budget [[]] [] emptyResult) := by
  unfold parRound at hp ⊢
  cases hpre : prefixUpTo t budget d [] [[]] with
  | none => exact ⟨List.Perm.refl _, rfl, rfl⟩
  | some pf =>
    obtain ⟨pre, fr⟩ := pf
    obtain ⟨rfl, rfl⟩ := prefixUpTo_root hpre
    rw [hpre] at hp
    change (mergeAll (recordAll t (prefixNodes t d) emptyResult)
      (sched.order ((workers t d budget).map (runWorker t)))).flags.budgetCut = false at hp
    change (mergeAll (recordAll t (prefixNodes t d) emptyResult)
      (sched.order ((workers t d budget).map (runWorker t)))).Equiv _
    let ws := workers t d budget
    let rs := sched.order (ws.map (runWorker t))
    obtain ⟨ha, hf, hn⟩ := mergeAll_closed (recordAll t (prefixNodes t d) emptyResult) rs
    obtain ⟨pa, pf, pn⟩ := recordAll_closed t (prefixNodes t d) emptyResult
    -- every worker finished within its share
    have hbc : rs.any (·.flags.budgetCut) = false := by
      have h2 := hp
      rw [hf, pf] at h2
      exact h2
    have hrs : List.Perm rs (ws.map (runWorker t)) := sched.perm _
    have hwbc : ∀ w ∈ ws, (runWorker t w).flags.budgetCut = false := fun w hw =>
      any_false_mem ((Bag.perm_any _ hrs).symm.trans hbc) _ (List.mem_map_of_mem hw)
    have hW := fun w (hw : w ∈ ws) => bfs_closed t w.2 [w.1] [] (hwbc w hw)
    have hsub : ∀ w : DecisionMap × Nat, visited t w.2 ([w.1] ++ ([] : List DecisionMap).reverse) =
        subtree t w.2 w.1 := fun w => by simp [visited]
    obtain ⟨sfull, sa, sf, sn⟩ := bfs_closed t budget [[]] [] hs
    have hperm := nodes_agree t d budget (by simpa [visited] using sfull [] (by simp))
      (fun w hw => by simpa using (hW w hw).1 w.1 (by simp))
    simp only [List.reverse_nil, List.append_nil] at sa sf sn
    refine ⟨?_, ?_, ?_⟩
    · -- answers
      rw [ha, pa, emptyResult_answers, List.append_nil]
      refine List.Perm.trans ?_ sa.symm
      refine List.Perm.trans ?_ (List.Perm.filterMap _ hperm).symm
      show List.Perm _ (valsOf t (prefixNodes t d ++ ws.flatMap fun w => subtree t w.2 w.1))
      rw [valsOf_append, valsOf_flatMap]
      refine List.Perm.append (List.reverse_perm _) ?_
      refine (List.Perm.flatMap_right _ hrs).trans ?_
      rw [List.flatMap_map]
      exact perm_flatMap_congr _ fun w hw => by
        have := (hW w hw).2.1
        rw [hsub] at this
        exact this
    · -- flags
      rw [hf, pf, sf]
      have hnc : rs.any (·.flags.narrowingCut) =
          ws.any fun w => cutIn t (subtree t w.2 w.1) := by
        rw [Bag.perm_any _ hrs, List.any_map]
        exact any_congr' _ fun w hw => by
          have := (hW w hw).2.2.1
          rw [hsub] at this
          show (bfs t w.2 [w.1] [] emptyResult).flags.narrowingCut = _
          rw [this]
      have hund : rs.any (·.flags.undecided) = false :=
        any_false_of fun r hr => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hrs.subset hr)
          have := (hW w hw).2.2.1
          show (bfs t w.2 [w.1] [] emptyResult).flags.undecided = false
          rw [this]
      have hcut : cutIn t (visited t budget [[]]) =
          (cutIn t (prefixNodes t d) || ws.any fun w => cutIn t (subtree t w.2 w.1)) := by
        have h1 : cutIn t (visited t budget [[]]) =
            cutIn t (prefixNodes t d ++ ws.flatMap fun w => subtree t w.2 w.1) :=
          Bag.perm_any _ hperm
        rw [h1, cutIn_append, cutIn_flatMap]
      rw [hnc, hund, hbc, hcut]
      rfl
    · -- nodes
      rw [hn, pn, sn, hperm.length_eq, List.length_append, length_flatMap',
        natSum_perm (List.Perm.map _ hrs), List.map_map]
      have := natSum_congr (f := (·.nodes) ∘ runWorker t)
        (g := fun w => (subtree t w.2 w.1).length) ws fun w hw => by
          have := (hW w hw).2.2.2
          rw [hsub] at this
          exact this
      rw [this, emptyResult_nodes, Nat.zero_add]

/-- **Agreement at the level of `searchAt`.** -/
theorem parSearchAt_agrees (P : Program α) (n d budget : Nat) (sched : Schedule)
    (hp : (parSearchAt P n d budget sched).flags.budgetCut = false)
    (hs : (searchAt P n budget).flags.budgetCut = false) :
    (parSearchAt P n d budget sched).Equiv (searchAt P n budget) := by
  obtain ⟨ha, hf, hn⟩ := parRound_agrees (P n Supply.root) d budget sched hp hs
  exact ⟨ha.trans (List.reverse_perm _).symm, hf, hn⟩

/-- **The same bag, counts included**, as the sequential round, when neither stops for
budget. -/
theorem parSearchAt_bag_eq (P : Program α) (n d budget : Nat) (sched : Schedule)
    (hp : (parSearchAt P n d budget sched).flags.budgetCut = false)
    (hs : (searchAt P n budget).flags.budgetCut = false) :
    Bag.ofList (parSearchAt P n d budget sched).answers = Bag.ofList (searchAt P n budget).answers :=
  Bag.ofList_perm (parSearchAt_agrees P n d budget sched hp hs).1

/-! ## Soundness at every budget -/

/-- Every answer is a node of the tree with that value. -/
def Real (t : α) (r : Result α) : Prop :=
  ∀ x ∈ r.answers, Normalize.probe x.map t = .value x.value

theorem bfs_real (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
    Real t r → Real t (bfs t b front back r) := by
  intro b
  induction b with
  | zero => intro front back r h; cases front <;> cases back <;> exact h
  | succ b ih =>
    have one : ∀ D front back (r : Result α), Real t r →
        Real t (bfs t b front ((visit t D r).1.reverse ++ back) (visit t D r).2) := by
      intro D front back r h
      apply ih
      intro x hx
      rcases visit_answer t D r hx with h' | ⟨h1, h2⟩
      · exact h x h'
      · rw [h1]; exact h2
    intro front back r h
    cases front with
    | cons D front => exact one D front back r h
    | nil =>
      rw [bfs_nil_front]
      cases hb : back.reverse with
      | nil => cases b <;> exact h
      | cons D front =>
        have := one D front [] r h
        simpa only [bfs, List.append_nil] using this

theorem recordAll_real (t : α) (Ds : List DecisionMap) (r : Result α) (h : Real t r) :
    Real t (recordAll t Ds r) := by
  intro x hx
  rw [(recordAll_closed t Ds r).1] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp (List.mem_reverse.mp hx)
    revert hD
    cases hp : Normalize.probe D t <;> intro hD <;> simp only [reduceCtorEq] at hD
    simp only [Option.some.injEq] at hD
    subst hD
    exact hp
  · exact h x hx

/-- **Every answer of a parallel round is a node of the tree with that value**, at every budget
and for every completion order. -/
theorem parRound_sound (t : α) (d budget : Nat) (sched : Schedule) :
    Real t (parRound t d budget sched) := by
  have he : Real t (emptyResult : Result α) := fun _ hx => nomatch hx
  unfold parRound
  split
  · intro x hx
    rw [(mergeAll_closed _ _).1] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact recordAll_real t _ _ he x hx
    · obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ((sched.perm _).subset hw)
      exact bfs_real t _ _ _ _ he x hx
  · exact bfs_real t _ _ _ _ he

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.parSearchAt_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parSearchAt_agrees
/-- info: 'KicsLean.parSearchAt_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parSearchAt_schedule
/-- info: 'KicsLean.parRoundTasks_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms parRoundTasks_eq
/-- info: 'KicsLean.parRound_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parRound_sound
/-- info: 'KicsLean.split_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split_sum
/-- info: 'KicsLean.bfs_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bfs_trace
/-- info: 'KicsLean.parRound' does not depend on any axioms -/
#guard_msgs in #print axioms parRound

end KicsLean
