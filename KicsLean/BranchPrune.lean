import KicsLean.BranchSearch
import KicsLean.Parallel

/-!
# Pruning at guards, with the solver credit threaded (step C3b)

Step C3a's reference search `searchB` checks atoms at the leaves only, and gives every leaf the
whole credit. This module adds `searchP`, which

* carries a credit beside each branch of the frontier (`Branch × Nat`; the branch record is
  unchanged, K4 of doc/TASK-C3a.md);
* divides a node's credit among its children (`split`, larger shares first, as in step C4);
* lets each child with a non-empty log spend at most `slice` of its share on a refutation of its
  exact store (`refute`), and drops a refuted child: a certified closure, so no flag is set (D12:
  an inconclusive check sets nothing either);
* labels each value leaf, as `searchB` does, with the credit left on its branch.

Theorems: the four properties of step C3a for `searchP` (`searchP_sound`, `searchP_covers`,
`searchP_witnessed`, `searchP_exhaustive`); agreement with `bfs` on terms without atom guards
(`searchP_noAtom`, with nothing spent); and the work account (`searchP_spent_le`: the fuel
handed to the solver over a round is at most the round's credit).

The search is an instance of a generic breadth-first engine, `gbfs`, whose laws (an invariant,
a weight bound, coverage and a simulation) are proved once.
-/

namespace KicsLean

open Linear

/-! ## A generic breadth-first engine -/

section Engine

variable {ν ρ : Type} (visit : ν → ρ → List ν × ρ) (cutF : ρ → ρ)

/-- Breadth-first search over a queue `front ++ back.reverse`, as `bfs` and `bbfs` are, for any
node type `ν`, result type `ρ`, visit and budget-cut marker. -/
def gbfs : Nat → List ν → List ν → ρ → ρ
  | 0, [], [], r => r
  | 0, _ :: _, _, r => cutF r
  | 0, [], _ :: _, r => cutF r
  | k + 1, n :: front, back, r => gbfs k front ((visit n r).1.reverse ++ back) (visit n r).2
  | k + 1, [], back, r =>
    match back.reverse with
    | [] => r
    | n :: front => gbfs k front (visit n r).1.reverse (visit n r).2

/-- **An invariant of the engine**: a property of results kept by every visit of a node with `Q`
and by the cut marker, where `Q` holds of the queue and of every child. -/
theorem gbfs_inv (Q : ν → Prop) (P : ρ → Prop)
    (hv : ∀ n r, Q n → P r → P (visit n r).2 ∧ ∀ c ∈ (visit n r).1, Q c)
    (hc : ∀ r, P r → P (cutF r)) :
    ∀ (k : Nat) (F B : List ν) (r : ρ), (∀ n ∈ F ++ B, Q n) → P r →
      P (gbfs visit cutF k F B r) := by
  intro k
  induction k with
  | zero =>
    intro F B r _ hr
    cases F with
    | nil => cases B with
      | nil => exact hr
      | cons _ _ => exact hc r hr
    | cons _ _ => exact hc r hr
  | succ k ih =>
    intro F B r hq hr
    cases F with
    | cons n F =>
      obtain ⟨h1, h2⟩ := hv n r (hq n (by simp)) hr
      refine ih _ _ _ ?_ h1
      intro m hm
      simp only [List.mem_append, List.mem_reverse] at hm
      rcases hm with h | h | h
      · exact hq m (by simp [h])
      · exact h2 m h
      · exact hq m (by simp [h])
    | nil =>
      simp only [gbfs]
      split
      · exact hr
      · rename_i n F hbr
        have hq' : ∀ m ∈ n :: F, Q m := fun m h => hq m (by
          have : m ∈ B.reverse := by rw [hbr]; exact h
          simpa using this)
        obtain ⟨h1, h2⟩ := hv n r (hq' n (by simp)) hr
        refine ih _ _ _ ?_ h1
        intro m hm
        simp only [List.mem_append, List.mem_reverse] at hm
        rcases hm with h | h
        · exact hq' m (by simp [h])
        · exact h2 m h

/-- **A weight bound**: if a visit moves at most the node's weight into the result and its
children, and the cut marker moves nothing, the result's weight at the end is at most its weight
at the start plus the queue's. -/
theorem gbfs_weight (w : ν → Nat) (W : ρ → Nat)
    (hv : ∀ n r, W (visit n r).2 + natSum ((visit n r).1.map w) ≤ W r + w n)
    (hc : ∀ r, W (cutF r) ≤ W r) :
    ∀ (k : Nat) (F B : List ν) (r : ρ),
      W (gbfs visit cutF k F B r) ≤ W r + natSum (F.map w) + natSum (B.map w) := by
  have hrev : ∀ l : List ν, natSum (l.reverse.map w) = natSum (l.map w) := fun l =>
    natSum_perm (by rw [List.map_reverse]; exact List.reverse_perm _)
  intro k
  induction k with
  | zero =>
    intro F B r
    cases F with
    | nil => cases B with
      | nil => simp only [gbfs, List.map_nil, natSum]; omega
      | cons _ _ => have := hc r; simp only [gbfs]; omega
    | cons _ _ => have := hc r; simp only [gbfs]; omega
  | succ k ih =>
    intro F B r
    cases F with
    | cons n F =>
      simp only [gbfs]
      have h1 := ih F ((visit n r).1.reverse ++ B) (visit n r).2
      have h2 := hv n r
      rw [List.map_append, natSum_append, hrev] at h1
      simp only [List.map_cons, natSum]
      omega
    | nil =>
      simp only [gbfs]
      split
      · simp only [List.map_nil, natSum]; omega
      · rename_i n F hbr
        have h1 := ih F (visit n r).1.reverse (visit n r).2
        have h2 := hv n r
        rw [hrev] at h1
        have h3 : natSum (B.map w) = w n + natSum (F.map w) := by
          rw [← hrev B, hbr]; rfl
        simp only [List.map_nil, natSum]
        omega

/-- **Coverage.** Let `M` be a goal and `Bad` a failure mark, both kept by visits and the cut
marker, with the cut marker always `Bad`. If every node with `I` reaches the goal, has a child
with `I`, or marks the result `Bad`, then a search that ends without `Bad` reaches the goal from
any queued node with `I`. -/
theorem gbfs_covers (I : ν → Prop) (M Bad : ρ → Prop)
    (hMv : ∀ n r, M r → M (visit n r).2) (hMc : ∀ r, M r → M (cutF r))
    (hBv : ∀ n r, Bad r → Bad (visit n r).2) (hBc : ∀ r, Bad (cutF r))
    (hstep : ∀ n r, I n → M (visit n r).2 ∨ (∃ c ∈ (visit n r).1, I c) ∨ Bad (visit n r).2) :
    ∀ (k : Nat) (F B : List ν) (r : ρ), ¬ Bad (gbfs visit cutF k F B r) →
      ∀ n ∈ F ++ B, I n → M (gbfs visit cutF k F B r) := by
  have hMg := gbfs_inv visit cutF (fun _ => True) M (fun n r _ h => ⟨hMv n r h, fun _ _ => trivial⟩)
    hMc
  have hBg := gbfs_inv visit cutF (fun _ => True) Bad (fun n r _ h => ⟨hBv n r h, fun _ _ => trivial⟩)
    (fun r _ => hBc r)
  -- one visited node, then the rest of the search
  have hone : ∀ (k : Nat) (n₀ : ν) (rest back : List ν) (r : ρ),
      (∀ (F' B' : List ν) (r' : ρ), ¬ Bad (gbfs visit cutF k F' B' r') →
        ∀ n ∈ F' ++ B', I n → M (gbfs visit cutF k F' B' r')) →
      ¬ Bad (gbfs visit cutF k rest ((visit n₀ r).1.reverse ++ back) (visit n₀ r).2) →
      ∀ n ∈ n₀ :: (rest ++ back), I n →
        M (gbfs visit cutF k rest ((visit n₀ r).1.reverse ++ back) (visit n₀ r).2) := by
    intro k n₀ rest back r ih hbad n hn hI
    rcases List.mem_cons.mp hn with rfl | hn
    · rcases hstep n r hI with hM | ⟨c, hc, hIc⟩ | hB
      · exact hMg k _ _ _ (fun _ _ => trivial) hM
      · exact ih _ _ _ hbad c (by simp [hc]) hIc
      · exact absurd (hBg k _ _ _ (fun _ _ => trivial) hB) hbad
    · refine ih _ _ _ hbad n ?_ hI
      simp only [List.mem_append] at hn ⊢
      rcases hn with h | h
      · exact .inl h
      · exact .inr (by simp [h])
  intro k
  induction k with
  | zero =>
    intro F B r hbad n hn _
    cases F with
    | nil => cases B with
      | nil => cases hn
      | cons _ _ => exact absurd (hBc r) hbad
    | cons _ _ => exact absurd (hBc r) hbad
  | succ k ih =>
    intro F B r hbad n hn hI
    cases F with
    | cons n₀ F => exact hone k n₀ F B r ih hbad n hn hI
    | nil =>
      simp only [List.nil_append] at hn
      simp only [gbfs] at hbad ⊢
      split at hbad
      · rename_i hbr
        have : n ∈ B.reverse := by simpa using hn
        rw [hbr] at this; cases this
      · rename_i n₀ F hbr
        have hn' : n ∈ n₀ :: (F ++ []) := by
          have : n ∈ B.reverse := by simpa using hn
          rw [hbr] at this; simpa using this
        have := hone k n₀ F [] r ih (by simpa using hbad) n hn' hI
        simpa using this

/-- **Simulation.** If visits and the cut marker commute with a map of nodes `f` and of results
`g` on nodes with `Q`, and children keep `Q`, the engines commute too. -/
theorem gbfs_sim {ν' ρ' : Type} (visit' : ν' → ρ' → List ν' × ρ') (cut' : ρ' → ρ')
    (f : ν → ν') (g : ρ → ρ') (Q : ν → Prop)
    (hv : ∀ n r, Q n → visit' (f n) (g r) = ((visit n r).1.map f, g (visit n r).2) ∧
      ∀ c ∈ (visit n r).1, Q c)
    (hc : ∀ r, cut' (g r) = g (cutF r)) :
    ∀ (k : Nat) (F B : List ν) (r : ρ), (∀ n ∈ F ++ B, Q n) →
      gbfs visit' cut' k (F.map f) (B.map f) (g r) = g (gbfs visit cutF k F B r) := by
  intro k
  induction k with
  | zero =>
    intro F B r _
    cases F with
    | nil => cases B with
      | nil => rfl
      | cons _ _ => exact hc r
    | cons _ _ => exact hc r
  | succ k ih =>
    intro F B r hq
    cases F with
    | cons n F =>
      obtain ⟨h1, h2⟩ := hv n r (hq n (by simp))
      simp only [List.map_cons, gbfs, h1]
      rw [← List.map_reverse, ← List.map_append]
      refine ih _ _ _ ?_
      intro m hm
      simp only [List.mem_append, List.mem_reverse] at hm
      rcases hm with h | h | h
      · exact hq m (by simp [h])
      · exact h2 m h
      · exact hq m (by simp [h])
    | nil =>
      simp only [List.map_nil, gbfs, ← List.map_reverse]
      cases hbr : B.reverse with
      | nil => rfl
      | cons n F =>
        have hq' : ∀ m ∈ n :: F, Q m := fun m h => hq m (by
          have : m ∈ B.reverse := by rw [hbr]; exact h
          simpa using this)
        obtain ⟨h1, h2⟩ := hv n r (hq' n (by simp))
        simp only [List.map_cons, h1]
        rw [← List.map_reverse]
        refine ih _ _ _ ?_
        intro m hm
        simp only [List.mem_append, List.mem_reverse] at hm
        rcases hm with h | h
        · exact hq' m (by simp [h])
        · exact h2 m h

end Engine

/-- `bfs` is the engine at `visit` and the budget-cut flag. -/
theorem bfs_eq_gbfs {α : Type} [Normalize α] (u : α) :
    ∀ (k : Nat) (F B : List DecisionMap) (r : Result α),
      bfs u k F B r = gbfs (visit u) (fun r => { r with flags := { r.flags with budgetCut := true } })
        k F B r := by
  intro k
  induction k with
  | zero =>
    intro F B r
    cases F with
    | nil => cases B <;> rfl
    | cons _ _ => rfl
  | succ k ih =>
    intro F B r
    cases F with
    | cons D F => simp only [bfs, gbfs]; exact ih _ _ _
    | nil =>
      simp only [bfs, gbfs]
      cases B.reverse with
      | nil => rfl
      | cons D F => exact ih _ _ _

/-! ## The pruned search -/

/-- The result of a round of `pbfs`: each answer keeps the credit left on its branch. -/
structure PResult (α : Type) where
  /-- Answers and their remaining credit, newest first while the search runs. -/
  answers : List (BAnswer α × Nat)
  flags : Flags
  /-- Refused guard keys, each with its reason (R9 of doc/TASK-B1.md). -/
  refused : List Refusal
  nodes : Nat
  /-- Fuel handed to the solver at guards. -/
  spent : Nat
  /-- Solver calls at guards. -/
  calls : Nat

section Prune

/-- **A fee policy** (C6 of doc/TASK-K1.md): how much of its share `s` a child with a non-empty log
may spend on a refutation. `fee` caps it by the share, so every policy satisfies `spent ≤ credit`
and the theorems of step C3b; they are stated once, for any policy. -/
structure FeePolicy where
  /-- The most a check may take, given the share. -/
  allow : Nat → Nat

/-- **The slice policy** (step C3b, the default): a check may take at most `slice`. -/
@[reducible] def FeePolicy.slice (slice : Nat) : FeePolicy := ⟨fun _ => slice⟩

/-- **The reserve policy** (C6, K1.3): a check may take at most `slice` of what its share holds
above `reserve`, which is kept for the leaf. -/
@[reducible] def FeePolicy.reserve (slice reserve : Nat) : FeePolicy := ⟨fun s => min slice (s - reserve)⟩

/-- A number is the slice policy, so callers that pass a slice are unchanged. -/
instance : Coe Nat FeePolicy := ⟨FeePolicy.slice⟩
instance {n : Nat} : OfNat FeePolicy n := ⟨FeePolicy.slice n⟩

variable (S : TypingCtx) (solver : List Atom → Verdict) (slice : FeePolicy)

/-- **A certified refutation** with fuel `f`: the exact store of the branch's map and the columns
of its canonized log (`Branch.clog`, step S7), with the canonized log's atoms, has every leaf
closed. False for an empty log, for no fuel, and where the exact store is not built. -/
def refute (f : Nat) (b : Branch) : Bool :=
  if b.log.isEmpty then false
  else if f = 0 then false
  else match exactStore S b.map b.clog.cols with
    | none => false
    | some E => (solve solver f (E.atoms ++ b.clog.toAtoms)).all Leaf.isClosed

/-- What a child with share `s` may spend on its refutation: nothing with an empty log, else
what the policy allows, and never more than the share. -/
def fee (b : Branch) (s : Nat) : Nat := if b.log.isEmpty then 0 else min (slice.allow s) s

/-- Children with their shares: each pays its fee for a refutation; a refuted child is dropped, a
kept one carries the rest of its share. Also returns the fuel spent and the calls made. -/
def prune : List Branch → List Nat → List (Branch × Nat) × Nat × Nat
  | b :: bs, s :: ss =>
    let rest := prune bs ss
    let f := fee slice b s
    let cl := if f = 0 then 0 else 1
    if refute S solver f b then (rest.1, rest.2.1 + f, rest.2.2 + cl)
    else ((b, s - f) :: rest.1, rest.2.1 + f, rest.2.2 + cl)
  | _, _ => ([], 0, 0)

variable {α : Type}

/-- Record a node's probe. -/
def precord (n : Branch × Nat) (r : PResult α) (p : BProbe α) : PResult α :=
  let refused := (refusalOf S n.1 p).toList.map (⟨keyOf p, ·⟩) ++ r.refused
  match p with
  | .value v => ⟨(⟨v, n.1⟩, n.2) :: r.answers, r.flags, refused, r.nodes + 1, r.spent, r.calls⟩
  | .cut => ⟨r.answers, { r.flags with narrowingCut := true }, refused, r.nodes + 1, r.spent,
      r.calls⟩
  | _ => ⟨r.answers, r.flags, refused, r.nodes + 1, r.spent, r.calls⟩

/-- Record a node's probe with a decided refusal: `precord` with the refusal given (step S12). -/
def pnote (n : Branch × Nat) (r : PResult α) (p : BProbe α) (x : Option Refusal) : PResult α :=
  let refused := x.toList ++ r.refused
  match p with
  | .value v => ⟨(⟨v, n.1⟩, n.2) :: r.answers, r.flags, refused, r.nodes + 1, r.spent, r.calls⟩
  | .cut => ⟨r.answers, { r.flags with narrowingCut := true }, refused, r.nodes + 1, r.spent,
      r.calls⟩
  | _ => ⟨r.answers, r.flags, refused, r.nodes + 1, r.spent, r.calls⟩

/-- `precord` is `pnote` with the probe's keyed refusal. -/
theorem precord_eq_pnote (n : Branch × Nat) (r : PResult α) (p : BProbe α) :
    precord S n r p = pnote n r p ((refusalOf S n.1 p).map (⟨keyOf p, ·⟩)) := by
  unfold precord pnote
  generalize refusalOf S n.1 p = o
  cases o <;> rfl

/-- **The pruned visit at a decided node** (step S12): the node's credit is split among the decided
children, the children are pruned, and the probe is recorded with the decided refusal. Pruning, the
split of credit and all accounting are here, not in the decision (F2). -/
def pvisitWith (n : Branch × Nat) (r : PResult α) (p : BProbe α) (d : List Branch × Option Refusal) :
    List (Branch × Nat) × PResult α :=
  let q := prune S solver slice d.1 (split n.2 d.1.length)
  let r' := pnote n r p d.2
  (q.1, ⟨r'.answers, r'.flags, r'.refused, r'.nodes, r'.spent + q.2.1, r'.calls + q.2.2⟩)

/-- Mark a budget cut. -/
def pcut (r : PResult α) : PResult α := { r with flags := { r.flags with budgetCut := true } }

variable [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β]

/-- **Visit one node** (on the shared decision since step S12): the probe is decided once by
`bdecide`, the same function the reference visit `bvisit` calls, so at a post `preparePost` is
evaluated once; its credit is split among the decided children, and the children are pruned. As a
whole pair it is the visit before step S12 (`pvisit_eq`, H1). Nothing here is a claim about what the
compiler shares or how often anything is evaluated (F5). -/
def pvisit (t : α) (n : Branch × Nat) (r : PResult α) : List (Branch × Nat) × PResult α :=
  let p := BranchProbe.bprobe n.1 t
  pvisitWith S solver slice n r p (bdecide S n.1 p)

/-- The pruned visit before step S12, kept as a reference until H1 is proved (F3). -/
def pvisitRef (t : α) (n : Branch × Nat) (r : PResult α) : List (Branch × Nat) × PResult α :=
  let p := BranchProbe.bprobe n.1 t
  let kids := bchildren S n.1 p
  let q := prune S solver slice kids (split n.2 kids.length)
  let r' := precord S n r p
  (q.1, ⟨r'.answers, r'.flags, r'.refused, r'.nodes, r'.spent + q.2.1, r'.calls + q.2.2⟩)

/-- **H1** (step S12). The pruned visit on the shared decision is the visit before step S12, as a
whole pair: the kept children with their shares, and the result with its answers, flags, refusals
(in order, with reasons), node count, spent fuel and calls. -/
theorem pvisit_eq_ref (t : α) (n : Branch × Nat) (r : PResult α) :
    pvisit S solver slice t n r = pvisitRef S solver slice t n r := by
  simp only [pvisit, pvisitWith, pvisitRef, bdecide_eq, precord_eq_pnote]

/-- **H1, unfolded**: the pruned visit is the body of the visit before step S12. Proofs that used to
see through `pvisit` by unfolding rewrite with this first. -/
theorem pvisit_eq (t : α) (n : Branch × Nat) (r : PResult α) :
    pvisit S solver slice t n r =
      let p := BranchProbe.bprobe n.1 t
      let kids := bchildren S n.1 p
      let q := prune S solver slice kids (split n.2 kids.length)
      let r' := precord S n r p
      (q.1, ⟨r'.answers, r'.flags, r'.refused, r'.nodes, r'.spent + q.2.1, r'.calls + q.2.2⟩) :=
  pvisit_eq_ref S solver slice t n r

/-- **The pruned search**: the engine from the root with the whole credit. -/
def pbfs (t : α) (credit budget : Nat) : PResult α :=
  gbfs (pvisit S solver slice t) pcut budget [(Branch.root, credit)] [] ⟨[], Flags.none, [], 0, 0, 0⟩

end Prune

/-- The result of a pruned round with the leaf check. -/
structure PSearchResult (α : Type) where
  candidates : List (Candidate α)
  flags : Flags
  refused : List Refusal
  nodes : Nat
  /-- Fuel handed to the solver, at guards and at leaves. -/
  spent : Nat
  /-- Solver calls, at guards and at leaves. -/
  calls : Nat

/-- Exhaustive: no flag and nothing refused. -/
def PSearchResult.exhaustive {α : Type} (r : PSearchResult α) : Bool :=
  r.flags.exhaustive && r.refused.isEmpty

/-- The leaf fuel of an answer: its remaining credit, if its log is not empty. -/
def leafFuel {α : Type} (x : BAnswer α × Nat) : Nat := if x.1.branch.log.isEmpty then 0 else x.2

/-- One leaf call for an answer with a non-empty log. -/
def leafCall {α : Type} (x : BAnswer α × Nat) : Nat := if x.1.branch.log.isEmpty then 0 else 1

section Round

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β]

/-- **One pruned round with the leaf check** (step C3b). `credit` is the round's solver credit,
`slice` the most a guard check may take of a branch's share. -/
def searchP (S : TypingCtx) (solver : List Atom → Verdict) (credit : Nat) (slice : FeePolicy) (t : α)
    (budget : Nat := defaultBudget) : PSearchResult α :=
  let r := pbfs S solver slice t credit budget
  let cs := r.answers.reverse.filterMap fun x =>
    (leafLabel S solver x.2 x.1.branch).map (⟨x.1, ·⟩)
  ⟨cs, { r.flags with undecided := r.flags.undecided || cs.any (·.label.isUnresolved) },
    r.refused, r.nodes, r.spent + natSum (r.answers.map leafFuel),
    r.calls + natSum (r.answers.map leafCall)⟩

end Round

/-! ## Laws of pruning -/

section PruneLaws

variable (S : TypingCtx) (solver : List Atom → Verdict) (slice : FeePolicy)

theorem fee_le (b : Branch) (s : Nat) : fee slice b s ≤ s := by
  unfold fee; split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-- **A refutation is sound** (from `closed_no_truth`): a refuted branch has no valuation that
satisfies its map and makes its log true. -/
theorem refute_sound {f : Nat} {b : Branch} (h : refute S solver f b = true) (hV : b.Valid S)
    {σ : Valuation} (hσ : Coherent σ) (hD : σ ⊨ b.map) : ¬ b.log.AllTrue σ := by
  rw [← hV.allTrue_clog hσ hD]
  unfold refute at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i E hE
        exact closed_no_truth solver f hE h hσ hD

/-- Kept children are children. -/
theorem prune_sub : ∀ (kids : List Branch) (ss : List Nat),
    ∀ n ∈ (prune S solver slice kids ss).1, n.1 ∈ kids
  | [], _, n, h => by simp [prune] at h
  | _ :: _, [], n, h => by simp [prune] at h
  | b :: bs, s :: ss, n, h => by
    simp only [prune] at h
    split at h
    · exact List.mem_cons_of_mem _ (prune_sub bs ss n h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (prune_sub bs ss n h)

/-- A child that no fuel refutes is kept, with some share. -/
theorem prune_keep : ∀ (kids : List Branch) (ss : List Nat), kids.length ≤ ss.length →
    ∀ b ∈ kids, (∀ f, refute S solver f b = false) → ∃ c, (b, c) ∈ (prune S solver slice kids ss).1
  | [], _, _, b, h, _ => by cases h
  | _ :: _, [], hl, _, _, _ => absurd hl (Nat.not_succ_le_zero _)
  | b₀ :: bs, s :: ss, hl, b, hb, hr => by
    simp only [prune]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [if_neg (by rw [hr]; exact Bool.false_ne_true)]
      exact ⟨_, List.mem_cons_self ..⟩
    · obtain ⟨c, hc⟩ := prune_keep bs ss (Nat.le_of_succ_le_succ hl) b hb hr
      split
      · exact ⟨c, hc⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc⟩

/-- Pruning spends and passes on at most the shares. -/
theorem prune_weight : ∀ (kids : List Branch) (ss : List Nat),
    natSum ((prune S solver slice kids ss).1.map Prod.snd) + (prune S solver slice kids ss).2.1 ≤
      natSum ss
  | [], ss => by simp [prune, natSum]
  | _ :: _, [] => by simp [prune, natSum]
  | b :: bs, s :: ss => by
    have ih := prune_weight bs ss
    have hf := fee_le slice b s
    simp only [prune]
    split
    · simp only [natSum]; omega
    · simp only [List.map_cons, natSum]; omega

/-- With empty logs nothing is refuted or spent, and every child is kept. -/
theorem prune_empty : ∀ (kids : List Branch) (ss : List Nat), (∀ b ∈ kids, b.log = []) →
    kids.length ≤ ss.length →
    (prune S solver slice kids ss).1.map Prod.fst = kids ∧ (prune S solver slice kids ss).2.1 = 0 ∧
      (prune S solver slice kids ss).2.2 = 0
  | [], _, _, _ => by simp [prune]
  | _ :: _, [], _, hl => absurd hl (Nat.not_succ_le_zero _)
  | b :: bs, s :: ss, he, hl => by
    have ih := prune_empty bs ss (fun b h => he b (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ hl)
    have hb : b.log = [] := he b (List.mem_cons_self ..)
    have hfee : fee slice b s = 0 := by simp [fee, hb]
    have href : refute S solver 0 b = false := by simp [refute, hb]
    simp only [prune, hfee, href, Bool.false_eq_true, if_false, if_true, List.map_cons]
    exact ⟨by rw [ih.1], by rw [ih.2.1], by rw [ih.2.2]⟩

theorem natSum_split_le (c k : Nat) : natSum (split c k) ≤ c := by
  by_cases hk : k = 0
  · simp [split, hk, natSum]
  · rw [split_sum c k hk]; exact Nat.le_refl _

end PruneLaws

/-! ## Laws of a visit -/

section VisitLaws

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict) (slice : FeePolicy)
  (t : α)

theorem pvisit_kids (n : Branch × Nat) (r : PResult α) :
    ∀ c ∈ (pvisit S solver slice t n r).1, c.1 ∈ bchildren S n.1 (BranchProbe.bprobe n.1 t) :=
  fun c hc => prune_sub S solver slice _ _ c (by rw [pvisit_eq] at hc; exact hc)

omit [NonDet α] [Normalize α] in
theorem precord_answers (n : Branch × Nat) (r : PResult α) (p : BProbe α) {x : BAnswer α × Nat}
    (h : x ∈ (precord S n r p).answers) :
    x ∈ r.answers ∨ (x.1.branch = n.1 ∧ x.2 = n.2 ∧ p = .value x.1.value) := by
  cases p <;> simp only [precord, List.mem_cons] at h
  case value v =>
    rcases h with rfl | h
    · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl h
  all_goals exact .inl h

theorem pvisit_answers (n : Branch × Nat) (r : PResult α) {x : BAnswer α × Nat}
    (h : x ∈ (pvisit S solver slice t n r).2.answers) :
    x ∈ r.answers ∨ (x.1.branch = n.1 ∧ x.2 = n.2 ∧
      BranchProbe.bprobe n.1 t = .value x.1.value) :=
  precord_answers S n r _ (by rw [pvisit_eq] at h; exact h)

theorem pvisit_answers_mono (n : Branch × Nat) (r : PResult α) {x : BAnswer α × Nat}
    (h : x ∈ r.answers) : x ∈ (pvisit S solver slice t n r).2.answers := by
  rw [pvisit_eq]
  show x ∈ (precord S n r _).answers
  cases BranchProbe.bprobe n.1 t <;> simp [precord, h]

theorem pvisit_refused_mono (n : Branch × Nat) (r : PResult α) {g : Refusal}
    (h : g ∈ r.refused) : g ∈ (pvisit S solver slice t n r).2.refused := by
  rw [pvisit_eq]
  show g ∈ (precord S n r _).refused
  cases BranchProbe.bprobe n.1 t <;> simp [precord, h]

/-- **Q4 of doc/TASK-B1.md, pruned**: a new entry of `refused` is the node's key with the reason
`refusalOf` decided for its probe. -/
theorem pvisit_refused_reason (n : Branch × Nat) (r : PResult α) {x : Refusal}
    (h : x ∈ (pvisit S solver slice t n r).2.refused) :
    x ∈ r.refused ∨ (x.key = keyOf (BranchProbe.bprobe n.1 t) ∧
      refusalOf S n.1 (BranchProbe.bprobe n.1 t) = some x.reason) := by
  have key : ∀ p : BProbe α, (precord S n r p).refused =
      (refusalOf S n.1 p).toList.map (⟨keyOf p, ·⟩) ++ r.refused := by
    intro p; cases p <;> rfl
  have : x ∈ (refusalOf S n.1 (BranchProbe.bprobe n.1 t)).toList.map
      (⟨keyOf (BranchProbe.bprobe n.1 t), ·⟩) ++ r.refused := by
    rw [pvisit_eq] at h
    change x ∈ (precord S n r _).refused at h
    rwa [key] at h
  rcases List.mem_append.mp this with h | h
  · right
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, by simpa using hw⟩
  · exact .inl h

theorem pvisit_budgetCut (n : Branch × Nat) (r : PResult α) :
    (pvisit S solver slice t n r).2.flags.budgetCut = r.flags.budgetCut := by
  rw [pvisit_eq]
  show (precord S n r _).flags.budgetCut = _
  cases BranchProbe.bprobe n.1 t <;> rfl

theorem pvisit_refused (n : Branch × Nat) (r : PResult α)
    (h : refusedP S n.1 (BranchProbe.bprobe n.1 t) = true) :
    (pvisit S solver slice t n r).2.refused ≠ [] := by
  rw [pvisit_eq]
  show (precord S n r _).refused ≠ []
  rw [← refusalOf_isSome] at h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  cases hp : BranchProbe.bprobe n.1 t <;> rw [hp] at hw <;> simp [precord, hw]

/-- The credit account of one visit. -/
theorem pvisit_weight (n : Branch × Nat) (r : PResult α) :
    (pvisit S solver slice t n r).2.spent +
        natSum ((pvisit S solver slice t n r).2.answers.map Prod.snd) +
      natSum ((pvisit S solver slice t n r).1.map Prod.snd) ≤
      r.spent + natSum (r.answers.map Prod.snd) + n.2 := by
  have hw := prune_weight S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
    (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
  have hs := natSum_split_le n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length
  simp only [pvisit_eq]
  generalize hq : prune S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
    (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length) = q at hw
  cases hp : BranchProbe.bprobe n.1 t with
  | value v =>
    rw [hp] at hq
    simp only [bchildren, List.length_nil, prune] at hq
    subst hq
    simp only [precord, List.map_cons, natSum, List.map_nil]
    omega
  | _ =>
    simp only [precord]
    omega

end VisitLaws

/-! ## P1–P4: the properties of step C3a for the pruned search -/

section Theorems

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx} {solver : List Atom → Verdict}
  {credit : Nat} {slice : FeePolicy}

/-- Every answer of a pruned round of a good, typed term has a valid branch and is the value of
its branch's probe. -/
theorem pbfs_valid {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (budget : Nat) :
    ∀ x ∈ (pbfs S solver slice t credit budget).answers,
      x.1.branch.Valid S ∧ BranchProbe.bprobe x.1.branch t = .value x.1.value := by
  refine gbfs_inv (pvisit S solver slice t) pcut (fun n : Branch × Nat => n.1.Valid S)
    (fun r : PResult α => ∀ x ∈ r.answers, x.1.branch.Valid S ∧ BranchProbe.bprobe x.1.branch t =
      .value x.1.value) ?_ (fun r h => h) budget _ _ _ ?_ (fun _ h => by cases h)
  · intro n r hn hr
    refine ⟨fun x hx => ?_, fun c hc => bchildren_valid hG ht hn c.1
      (pvisit_kids S solver slice t n r c hc)⟩
    rcases pvisit_answers S solver slice t n r hx with h | ⟨h1, _, h3⟩
    · exact hr x h
    · rw [h1]; exact ⟨hn, h3⟩
  · intro n hn; simp at hn; rw [hn]; exact Branch.valid_root S

theorem mem_searchP {t : α} {budget : Nat} {c : Candidate α}
    (hc : c ∈ (searchP S solver credit slice t budget).candidates) :
    ∃ k, (c.answer, k) ∈ (pbfs S solver slice t credit budget).answers ∧
      leafLabel S solver k c.answer.branch = some c.label := by
  simp only [searchP, List.mem_filterMap, List.mem_reverse] at hc
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hxc
  exact ⟨x.2, hx, hl⟩

/-- **P1, soundness of instances** (S1 for `searchP`). -/
theorem searchP_sound {t : α} (budget : Nat) (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    {c : Candidate α} (hc : c ∈ (searchP S solver credit slice t budget).candidates)
    {σ : Valuation} {v : β} (hH : c.answer.branch.Holds S σ) (hI : Instance σ c.answer.value v) :
    BranchTerm.semA σ t = .value v := by
  obtain ⟨k, hx, _⟩ := mem_searchP hc
  obtain ⟨hV, hp⟩ := pbfs_valid hG ht budget _ hx
  exact branch_sound hG hV hp hH hI

/-- **P2, coverage of candidates** (S2 for `searchP`). Pruning drops only refuted children, and
a refuted child holds under no valuation, so the child that a valuation follows is kept. -/
theorem searchP_covers {t : α} (budget : Nat) (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    (hcut : (searchP S solver credit slice t budget).flags.budgetCut = false)
    (href : (searchP S solver credit slice t budget).refused = [])
    {σ : Valuation} {v : β} (hσ : Coherent σ) (hs : WellTypedValuation S σ)
    (hv : BranchTerm.semA σ t = .value v) :
    ∃ c ∈ (searchP S solver credit slice t budget).candidates, c.answer.branch.Holds S σ ∧
      Instance σ c.answer.value v := by
  let I : Branch × Nat → Prop := fun n => n.1.Valid S ∧ n.1.Holds S σ
  let M : PResult α → Prop := fun r => ∃ x ∈ r.answers, I (x.1.branch, x.2) ∧
    BranchProbe.bprobe x.1.branch t = .value x.1.value
  let Bad : PResult α → Prop := fun r => r.flags.budgetCut = true ∨ r.refused ≠ []
  have hstep := covers_step (S := S) hG ht hv
  have hcov := gbfs_covers (pvisit S solver slice t) pcut I M Bad
    (fun n r ⟨x, hx, h⟩ => ⟨x, pvisit_answers_mono S solver slice t n r hx, h⟩)
    (fun r h => h)
    (fun n r h => by
      rcases h with h | h
      · exact .inl (by rw [pvisit_budgetCut]; exact h)
      · refine .inr fun he => ?_
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ h
        have := pvisit_refused_mono S solver slice t n r hg
        rw [he] at this; cases this)
    (fun r => .inl rfl)
    (fun n r hn => by
      rcases hstep n.1 hn with ⟨a, ha⟩ | ⟨b', hb', hI'⟩ | hr
      · refine .inl ⟨(⟨a, n.1⟩, n.2), ?_, hn, ha⟩
        rw [pvisit_eq]
        show _ ∈ (precord S n r _).answers
        rw [ha]; simp [precord]
      · refine .inr (.inl ?_)
        have hkeep : ∀ f, refute S solver f b' = false := fun f => by
          cases h : refute S solver f b'
          · rfl
          · exact absurd hI'.2.atoms (refute_sound S solver h hI'.1 hI'.2.coherent hI'.2.sat)
        obtain ⟨c, hc⟩ := prune_keep S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
          (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
          (by rw [split_length]; exact Nat.le_refl _) b' hb' hkeep
        exact ⟨(b', c), by rw [pvisit_eq]; exact hc, hI'⟩
      · exact .inr (.inr (.inr (pvisit_refused S solver slice t n r hr))))
  have hnb : ¬ Bad (pbfs S solver slice t credit budget) := by
    rintro (h | h)
    · have : (searchP S solver credit slice t budget).flags.budgetCut = true := h
      rw [hcut] at this; cases this
    · exact h href
  obtain ⟨x, hx, ⟨hV, hH⟩, hpx⟩ := hcov budget _ _ _ hnb (Branch.root, credit) (by simp)
    ⟨Branch.valid_root S, hσ, hs, (fun _ h => by cases h), AtomLog.true_nil σ⟩
  obtain ⟨l, hl⟩ := leafLabel_some (S := S) (solver := solver) (credit := x.2) hV hH.coherent hH.sat
    hH.atoms
  refine ⟨⟨x.1, l⟩, ?_, hH, branch_instance hG hV hpx hH hv⟩
  simp only [searchP, List.mem_filterMap, List.mem_reverse]
  exact ⟨x, hx, by simp [hl]⟩

/-- **P3, presence** (S3 for `searchP`). -/
theorem searchP_witnessed {t : α} (budget : Nat) (hG : Simulates.Good [] t)
    (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchP S solver credit slice t budget).candidates) {m : List Int}
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v := by
  obtain ⟨k, hx, hlab⟩ := mem_searchP hc
  obtain ⟨hV, hp⟩ := pbfs_valid hG ht budget _ hx
  exact branch_witnessed ht hV hp hlab hl

/-- **P4** (S4 for `searchP`): an exhaustive round has only witnessed candidates. -/
theorem searchP_exhaustive {t : α} {budget : Nat}
    (h : (searchP S solver credit slice t budget).exhaustive = true) :
    ∀ c ∈ (searchP S solver credit slice t budget).candidates, ∃ m, c.label = .witnessed m := by
  intro c hc
  simp only [PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true',
    searchP, Bool.or_eq_false_iff] at h
  have hany := h.1.2.2
  cases hl : c.label with
  | witnessed m => exact ⟨m, rfl⟩
  | unresolved =>
    exfalso
    have : (searchP S solver credit slice t budget).candidates.any (·.label.isUnresolved) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hl, BLabel.isUnresolved]⟩
    simp only [searchP] at this
    rw [this] at hany; cases hany

/-- **The work account.** The fuel a pruned round hands to the solver, at guards and at leaves,
is at most the round's credit. -/
theorem searchP_spent_le (t : α) (budget : Nat) :
    (searchP S solver credit slice t budget).spent ≤ credit := by
  have hw := gbfs_weight (pvisit S solver slice t) pcut Prod.snd
    (fun r : PResult α => r.spent + natSum (r.answers.map Prod.snd))
    (fun n r => pvisit_weight S solver slice t n r) (fun r => Nat.le_refl _) budget
    [(Branch.root, credit)] [] ⟨[], Flags.none, [], 0, 0, 0⟩
  simp only [List.map_nil, natSum, List.map_cons] at hw
  have hleaf : ∀ l : List (BAnswer α × Nat), natSum (l.map leafFuel) ≤ natSum (l.map Prod.snd) := by
    intro l; induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [List.map_cons, natSum, leafFuel]
      split <;> omega
  have := hleaf (pbfs S solver slice t credit budget).answers
  show (pbfs S solver slice t credit budget).spent +
    natSum ((pbfs S solver slice t credit budget).answers.map leafFuel) ≤ credit
  unfold pbfs at this ⊢
  omega

end Theorems

/-! ## PA1: agreement with `bfs` without atom guards -/

section Agreement

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict) (slice : FeePolicy)

/-- A pruned result as a binding-only result. -/
def forgetP (r : PResult α) : Result α :=
  ⟨r.answers.map fun x => ⟨x.1.value, x.1.branch.map⟩, r.flags, r.nodes⟩

/-- One visit of a node with an empty log, on a term without atom guards: the binding-only visit,
with nothing refused, spent or called, and children with empty logs. -/
theorem pvisit_noAtom {t : α} (hN : BranchTerm.NoAtom t) (n : Branch × Nat) (r : PResult α)
    (hn : n.1.log = []) :
    visit t n.1.map (forgetP r) =
        ((pvisit S solver slice t n r).1.map (·.1.map), forgetP (pvisit S solver slice t n r).2) ∧
      (∀ c ∈ (pvisit S solver slice t n r).1, c.1.log = []) ∧
      (pvisit S solver slice t n r).2.refused = r.refused ∧
      (pvisit S solver slice t n r).2.spent = r.spent ∧
      (pvisit S solver slice t n r).2.calls = r.calls ∧
      (∀ x ∈ (pvisit S solver slice t n r).2.answers, x ∈ r.answers ∨ x.1.branch.log = []) := by
  have hp := BranchTerm.noAtom_bprobe n.1 hN
  have hkl : ∀ b ∈ bchildren S n.1 (BranchProbe.bprobe n.1 t), b.log = [] := by
    intro b hb
    rw [hp] at hb
    cases hq : Normalize.probe n.1.map t <;> rw [hq] at hb <;>
      simp only [BProbe.lift, bchildren, List.mem_map, List.mem_singleton, List.not_mem_nil] at hb
    · obtain ⟨_, _, rfl⟩ := hb; exact hn
    · subst hb; exact hn
  obtain ⟨h1, h2, h3⟩ := prune_empty S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
    (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length) hkl
    (by rw [split_length]; exact Nat.le_refl _)
  have hfst : (pvisit S solver slice t n r).1.map (·.1.map) =
      (bchildren S n.1 (BranchProbe.bprobe n.1 t)).map Branch.map := by
    rw [pvisit_eq]
    show (prune S solver slice _ _).1.map (·.1.map) = _
    calc _ = ((prune S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
            (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)).1.map Prod.fst).map
              Branch.map := by rw [List.map_map]; rfl
      _ = _ := by rw [h1]
  refine ⟨?_, fun c hc => hkl c.1 (pvisit_kids S solver slice t n r c hc), ?_, ?_, ?_, ?_⟩
  · rw [hfst]
    simp only [visit, pvisit_eq, hp]
    cases hq : Normalize.probe n.1.map t <;>
      simp [BProbe.lift, bchildren, children, precord, record, forgetP, List.map_map,
        Function.comp_def]
  · rw [pvisit_eq]
    show (precord S n r _).refused = _
    rw [hp]; cases Normalize.probe n.1.map t <;> simp [precord, refusalOf, BProbe.lift]
  · rw [pvisit_eq]
    show (precord S n r _).spent + _ = _
    rw [h2]; cases BranchProbe.bprobe n.1 t <;> rfl
  · rw [pvisit_eq]
    show (precord S n r _).calls + _ = _
    rw [h3]; cases BranchProbe.bprobe n.1 t <;> rfl
  · intro x hx
    rcases pvisit_answers S solver slice t n r hx with h | ⟨h, _, _⟩
    · exact .inl h
    · exact .inr (by rw [h]; exact hn)

/-- **PA1.** On a term without atom guards, the pruned round is `bfs` at the same budget: the
same answers in the same order (each with an empty log, witnessed), the same flags, nothing
refused, and no solver work at all. -/
theorem searchP_noAtom {t : α} (hN : BranchTerm.NoAtom t) (credit budget : Nat) :
    let r := bfs t budget [[]] [] ⟨[], Flags.none, 0⟩
    (searchP S solver credit slice t budget).candidates.map
        (fun c => (c.answer.value, c.answer.branch.map)) =
      r.answers.reverse.map (fun x => (x.value, x.map)) ∧
    (∀ c ∈ (searchP S solver credit slice t budget).candidates,
      c.label = .witnessed [] ∧ c.answer.branch.log = []) ∧
    (searchP S solver credit slice t budget).flags = r.flags ∧
    (searchP S solver credit slice t budget).refused = [] ∧
    (searchP S solver credit slice t budget).spent = 0 ∧
    (searchP S solver credit slice t budget).calls = 0 := by
  intro r
  have hsim := gbfs_sim (pvisit S solver slice t) pcut (visit t)
    (fun r => { r with flags := { r.flags with budgetCut := true } }) (·.1.map) forgetP
    (fun n => n.1.log = [])
    (fun n r hn => ⟨(pvisit_noAtom S solver slice hN n r hn).1,
      (pvisit_noAtom S solver slice hN n r hn).2.1⟩) (fun r => rfl) budget
    [(Branch.root, credit)] [] ⟨[], Flags.none, [], 0, 0, 0⟩ (fun n hn => by rw [List.append_nil, List.mem_singleton] at hn; subst hn; rfl)
  have hr : forgetP (pbfs S solver slice t credit budget) = r := by
    rw [show r = bfs t budget [[]] [] ⟨[], Flags.none, 0⟩ from rfl, bfs_eq_gbfs]
    exact hsim.symm
  have hinv := gbfs_inv (pvisit S solver slice t) pcut (fun n : Branch × Nat => n.1.log = [])
    (fun r : PResult α => r.refused = [] ∧ r.spent = 0 ∧ r.calls = 0 ∧
      ∀ x ∈ r.answers, x.1.branch.log = [])
    (fun n r hn ⟨hr1, hr2, hr3, hr4⟩ => by
      obtain ⟨_, hk, h3, h4, h5, h6⟩ := pvisit_noAtom S solver slice hN n r hn
      refine ⟨⟨by rw [h3, hr1], by rw [h4, hr2], by rw [h5, hr3], fun x hx => ?_⟩, hk⟩
      rcases h6 x hx with h | h
      · exact hr4 x h
      · exact h)
    (fun r h => h) budget [(Branch.root, credit)] [] ⟨[], Flags.none, [], 0, 0, 0⟩
    (fun n hn => by rw [List.append_nil, List.mem_singleton] at hn; subst hn; rfl) ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  obtain ⟨hR, hS, hC, hL⟩ := hinv
  have hR : (pbfs S solver slice t credit budget).refused = [] := hR
  have hS : (pbfs S solver slice t credit budget).spent = 0 := hS
  have hC : (pbfs S solver slice t credit budget).calls = 0 := hC
  have hL : ∀ x ∈ (pbfs S solver slice t credit budget).answers, x.1.branch.log = [] := hL
  have hcands : (searchP S solver credit slice t budget).candidates =
      (pbfs S solver slice t credit budget).answers.reverse.map
        (fun x => (⟨x.1, .witnessed []⟩ : Candidate α)) := by
    show List.filterMap _ _ = _
    have : ∀ l : List (BAnswer α × Nat), (∀ x ∈ l, x.1.branch.log = []) →
        l.filterMap (fun x => (leafLabel S solver x.2 x.1.branch).map (⟨x.1, ·⟩)) =
          l.map (fun x => (⟨x.1, .witnessed []⟩ : Candidate α)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.filterMap_cons, List.map_cons,
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        rw [leafLabel, if_pos (by rw [hl x (List.mem_cons_self ..)]; rfl)]; rfl
    exact this _ (fun x hx => hL x (List.mem_reverse.mp hx))
  have hfuel : ∀ l : List (BAnswer α × Nat), (∀ x ∈ l, x.1.branch.log = []) →
      natSum (l.map leafFuel) = 0 ∧ natSum (l.map leafCall) = 0 := by
    intro l hl
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons x l ih =>
      have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      have h0 : leafFuel x = 0 := by unfold leafFuel; rw [hl x (List.mem_cons_self ..)]; rfl
      have h1 : leafCall x = 0 := by unfold leafCall; rw [hl x (List.mem_cons_self ..)]; rfl
      simp only [List.map_cons, natSum, h0, h1, this.1, this.2]
      exact ⟨trivial, trivial⟩
  obtain ⟨hf1, hf2⟩ := hfuel _ hL
  have hany : (searchP S solver credit slice t budget).candidates.any (·.label.isUnresolved) =
      false := by
    rw [hcands]
    generalize (pbfs S solver slice t credit budget).answers.reverse = l
    induction l with
    | nil => rfl
    | cons x l ih => exact ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcands, ← hr]
    simp only [forgetP, List.map_reverse, List.map_map]; rfl
  · intro c hc
    rw [hcands] at hc
    simp only [List.mem_map, List.mem_reverse] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨rfl, hL x hx⟩
  · simp only [searchP] at hany ⊢
    rw [hany, ← hr]
    simp only [forgetP, Bool.or_false]
  · exact hR
  · show (pbfs S solver slice t credit budget).spent + _ = 0
    rw [hS, hf1]
  · show (pbfs S solver slice t credit budget).calls + _ = 0
    rw [hC, hf2]

end Agreement

/-! ## A zero slice: no checks at guards -/

theorem prune_slice_zero (S : TypingCtx) (solver : List Atom → Verdict) :
    ∀ (kids : List Branch) (ss : List Nat),
      (prune S solver 0 kids ss).2.1 = 0 ∧ (prune S solver 0 kids ss).2.2 = 0
  | [], _ => ⟨rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl⟩
  | b :: bs, s :: ss => by
    have ih := prune_slice_zero S solver bs ss
    have hf : fee 0 b s = 0 := by
      unfold fee; split
      · rfl
      · exact Nat.zero_min s
    simp only [prune, hf]
    split <;> simp [ih.1, ih.2]

/-- With a zero slice no guard is checked: the round's solver work is its leaf checks only. -/
theorem searchP_slice_zero {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict)
    (credit : Nat) (t : α) (budget : Nat) :
    (searchP S solver credit 0 t budget).spent =
        natSum ((pbfs S solver 0 t credit budget).answers.map leafFuel) ∧
      (searchP S solver credit 0 t budget).calls =
        natSum ((pbfs S solver 0 t credit budget).answers.map leafCall) := by
  have h := gbfs_inv (pvisit S solver 0 t) pcut (fun _ => True)
    (fun r : PResult α => r.spent = 0 ∧ r.calls = 0)
    (fun n r _ ⟨h1, h2⟩ => by
      have hz := prune_slice_zero S solver (bchildren S n.1 (BranchProbe.bprobe n.1 t))
        (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rw [pvisit_eq]
        show (precord S n r _).spent + _ = 0
        rw [hz.1]; cases BranchProbe.bprobe n.1 t <;> exact h1
      · rw [pvisit_eq]
        show (precord S n r _).calls + _ = 0
        rw [hz.2]; cases BranchProbe.bprobe n.1 t <;> exact h2)
    (fun r h => h) budget [(Branch.root, credit)] [] ⟨[], Flags.none, [], 0, 0, 0⟩
    (fun _ _ => trivial) ⟨rfl, rfl⟩
  have h1 : (pbfs S solver 0 t credit budget).spent = 0 := h.1
  have h2 : (pbfs S solver 0 t credit budget).calls = 0 := h.2
  refine ⟨?_, ?_⟩
  · show (pbfs S solver 0 t credit budget).spent + _ = _
    rw [h1, Nat.zero_add]
  · show (pbfs S solver 0 t credit budget).calls + _ = _
    rw [h2, Nat.zero_add]

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.searchP_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_sound
/-- info: 'KicsLean.searchP_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_witnessed
/-- info: 'KicsLean.searchP_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_exhaustive
/-- info: 'KicsLean.searchP_spent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_spent_le
/-- info: 'KicsLean.refute_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refute_sound

/-- info: 'KicsLean.searchP_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_covers
/-- info: 'KicsLean.searchP_noAtom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_noAtom
/-- info: 'KicsLean.searchP_slice_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchP_slice_zero

end KicsLean
