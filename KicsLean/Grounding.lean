import KicsLean.Proofs
import KicsLean.Rigid
theorem CleapLibraryModule.KicsLean.Grounding.runtime : True := trivial

/-!
# KicsLean.Grounding: a tier 2 call on a free natural number is never exhaustive (TASK-E1, T8)

DESIGN ("Tier 2 calls from logic code"): "A tier 2 call on an unconstrained variable of an
infinite type is never exhaustive, because grounding it leaves arbitrarily deep alternatives;
on a free `Bool` it can finish." This module proves the first half for `N.L`, for every fuel
and every node budget, in three parts:

1. **`bfs_clean`** (generic): if a breadth-first round ends with neither `narrowingCut` nor
   `budgetCut`, no decision map reachable (through `children`) from a queued map probes to
   `cut`.
2. **`probe_known_need`, `probe_known_cut`** (tree): `N.L.known k (hole i) κ` asks for the
   hole `i`, then for its argument hole `i.child 0`, and so on; after `k + 1` successor
   decisions it is `cut`. They are stated over any result type `R` whose probe reads
   `choice` and `cut` as `N.L.probe` does, so that a generated type (by transport) can use
   them.
3. **`searchAt_known_hole_not_exhaustive`**: the root reaches that cut, so no round is
   exhaustive.

`narrowingCut` alone is not claimed at every fuel: with a fixed budget a round at a large
enough fuel runs out of budget before it reaches the cut, and reports `budgetCut` instead
(Fable's review, recorded in doc/reports/REPORT-E1-tier2.md).

Every theorem here uses at most `propext` and `Quot.sound` (L13), pinned in
`Cleap/Tests/Grounding.lean`.
-/

namespace KicsLean

/-! ## Part 1: a clean round meets no cut below its queue -/

section Clean

variable {α : Type} [Normalize α]

/-- `D'` is reachable from `D` in the search tree of `t`: by following children. -/
inductive Reach (t : α) : DecisionMap → DecisionMap → Prop
  | refl (D : DecisionMap) : Reach t D D
  | step {D D₁ D' : DecisionMap} : D₁ ∈ children D (Normalize.probe D t) → Reach t D₁ D' →
      Reach t D D'

omit [Normalize α] in
theorem record_budgetCut (D : DecisionMap) (r : Result α) (p : Probe α) :
    (record D r p).flags.budgetCut = r.flags.budgetCut := by
  cases p <;> rfl

/-- **`bfs_clean`.** A round that ends with neither cut flag met no `cut` at or below any map
it had queued. -/
theorem bfs_clean (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
    (bfs t b front back r).flags.narrowingCut = false →
    (bfs t b front back r).flags.budgetCut = false →
    ∀ D ∈ front ++ back.reverse, ∀ D', Reach t D D' → Normalize.probe D' t ≠ .cut := by
  intro b
  induction b with
  | zero =>
    intro front back r _ hb D hD
    cases front with
    | cons _ _ => simp [bfs] at hb
    | nil =>
      cases back with
      | nil => simp at hD
      | cons _ _ => simp [bfs] at hb
  | succ b ih =>
    -- Visiting the head `D` of the queue `D :: rest`, where the round goes on with the
    -- queue `rest ++ children`.
    have one : ∀ (D : DecisionMap) (rest : List DecisionMap) (r : Result α)
        (front back : List DecisionMap),
        front ++ back.reverse = rest ++ children D (Normalize.probe D t) →
        (bfs t b front back (visit t D r).2).flags.narrowingCut = false →
        (bfs t b front back (visit t D r).2).flags.budgetCut = false →
        ∀ E ∈ D :: rest, ∀ D', Reach t E D' → Normalize.probe D' t ≠ .cut := by
      intro D rest r front back hq hn hb E hE D' hR
      have hD : Normalize.probe D t ≠ .cut := by
        intro hc
        have h1 : (visit t D r).2.flags.narrowingCut = true := by
          simp only [visit, hc]; exact record_cut D r
        rw [bfs_narrowingCut t b _ _ _ h1] at hn
        cases hn
      have hrest := ih front back _ hn hb
      rw [hq] at hrest
      rcases List.mem_cons.mp hE with rfl | hE
      · cases hR with
        | refl => exact hD
        | step hc hR' => exact hrest _ (List.mem_append_right _ hc) _ hR'
      · exact hrest _ (List.mem_append_left _ hE) _ hR
    intro front back r hn hb D hD
    cases front with
    | cons E front =>
      refine one E (front ++ back.reverse) r front _ ?_ hn hb D hD
      simp [List.reverse_append]
    | nil =>
      simp only [bfs] at hn hb
      rcases hq : back.reverse with _ | ⟨E, front⟩
      · rw [List.nil_append, hq] at hD; simp at hD
      · rw [hq] at hn hb
        rw [List.nil_append, hq] at hD
        refine one E front r front _ ?_ hn hb D hD
        simp [visit]

/-- The search at one fuel level is exhaustive only if no map reachable from the root
probes to `cut`. -/
theorem searchAt_exhaustive_clean (P : Program α) (n budget : Nat)
    (h : (searchAt P n budget).flags.exhaustive = true) :
    ∀ D', Reach (P n Supply.root) [] D' → Normalize.probe D' (P n Supply.root) ≠ .cut := by
  simp only [searchAt, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact bfs_clean _ budget [[]] [] _ h.1.1 h.1.2 [] (by simp)

end Clean

/-! ## Part 2: the tree of `known k (hole i) κ` -/

/-- `it j i`: the argument hole `0` of the argument hole `0` … of `i`, `j` times. -/
def ID.it : Nat → ID → ID
  | 0, i => i
  | j + 1, i => ID.it j (i.child 0)

/-- Nesting depth of an ID. -/
def ID.depth : ID → Nat
  | .prog _ => 0
  | .arg _ i => i.depth + 1

theorem ID.depth_it : ∀ (j : Nat) (i : ID), (ID.it j i).depth = i.depth + j
  | 0, _ => rfl
  | j + 1, i => by
    rw [ID.it, ID.depth_it j (i.child 0)]
    show i.depth + 1 + j = i.depth + (j + 1)
    omega

theorem ID.it_inj {j j' : Nat} {i : ID} (h : ID.it j i = ID.it j' i) : j = j' := by
  have := congrArg ID.depth h
  rw [ID.depth_it, ID.depth_it] at this
  omega

/-- The map of the first `m` successor decisions on the chain of holes below `i`. -/
def chain (i : ID) : Nat → DecisionMap
  | 0 => []
  | m + 1 => (ID.it m i, .ctor 1 1) :: chain i m

theorem chain_hasAlias (i : ID) : ∀ m, (chain i m).hasAlias = false
  | 0 => rfl
  | m + 1 => by
    have := chain_hasAlias i m
    simp only [DecisionMap.hasAlias, chain, List.any_cons] at this ⊢
    simp [this]

theorem lookup_cons_ne {a b : ID} {d : Decision} (D : DecisionMap) (h : a ≠ b) :
    DecisionMap.lookup ((b, d) :: D) a = DecisionMap.lookup D a := by
  simp only [DecisionMap.lookup, List.lookup]
  have : (a == b) = false := by
    show decide (a = b) = false
    exact decide_eq_false h
  rw [this]

theorem lookup_cons_eq (a : ID) (d : Decision) (D : DecisionMap) :
    DecisionMap.lookup ((a, d) :: D) a = some d := by
  simp only [DecisionMap.lookup, List.lookup]
  have : (a == a) = true := decide_eq_true rfl
  rw [this]

theorem chain_lookup_lt (i : ID) : ∀ (m j : Nat), j < m →
    (chain i m).lookup (ID.it j i) = some (.ctor 1 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j, h => by
    rw [chain]
    if hj : j = m then
      subst hj; exact lookup_cons_eq _ _ _
    else
      rw [lookup_cons_ne _ (fun e => hj (ID.it_inj e))]
      exact chain_lookup_lt i m j (by omega)

theorem chain_lookup_ge (i : ID) : ∀ (m j : Nat), m ≤ j → (chain i m).lookup (ID.it j i) = none
  | 0, _, _ => rfl
  | m + 1, j, h => by
    rw [chain, lookup_cons_ne _ (fun e => by have := ID.it_inj e; omega)]
    exact chain_lookup_ge i m j (by omega)

section Tree

/-- What the tree lemmas need of a result type `R`: on a map without aliases, a `choice`
probes as in `N.L.probe`, and `cut` probes to `cut`. -/
structure ProbesLikeN (R : Type) [NonDet R] [Normalize R] : Prop where
  choice : ∀ (D : DecisionMap) (i : ID) (ars : List Nat) (alts : Nat → R),
    D.hasAlias = false →
    Normalize.probe D (NonDet.choice i ars alts : R) =
      match D.lookup i with
      | none => .need i ars
      | some d => match d.pick ars with
        | some k => Normalize.probe D (alts k)
        | none => .fail
  cut : ∀ (D : DecisionMap), Normalize.probe D (NonDet.cut : R) = .cut

variable {R : Type} [NonDet R] [Normalize R]

omit [Normalize R] in
theorem known_succ (k : Nat) (x : N.L) (κ : Nat → R) :
    N.L.known k (.succ x) κ = N.L.known k x (fun a => κ (a + 1)) := by
  cases k <;> rfl

omit [Normalize R] in
theorem known_hole (k : Nat) (i : ID) (κ : Nat → R) :
    N.L.known k (.hole i) κ =
      NonDet.choice i [0, 1] (fun
        | 0 => (match k with | 0 => NonDet.cut | k + 1 => N.L.known k .zero κ)
        | 1 => (match k with
          | 0 => NonDet.cut
          | k + 1 => N.L.known k (.succ (.hole (i.child 0))) κ)
        | _ => NonDet.fail) := by
  cases k <;> simp only [N.L.known, N.L.knownG, N.L.narrow, knownCut] <;>
    congr 1 <;> funext j <;> rcases j with _ | _ | _ <;> rfl

theorem pick_succ : Decision.pick [0, 1] (.ctor 1 1) = some 1 := rfl

/-- Below `m` successor decisions on the chain, the tree asks for the next hole. -/
theorem probe_known_need (hR : ProbesLikeN R) (D : DecisionMap) (hD : D.hasAlias = false) :
    ∀ (m k : Nat) (i : ID) (κ : Nat → R), m ≤ k →
      (∀ j < m, D.lookup (ID.it j i) = some (.ctor 1 1)) → D.lookup (ID.it m i) = none →
      Normalize.probe D (N.L.known k (.hole i) κ) = .need (ID.it m i) [0, 1] := by
  intro m
  induction m with
  | zero =>
    intro k i κ _ _ hn
    rw [known_hole, hR.choice D _ _ _ hD]
    simp only [ID.it] at hn
    rw [hn]; rfl
  | succ m ih =>
    intro k i κ hk hlt hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [known_hole, hR.choice D _ _ _ hD, show D.lookup i = some (.ctor 1 1) from hlt 0 (by omega)]
    simp only [pick_succ]
    rw [known_succ]
    exact ih k (i.child 0) _ (by omega) (fun j hj => hlt (j + 1) (by omega)) hn

/-- After `k + 1` successor decisions on the chain, the tree at fuel `k` is `cut`. -/
theorem probe_known_cut (hR : ProbesLikeN R) (D : DecisionMap) (hD : D.hasAlias = false) :
    ∀ (k : Nat) (i : ID) (κ : Nat → R),
      (∀ j < k + 1, D.lookup (ID.it j i) = some (.ctor 1 1)) →
      Normalize.probe D (N.L.known k (.hole i) κ) = .cut := by
  intro k
  induction k with
  | zero =>
    intro i κ hlt
    rw [known_hole, hR.choice D _ _ _ hD, show D.lookup i = some (.ctor 1 1) from hlt 0 (by omega)]
    exact hR.cut D
  | succ k ih =>
    intro i κ hlt
    rw [known_hole, hR.choice D _ _ _ hD, show D.lookup i = some (.ctor 1 1) from hlt 0 (by omega)]
    simp only [pick_succ]
    rw [known_succ]
    exact ih (i.child 0) _ (fun j hj => hlt (j + 1) (by omega))

/-! ## Part 3: the root reaches the cut, so no round is exhaustive -/

theorem mem_children_chain (hR : ProbesLikeN R) (k : Nat) (i : ID) (κ : Nat → R) (m : Nat)
    (hm : m ≤ k) :
    chain i (m + 1) ∈ children (chain i m)
      (Normalize.probe (chain i m) (N.L.known k (.hole i) κ)) := by
  rw [probe_known_need hR (chain i m) (chain_hasAlias i m) m k i κ hm
    (chain_lookup_lt i m) (chain_lookup_ge i m m (Nat.le_refl m))]
  simp [children, branchMaps, chain]

theorem reach_chain (hR : ProbesLikeN R) (k : Nat) (i : ID) (κ : Nat → R) :
    ∀ d m, m + d = k + 1 → Reach (N.L.known k (.hole i) κ) (chain i m) (chain i (k + 1)) := by
  intro d
  induction d with
  | zero => intro m h; rw [show m = k + 1 by omega]; exact .refl _
  | succ d ih =>
    intro m h
    exact .step (mem_children_chain hR k i κ m (by omega)) (ih (m + 1) (by omega))

/-- **No round is exhaustive**: a tier 2 call that makes a free natural number known, at any
fuel `k` and with any node budget. -/
theorem searchAt_known_hole_not_exhaustive (hR : ProbesLikeN R) (P : Program R) (i : ID)
    (κ : Nat → R) (hP : ∀ k, P k Supply.root = N.L.known k (.hole i) κ) (k budget : Nat) :
    (searchAt P k budget).flags.exhaustive = false := by
  cases h : (searchAt P k budget).flags.exhaustive with
  | false => rfl
  | true =>
    exfalso
    have hc := searchAt_exhaustive_clean P k budget h (chain i (k + 1))
    rw [hP k] at hc
    exact hc (reach_chain hR k i κ (k + 1) 0 (by omega))
      (probe_known_cut hR _ (chain_hasAlias i (k + 1)) k i κ (chain_lookup_lt i (k + 1)))

end Tree

/-- The reference `N.L` itself reads `choice` and `cut` as `N.L.probe` does. -/
theorem N.L.probesLikeN : ProbesLikeN N.L where
  choice D i ars alts hD := by
    show N.L.probe D (.choice i ars alts) = _
    simp only [N.L.probe, DecisionMap.canon, hD, Bool.false_eq_true, ↓reduceIte]
    rfl
  cut _ := rfl

end KicsLean
