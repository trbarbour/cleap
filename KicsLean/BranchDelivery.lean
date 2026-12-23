import KicsLean.BranchRounds
theorem CleapLibraryModule.KicsLean.BranchDelivery.runtime : True := trivial

/-!
# KicsLean.BranchDelivery: solver credit reaches the leaf (step K1.1, doc/TASK-K1.md)

Step C3b threads a round's solver credit down the tree: a node's share is split among its
children (`split`, larger shares first), and each child with a non-empty log pays a fee of at
most `slice` for its refutation (`prune`). Here:

* **K1** (`split_ge`, `kept_share_ge`): a child among `k ≤ A` children of a node with share `s`
  keeps at least `s / A - slice` (`s / A` when its log is empty: no fee).
* **K2** (`delivery`): along a path of depth `d` whose steps have at most `A` children, `m` of
  them charging a fee, the share at the end is at least `credit / A ^ d - m * slice`.
* **K6** (`searchP_calls_le`): a round's solver calls are at most the charged children of the
  nodes it visits (counted by a ghost counter that `gbfs_ghost` shows changes nothing) plus its
  answers with a non-empty log.
* **K3** (`delivery_stage`): at stage `j` of `fairPStages` the bound is
  `cbase * 2 ^ j / A ^ d - m * slice`, which reaches every `L` from an explicit stage on.

The unit is solver fuel (C1). Nothing here is about the solver (C3): a path's existence in the
tree of a stage is the business of reaching (`searchPStages_complete`), and a refuted child is
not on any path, since `prune` drops it.
-/

namespace KicsLean

open Linear

/-! ## K1: one level -/

/-- Every share of `split c k` is at least `c / k`. -/
theorem split_ge (c k : Nat) : ∀ x ∈ split c k, c / k ≤ x := by
  intro x hx
  unfold split at hx
  split at hx
  · cases hx
  · rcases List.mem_append.mp hx with h | h
    · rw [List.eq_of_mem_replicate h]; exact Nat.le_succ _
    · rw [List.eq_of_mem_replicate h]; exact Nat.le_refl _

/-- A share of `split c k` with `k ≤ A` and `0 < k` is at least `c / A`. -/
theorem split_ge_of_le {c k A : Nat} (hk : k ≤ A) (h0 : 0 < k) : ∀ x ∈ split c k, c / A ≤ x :=
  fun x hx => Nat.le_trans (Nat.div_le_div_left hk h0) (split_ge c k x hx)

section Prune

variable (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat)

/-- A kept child carries its share less its fee. -/
theorem prune_share : ∀ (kids : List Branch) (ss : List Nat),
    ∀ n ∈ (prune S solver slice kids ss).1, ∃ s ∈ ss, n.2 = s - fee slice n.1 s
  | [], _, n, h => by simp [prune] at h
  | _ :: _, [], n, h => by simp [prune] at h
  | b :: bs, s :: ss, n, h => by
    simp only [prune] at h
    split at h
    · obtain ⟨s', hs', he⟩ := prune_share bs ss n h
      exact ⟨s', List.mem_cons_of_mem _ hs', he⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨s, List.mem_cons_self .., rfl⟩
      · obtain ⟨s', hs', he⟩ := prune_share bs ss n h
        exact ⟨s', List.mem_cons_of_mem _ hs', he⟩

/-- The fee a branch pays: `0` with an empty log, at most `slice` otherwise. -/
def charge (b : Branch) : Nat := if b.log.isEmpty then 0 else slice

theorem sub_fee_ge (b : Branch) (s : Nat) : s - charge slice b ≤ s - fee slice b s := by
  unfold charge fee
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le_sub_left (Nat.min_le_left _ _) s

/-- **K1.** A kept child of a node with share `c`, among `k ≤ A` children, keeps at least
`c / A` less its charge. -/
theorem kept_share_ge {kids : List Branch} {c A : Nat} (hk : kids.length ≤ A) :
    ∀ n ∈ (prune S solver slice kids (split c kids.length)).1, c / A - charge slice n.1 ≤ n.2 := by
  intro n hn
  obtain ⟨s, hs, he⟩ := prune_share S solver slice kids _ n hn
  have h0 : 0 < kids.length := by
    cases kids with
    | nil => simp [prune] at hn
    | cons _ _ => exact Nat.succ_pos _
  rw [he]
  exact Nat.le_trans (Nat.sub_le_sub_right (split_ge_of_le hk h0 s hs) _) (sub_fee_ge slice n.1 s)

end Prune

/-! ## K2: a path -/

/-- Division by `A` loses at most what is subtracted first. -/
theorem sub_div_ge (x y A : Nat) : x / A - y ≤ (x - y) / A := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  · have h : x ≤ (x - y) + y * A := by
      have := Nat.le_mul_of_pos_right y hA
      omega
    have h2 : x / A ≤ (x - y) / A + y := by
      calc x / A ≤ ((x - y) + y * A) / A := Nat.div_le_div_right h
        _ = (x - y) / A + y := Nat.add_mul_div_right _ _ hA
    exact Nat.sub_le_iff_le_add.mpr h2

section KeptP

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β]
  (S : TypingCtx) (solver : List Atom → Verdict) (pol : FeePolicy) (t : α)

/-- The kept children of a node under a policy, with their shares: what `pvisit` queues, whatever the
result so far. (Here since step E8.6, doc/TASK-E8.md H9, so that `kept` is this at the slice policy;
used by `KicsLean.DeliveryPolicy`.) -/
def keptP (n : Branch × Nat) : List (Branch × Nat) :=
  let kids := bchildren S n.1 (BranchProbe.bprobe n.1 t)
  (prune S solver pol kids (split n.2 kids.length)).1

end KeptP

section Path

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β]
  (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat) (t : α)

/-- The kept children of a node at the slice policy (`keptP`; one definition since step E8.6). -/
abbrev kept (n : Branch × Nat) : List (Branch × Nat) :=
  keptP S solver (FeePolicy.slice slice) t n

theorem pvisit_fst (n : Branch × Nat) (r : PResult α) :
    (pvisit S solver slice t n r).1 = kept S solver slice t n := by
  rw [pvisit_eq]; rfl

/-- **A path** from `n` to `n'` of `d` steps, each through a node with at most `A` children, of
which `m` charge a fee. -/
inductive CreditPath (A : Nat) : Branch × Nat → Branch × Nat → Nat → Nat → Prop
  | nil {n : Branch × Nat} : CreditPath A n n 0 0
  | step {n n₁ n' : Branch × Nat} {d m : Nat} :
      (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length ≤ A → n₁ ∈ kept S solver slice t n →
      CreditPath A n₁ n' d m → CreditPath A n n' (d + 1) (m + if n₁.1.log.isEmpty then 0 else 1)

/-- **K2, the delivery bound.** The share at the end of a path of depth `d` with `m` charges is at
least the starting share over `A ^ d`, less `m` slices. -/
theorem delivery {A : Nat} {n n' : Branch × Nat} {d m : Nat}
    (h : CreditPath S solver slice t A n n' d m) : n.2 / A ^ d - m * slice ≤ n'.2 := by
  induction h with
  | nil => simp
  | @step n n₁ n' d m hA h₁ _ ih =>
    have k1 := kept_share_ge S solver slice hA n₁ h₁
    -- `n₁.2 ≥ n.2 / A - c` with `c` the charge; then divide by `A ^ d`.
    have hc : charge slice n₁.1 = (if n₁.1.log.isEmpty then 0 else 1) * slice := by
      unfold charge; split <;> simp
    have e : n.2 / A ^ (d + 1) = n.2 / A / A ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have step₁ : n.2 / A / A ^ d - charge slice n₁.1 ≤ n₁.2 / A ^ d := by
      calc n.2 / A / A ^ d - charge slice n₁.1
          ≤ (n.2 / A - charge slice n₁.1) / A ^ d := sub_div_ge _ _ _
        _ ≤ n₁.2 / A ^ d := Nat.div_le_div_right k1
    rw [e, Nat.add_mul]
    rw [hc] at step₁
    omega

end Path

/-! ## K3: from some stage on -/

/-- **K3.** At stage `j` of `fairPStages` (credit `cbase * 2 ^ j`), a path of depth `d` from the
root with at most `A` children per step and `m` charges ends with at least
`cbase * 2 ^ j / A ^ d - m * slice`; for `j` with `(L + m * slice) * A ^ d ≤ cbase * 2 ^ j` that
is at least `L`. -/
theorem delivery_stage {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β]
    (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat) (t : α) {A d m cbase j L : Nat}
    {n' : Branch × Nat} (h : CreditPath S solver slice t A (Branch.root, cbase * 2 ^ j) n' d m)
    (hj : (L + m * slice) * A ^ d ≤ cbase * 2 ^ j) : L ≤ n'.2 := by
  have hd := delivery S solver slice t h
  rcases Nat.eq_zero_or_pos (A ^ d) with h0 | hpos
  · -- `A = 0` and `d > 0`: no step is possible; `d = 0` gives `A ^ 0 = 1`.
    cases h with
    | nil => simp at h0
    | step hA h₁ _ =>
      have hA0 : A = 0 := by
        rcases Nat.eq_zero_or_pos A with e | e
        · exact e
        · exact absurd h0 (Nat.ne_of_gt (Nat.pow_pos e))
      rw [hA0] at hA
      have e : (bchildren S (Branch.root, cbase * 2 ^ j).1
          (BranchProbe.bprobe (Branch.root, cbase * 2 ^ j).1 t)).length = 0 := Nat.le_zero.mp hA
      simp [kept, keptP, e, split, prune] at h₁
  · have : L + m * slice ≤ cbase * 2 ^ j / A ^ d :=
      (Nat.le_div_iff_mul_le hpos).mpr hj
    simp only at hd
    omega

/-- The stage K3 asks for exists whenever `cbase > 0`: the credit doubles. -/
theorem exists_stage {cbase : Nat} (hc : 0 < cbase) (N : Nat) : ∃ j, N ≤ cbase * 2 ^ j :=
  ⟨N, Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ hc)⟩

/-! ## K6: the call account -/

section Calls

variable (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat)

/-- The children with a non-empty log: the ones `prune` may charge. -/
def charged (kids : List Branch) : Nat := (kids.filter fun b => !b.log.isEmpty).length

/-- `prune` calls the solver at most once per child with a non-empty log. -/
theorem prune_calls_le : ∀ (kids : List Branch) (ss : List Nat),
    (prune S solver slice kids ss).2.2 ≤ charged kids
  | [], _ => by simp [prune, charged]
  | _ :: _, [] => by simp [prune]
  | b :: bs, s :: ss => by
    have ih := prune_calls_le bs ss
    have hc : charged (b :: bs) = (if b.log.isEmpty then 0 else 1) + charged bs := by
      unfold charged
      rw [List.filter_cons]
      cases b.log.isEmpty
      · show (b :: _).length = 1 + _
        rw [List.length_cons, Nat.add_comm]
      · show List.length _ = 0 + _
        rw [Nat.zero_add]; rfl
    have hf : (if fee slice b s = 0 then 0 else 1) ≤ (if b.log.isEmpty then 0 else 1) := by
      cases h : b.log.isEmpty
      · show _ ≤ 1
        by_cases e : fee slice b s = 0
        · rw [ite_eq_left e]; exact Nat.zero_le _
        · rw [ite_eq_right e]; exact Nat.le_refl _
      · have e : fee slice b s = 0 := by unfold fee; rw [ite_eq_left h]
        rw [ite_eq_left e]; exact Nat.zero_le _
    rw [hc]
    unfold prune
    by_cases hr : refute S solver (fee slice b s) b = true
    · rw [ite_eq_left hr]; have := Nat.add_le_add ih hf; show _ + _ ≤ _; omega
    · rw [ite_eq_right hr]; have := Nat.add_le_add ih hf; show _ + _ ≤ _; omega

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (t : α)

/-- The children `pvisit` passes to `prune` that have a non-empty log. -/
def chargedAt (n : Branch × Nat) : Nat := charged (bchildren S n.1 (BranchProbe.bprobe n.1 t))

/-- `pvisit` with a ghost counter of charged children. Since step S12 the visit and the counter
take the children from one decision (`bdecide`), so the counter does not decide the node again
(F4); `pvisitC_eq` is the definition before. -/
def pvisitC (n : Branch × Nat) (r : PResult α × Nat) : List (Branch × Nat) × (PResult α × Nat) :=
  let p := BranchProbe.bprobe n.1 t
  let d := bdecide S n.1 p
  let q := pvisitWith S solver slice n r.1 p d
  (q.1, (q.2, r.2 + charged d.1))

/-- **H3** (step S12), the charged-children counter: on the shared decision it is the counter
before, the visit beside a count of the probe's charged children. -/
theorem pvisitC_eq (n : Branch × Nat) (r : PResult α × Nat) :
    pvisitC S solver slice t n r =
      let q := pvisit S solver slice t n r.1
      (q.1, (q.2, r.2 + chargedAt S t n)) := by
  simp only [pvisitC, pvisit, chargedAt, bdecide_eq]

/-- The ghost counter's search, projected, is `pbfs`. -/
theorem gbfs_ghost (k : Nat) (F B : List (Branch × Nat)) (r : PResult α × Nat) :
    gbfs (pvisit S solver slice t) pcut k F B r.1 =
      (gbfs (pvisitC S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).1 := by
  have := gbfs_sim (pvisit S solver slice t) pcut (visit := pvisitC S solver slice t)
    (cutF := fun r : PResult α × Nat => (pcut r.1, r.2)) id Prod.fst (fun _ => True)
    (fun n r _ => ⟨by simp [pvisitC_eq], fun _ _ => trivial⟩) (fun _ => rfl) k F B r (fun _ _ => trivial)
  simpa using this

/-- The ghost counter bounds the calls at guards. -/
theorem gbfs_calls (k : Nat) (F B : List (Branch × Nat)) (r : PResult α × Nat) (h : r.1.calls ≤ r.2) :
    (gbfs (pvisitC S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).1.calls ≤
      (gbfs (pvisitC S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).2 :=
  gbfs_inv (pvisitC S solver slice t) (fun r => (pcut r.1, r.2)) (fun _ => True)
    (fun r : PResult α × Nat => r.1.calls ≤ r.2)
    (fun n r _ hr => by
      refine ⟨?_, fun _ _ => trivial⟩
      have hp := prune_calls_le S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
        (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
      have hpc : (precord S n r.1 (BranchProbe.bprobe n.1 t)).calls = r.1.calls := by
        unfold precord; cases BranchProbe.bprobe n.1 t <;> rfl
      show (pvisitC S solver slice t n r).2.1.calls ≤ (pvisitC S solver slice t n r).2.2
      rw [pvisitC_eq, pvisit_eq]
      show (precord S n r.1 _).calls + _ ≤ r.2 + chargedAt S t n
      rw [hpc]; unfold chargedAt; omega)
    (fun r hr => hr) k F B r (fun _ _ => trivial) h

/-- **K6, the call account.** A round's solver calls are at most the charged children of the
nodes it visits (ghost count `g`) plus its answers with a non-empty log. -/
theorem searchP_calls_le (credit : Nat) (budget : Nat) :
    (searchP S solver credit slice t budget).calls ≤
      (gbfs (pvisitC S solver slice t) (fun r => (pcut r.1, r.2)) budget [(Branch.root, credit)] []
        (⟨[], Flags.none, [], 0, 0, 0⟩, 0)).2 +
      ((pbfs S solver slice t credit budget).answers.filter fun x => !x.1.branch.log.isEmpty).length := by
  have e := gbfs_ghost S solver slice t budget [(Branch.root, credit)] [] (⟨[], Flags.none, [], 0, 0, 0⟩, 0)
  have hc := gbfs_calls S solver slice t budget [(Branch.root, credit)] [] (⟨[], Flags.none, [], 0, 0, 0⟩, 0)
    (Nat.le_refl _)
  have hleaf : ∀ l : List (BAnswer α × Nat),
      natSum (l.map leafCall) = (l.filter fun x => !x.1.branch.log.isEmpty).length := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, natSum, leafCall, List.filter_cons]
      cases x.1.branch.log.isEmpty <;> simp [ih] <;> omega
  show (pbfs S solver slice t credit budget).calls +
    natSum ((pbfs S solver slice t credit budget).answers.map leafCall) ≤ _
  rw [hleaf]
  unfold pbfs
  rw [e]
  omega

end Calls

/-! ## Pins -/

/-- info: 'KicsLean.kept_share_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms kept_share_ge
/-- info: 'KicsLean.delivery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms delivery
/-- info: 'KicsLean.delivery_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms delivery_stage
/-- info: 'KicsLean.searchP_calls_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_calls_le

end KicsLean
