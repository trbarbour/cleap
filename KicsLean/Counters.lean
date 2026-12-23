import KicsLean.BranchDelivery
theorem CleapLibraryModule.KicsLean.Counters.runtime : True := trivial

/-!
# KicsLean.Counters: three counters named apart (step K2, part A4)

doc/TASK-K2.md W9, H9; doc/DESIGN.md D14.

A round of the pruned search reports two numbers today: `calls` and `spent`. W9 names three
things apart:

* **check attempts** (`PSearchResult.attempts`, what `calls` counts): a guard check with a non-zero
  fee, or a leaf with a non-empty log;
* **solver invocations** (`invocations`): an attempt that runs the driver on a built store with
  some fuel, so that the solver is called at least once. A failed store build, and an attempt with
  no fuel, are attempts with no invocation;
* **fuel allocated** (`PSearchResult.fuelAllocated`, what `spent` counts): the units handed to
  the driver, one per solver call at most (`solveW`).

**H9** (`invocations_le_attempts`): invocations are at most attempts. Invocations are counted by
a ghost counter beside the engine, which changes nothing in the round (`gbfs_ghostI`), so the
result type of a round, which step B1 changes, is untouched.
-/

namespace KicsLean

open Linear

/-- **Check attempts**: what `calls` counts. -/
abbrev PSearchResult.attempts {α : Type} (r : PSearchResult α) : Nat := r.calls

/-- **Fuel allocated**: what `spent` counts. -/
abbrev PSearchResult.fuelAllocated {α : Type} (r : PSearchResult α) : Nat := r.spent

section Invocations

variable (S : TypingCtx) (solver : List Atom → Verdict) (slice : FeePolicy)

/-- Whether a check of `b` with fuel `f` runs the driver: a non-empty log, some fuel, and a
built store. -/
def invokes (f : Nat) (b : Branch) : Nat :=
  if b.log.isEmpty then 0
  else if f = 0 then 0
  else match exactStore S b.map b.clog.cols with
    | none => 0
    | some _ => 1

/-- The invocations of `prune`. -/
def pruneInv : List Branch → List Nat → Nat
  | b :: bs, s :: ss => invokes S (fee slice b s) b + pruneInv bs ss
  | _, _ => 0

theorem invokes_le (f : Nat) (b : Branch) : invokes S f b ≤ if f = 0 then 0 else 1 := by
  unfold invokes
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, ite_false]
    split
    · exact Nat.zero_le _
    · split <;> simp

theorem invokes_le_log (f : Nat) (b : Branch) : invokes S f b ≤ if b.log.isEmpty then 0 else 1 := by
  unfold invokes
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.zero_le _
    · split <;> simp

theorem pruneInv_le : ∀ (kids : List Branch) (ss : List Nat),
    pruneInv S slice kids ss ≤ (prune S solver slice kids ss).2.2
  | [], _ => by simp [pruneInv, prune]
  | _ :: _, [] => by simp [pruneInv, prune]
  | b :: bs, s :: ss => by
    have ih := pruneInv_le bs ss
    have hb := invokes_le S (fee slice b s) b
    simp only [pruneInv, prune]
    split <;> (simp only; omega)

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (t : α)

/-- `pvisit` with a ghost counter of invocations. Since step S12 the visit and the counter take
the children from one decision (`bdecide`), so the counter does not decide the node again (F4);
`pvisitI_eq` is the definition before. -/
def pvisitI (n : Branch × Nat) (r : PResult α × Nat) : List (Branch × Nat) × (PResult α × Nat) :=
  let p := BranchProbe.bprobe n.1 t
  let d := bdecide S n.1 p
  let q := pvisitWith S solver slice n r.1 p d
  (q.1, (q.2, r.2 + pruneInv S slice d.1 (split n.2 d.1.length)))

/-- **H3** (step S12), the invocation counter: on the shared decision it is the counter before,
the visit beside the invocations of pruning the probe's children. -/
theorem pvisitI_eq (n : Branch × Nat) (r : PResult α × Nat) :
    pvisitI S solver slice t n r =
      let kids := bchildren S n.1 (BranchProbe.bprobe n.1 t)
      let q := pvisit S solver slice t n r.1
      (q.1, (q.2, r.2 + pruneInv S slice kids (split n.2 kids.length))) := by
  simp only [pvisitI, pvisit, bdecide_eq]

/-- The ghost counter's search, projected, is `pbfs`. -/
theorem gbfs_ghostI (k : Nat) (F B : List (Branch × Nat)) (r : PResult α × Nat) :
    gbfs (pvisit S solver slice t) pcut k F B r.1 =
      (gbfs (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).1 := by
  have := gbfs_sim (pvisit S solver slice t) pcut (visit := pvisitI S solver slice t)
    (cutF := fun r : PResult α × Nat => (pcut r.1, r.2)) id Prod.fst (fun _ => True)
    (fun n r _ => ⟨by simp [pvisitI_eq], fun _ _ => trivial⟩) (fun _ => rfl) k F B r (fun _ _ => trivial)
  simpa using this

theorem gbfs_inv_le (k : Nat) (F B : List (Branch × Nat)) (r : PResult α × Nat) (h : r.2 ≤ r.1.calls) :
    (gbfs (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).2 ≤
      (gbfs (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) k F B r).1.calls :=
  gbfs_inv (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) (fun _ => True)
    (fun r : PResult α × Nat => r.2 ≤ r.1.calls)
    (fun n r _ hr => by
      refine ⟨?_, fun _ _ => trivial⟩
      have hp := pruneInv_le S solver slice (bchildren S n.1 (BranchProbe.bprobe n.1 t))
        (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
      have hpc : (precord S n r.1 (BranchProbe.bprobe n.1 t)).calls = r.1.calls := by
        unfold precord; cases BranchProbe.bprobe n.1 t <;> rfl
      show (pvisitI S solver slice t n r).2.2 ≤ (pvisitI S solver slice t n r).2.1.calls
      rw [pvisitI_eq, pvisit_eq]
      show r.2 + _ ≤ (precord S n r.1 _).calls + _
      rw [hpc]; omega)
    (fun r hr => hr) k F B r (fun _ _ => trivial) h

/-- The invocation of a leaf: the driver runs on a built store with some fuel. -/
def leafInv (x : BAnswer α × Nat) : Nat := invokes S x.2 x.1.branch

/-- **Solver invocations** of a round: at guards (the ghost count) and at leaves. -/
def invocations (credit budget : Nat) : Nat :=
  (gbfs (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) budget [(Branch.root, credit)] []
    (⟨[], Flags.none, [], 0, 0, 0⟩, 0)).2 +
  natSum ((pbfs S solver slice t credit budget).answers.map (leafInv S))

/-- **H9.** Invocations are at most attempts. -/
theorem invocations_le_attempts (credit budget : Nat) :
    invocations S solver slice t credit budget ≤ (searchP S solver credit slice t budget).attempts := by
  have e := gbfs_ghostI S solver slice t budget [(Branch.root, credit)] [] (⟨[], Flags.none, [], 0, 0, 0⟩, 0)
  have hc := gbfs_inv_le S solver slice t budget [(Branch.root, credit)] [] (⟨[], Flags.none, [], 0, 0, 0⟩, 0)
    (Nat.le_refl _)
  have hleaf : ∀ l : List (BAnswer α × Nat), natSum (l.map (leafInv S)) ≤ natSum (l.map leafCall) := by
    intro l; induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [List.map_cons, natSum]
      have := invokes_le_log S x.2 x.1.branch
      have h2 : leafInv S x ≤ leafCall x := by
        unfold leafInv leafCall; exact this
      omega
  have := hleaf (pbfs S solver slice t credit budget).answers
  have hcalls : (pbfs S solver slice t credit budget).calls =
      (gbfs (pvisitI S solver slice t) (fun r => (pcut r.1, r.2)) budget [(Branch.root, credit)] []
        (⟨[], Flags.none, [], 0, 0, 0⟩, 0)).1.calls := by
    unfold pbfs; rw [e]
  show _ ≤ (pbfs S solver slice t credit budget).calls +
    natSum ((pbfs S solver slice t credit budget).answers.map leafCall)
  unfold invocations
  omega

end Invocations

/-! ## Pins -/

/-- info: 'KicsLean.invocations_le_attempts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invocations_le_attempts

end KicsLean
