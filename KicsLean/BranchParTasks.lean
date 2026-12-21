import KicsLean.BranchPar
import KicsLean.ParallelTasks
theorem CleapLibraryModule.KicsLean.BranchParTasks.runtime : True := trivial

/-!
# KicsLean.BranchParTasks: the pruned parallel round with at most `k` tasks (step K1.4, C7, C8)

`parPTasks` (step C4) starts one task per frontier worker. Here the workers are cut into at most
`max k 1` contiguous chunks, as the binding round does (`parRoundChunked`, step N5), a chunk gets
a task only when the limit is not zero and one of its workers has budget left, and `k = 0` runs
inline:

* **K8** (`parPChunked_eq`, `pTaskCount_le_limit`): the chunked round equals the model `parP`,
  for every `k` and schedule, and starts at most `k` tasks; with `k = 0`, none.

A task bound bounds tasks created; it says nothing of the prefix that every round probes before
it forks, or of time (C8).
-/

namespace KicsLean

open Linear

section ParTasks

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict)
  (slice : Nat)

/-- The workers in at most `max k 1` contiguous chunks. -/
def pchunksOf (k : Nat) (ws : List ((Branch × Nat) × Nat)) : List (List ((Branch × Nat) × Nat)) :=
  cut (split ws.length (max k 1)) ws

theorem flatten_pchunksOf (k : Nat) (ws : List ((Branch × Nat) × Nat)) :
    (pchunksOf k ws).flatten = ws :=
  flatten_cut _ _ (by rw [split_sum _ _ (by omega)]; exact Nat.le_refl _)

/-- Whether a chunk gets a task under the limit `k`: never for `k = 0`, else when one of its
workers has budget left. -/
def PChunk.spawns (k : Nat) (c : List ((Branch × Nat) × Nat)) : Bool :=
  k != 0 && c.any fun w => 0 < w.2

/-- A chunk's workers, one after another. -/
def runPChunk (t : α) (c : List ((Branch × Nat) × Nat)) : List (PResult α) :=
  c.map (pworker S solver slice t)

/-- The task of a chunk: started when it spawns, a finished value otherwise. -/
def pchunkTask (k : Nat) (t : α) (c : List ((Branch × Nat) × Nat)) : Task (List (PResult α)) :=
  if PChunk.spawns k c then Task.spawn fun _ => runPChunk S solver slice t c
  else Task.pure (runPChunk S solver slice t c)

/-- **The pruned parallel round with at most `k` tasks.** All tasks are started before any is
awaited. -/
def parPChunked (credit : Nat) (t : α) (d budget k : Nat) (sched : Schedule) : PSearchResult α :=
  let pre := pprefix S solver slice t credit d budget
  let ts := (pchunksOf k (pworkers pre.1 pre.2.2)).map (pchunkTask S solver slice k t)
  finishP S solver (pre.2.1.mergeAll (sched.order (ts.map Task.get).flatten))

theorem pchunkTask_get (k : Nat) (t : α) (c : List ((Branch × Nat) × Nat)) :
    (pchunkTask S solver slice k t c).get = runPChunk S solver slice t c := by
  unfold pchunkTask; split <;> rfl

/-- **K8, the chunked pruned round is the model.** -/
theorem parPChunked_eq (credit : Nat) (t : α) (d budget k : Nat) (sched : Schedule) :
    parPChunked S solver slice credit t d budget k sched = parP S solver slice credit t d budget sched := by
  unfold parPChunked parP parPRaw
  simp only [List.map_map]
  have hf : (Task.get ∘ pchunkTask S solver slice k t) = runPChunk S solver slice t :=
    funext (pchunkTask_get S solver slice k t)
  rw [hf]
  unfold runPChunk
  rw [← List.map_flatten, flatten_pchunksOf]

/-- The number of tasks the chunked pruned round starts. -/
def pTaskCount (credit : Nat) (t : α) (d budget k : Nat) : Nat :=
  let pre := pprefix S solver slice t credit d budget
  ((pchunksOf k (pworkers pre.1 pre.2.2)).filter (PChunk.spawns k)).length

/-- **K8, the limit is a limit**: at most `k` tasks; with `k = 0`, none. -/
theorem pTaskCount_le_limit (credit : Nat) (t : α) (d budget k : Nat) :
    pTaskCount S solver slice credit t d budget k ≤ k := by
  unfold pTaskCount
  cases k with
  | zero =>
    exact Nat.le_of_eq (List.length_eq_zero_iff.mpr (filter_nil_of' fun _ _ => rfl))
  | succ k =>
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [pchunksOf, cut_length, split_length]
    exact Nat.le_of_eq (Nat.max_eq_left (by omega))

end ParTasks

/-! ## Pins -/

/-- info: 'KicsLean.parPChunked_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parPChunked_eq
/-- info: 'KicsLean.pTaskCount_le_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pTaskCount_le_limit

end KicsLean
