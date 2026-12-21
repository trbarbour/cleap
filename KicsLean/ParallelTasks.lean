import KicsLean.Parallel
theorem CleapLibraryModule.KicsLean.ParallelTasks.runtime : True := trivial

/-!
# Parallel rounds with bounded tasks (step N5)

Fable's plan after step C3d (`doc/reports/REPORT-N5.md`), on the cost finding of
`doc/REVIEW-55-61.md` (#60): `parRoundTasks` starts one task per frontier node, even when the
node has no budget left. Here the workers are cut into at most `k` contiguous chunks, one task
per chunk; a chunk whose workers all have a zero share runs inline (it visits nothing: a
breadth-first search with no budget stops at once). The model `parRound` is unchanged, so every
theorem about it (`parSearchAt_agrees` included) still holds of this version.

* `parRoundChunked_eq`: the chunked version is the model.
* `taskCount_le`: at most `max k 1` tasks are started.
* `taskCount_zero`: with no budget left after the prefix, no task is started.
-/

namespace KicsLean

variable {α : Type} [Normalize α]

/-- Cut a list into pieces of the given sizes, in order. -/
def cut {β : Type} : List Nat → List β → List (List β)
  | [], _ => []
  | s :: ss, l => l.take s :: cut ss (l.drop s)

theorem cut_length {β : Type} : ∀ (ss : List Nat) (l : List β), (cut ss l).length = ss.length
  | [], _ => rfl
  | _ :: ss, l => by simp only [cut, List.length_cons, cut_length ss]

theorem flatten_cut {β : Type} : ∀ (ss : List Nat) (l : List β), l.length ≤ natSum ss →
    (cut ss l).flatten = l
  | [], l, h => by
    have : l.length = 0 := Nat.le_zero.mp h
    simp only [cut, List.flatten_nil]
    exact (List.length_eq_zero_iff.mp this).symm
  | s :: ss, l, h => by
    simp only [cut, List.flatten_cons]
    have h' : (l.drop s).length ≤ natSum ss := by
      rw [List.length_drop]; simp only [natSum] at h; omega
    rw [flatten_cut ss _ h', List.take_append_drop]

/-- A chunk needs a task when one of its workers has budget left. -/
def Chunk.live (c : List (DecisionMap × Nat)) : Bool := c.any fun w => 0 < w.2

/-- The workers in at most `max k 1` contiguous chunks, of sizes that differ by at most one. -/
def chunksOf (k : Nat) (ws : List (DecisionMap × Nat)) : List (List (DecisionMap × Nat)) :=
  cut (split ws.length (max k 1)) ws

theorem flatten_chunksOf (k : Nat) (ws : List (DecisionMap × Nat)) :
    (chunksOf k ws).flatten = ws :=
  flatten_cut _ _ (by rw [split_sum _ _ (by omega)]; exact Nat.le_refl _)

/-- One chunk: its workers one after another. -/
def runChunk (t : α) (c : List (DecisionMap × Nat)) : List (Result α) := c.map (runWorker t)

/-- Whether a chunk gets a task under the limit `k`: never with `k = 0` (the round runs inline,
step K1, C7), else when it is live. -/
def Chunk.spawns (k : Nat) (c : List (DecisionMap × Nat)) : Bool := k != 0 && Chunk.live c

/-- The task of a chunk: started when it spawns, a finished value otherwise. -/
def chunkTask (k : Nat) (t : α) (c : List (DecisionMap × Nat)) : Task (List (Result α)) :=
  if Chunk.spawns k c then Task.spawn fun _ => runChunk t c else Task.pure (runChunk t c)

/-- **The parallel round with at most `k` tasks** (none for `k = 0`, step K1). All tasks are
started before any is awaited. -/
def parRoundChunked (t : α) (d budget k : Nat) (sched : Schedule) : Result α :=
  match prefixUpTo t budget d [] [[]] with
  | some (pre, fr) =>
    let ts := (chunksOf k (workersOf fr (budget - pre.length))).map (chunkTask k t)
    mergeAll (recordAll t pre emptyResult) (sched.order (ts.map Task.get).flatten)
  | none => bfs t budget [[]] [] emptyResult

theorem chunkTask_get (k : Nat) (t : α) (c : List (DecisionMap × Nat)) :
    (chunkTask k t c).get = runChunk t c := by
  unfold chunkTask; split <;> rfl

/-- **The chunked round is the model.** -/
theorem parRoundChunked_eq (t : α) (d budget k : Nat) (sched : Schedule) :
    parRoundChunked t d budget k sched = parRound t d budget sched := by
  unfold parRoundChunked parRound
  cases prefixUpTo t budget d [] [[]] with
  | none => rfl
  | some p =>
    obtain ⟨pre, fr⟩ := p
    dsimp only
    rw [List.map_map]
    have hf : (Task.get ∘ chunkTask k t) = runChunk t := funext (chunkTask_get k t)
    rw [hf]
    unfold runChunk
    rw [← List.map_flatten, flatten_chunksOf]

/-- A filter that keeps nothing (a copy of `filter_nil_of`, needed earlier). -/
theorem filter_nil_of' {β : Type} {p : β → Bool} : ∀ {l : List β}, (∀ a ∈ l, p a = false) →
    l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, h a (List.mem_cons_self ..)]
    exact filter_nil_of' fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The number of tasks the chunked round starts. -/
def taskCount (t : α) (d budget k : Nat) : Nat :=
  match prefixUpTo t budget d [] [[]] with
  | some (pre, fr) =>
    ((chunksOf k (workersOf fr (budget - pre.length))).filter (Chunk.spawns k)).length
  | none => 0

/-- **At most `max k 1` tasks.** -/
theorem taskCount_le (t : α) (d budget k : Nat) : taskCount t d budget k ≤ max k 1 := by
  unfold taskCount
  cases prefixUpTo t budget d [] [[]] with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨pre, fr⟩ := p
    dsimp only
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [chunksOf, cut_length, split_length]
    exact Nat.le_refl _

/-- **K9, the limit is a limit**: at most `k` tasks; with `k = 0`, none. -/
theorem taskCount_le_limit (t : α) (d budget k : Nat) : taskCount t d budget k ≤ k := by
  cases k with
  | succ k => exact Nat.le_trans (taskCount_le t d budget (k + 1)) (Nat.le_of_eq (Nat.max_eq_left (by omega)))
  | zero =>
    unfold taskCount
    cases prefixUpTo t budget d [] [[]] with
    | none => exact Nat.le_refl _
    | some p =>
      show List.length (List.filter (fun c => (0 != 0 && Chunk.live c)) _) ≤ 0
      exact Nat.le_of_eq (by rw [List.length_eq_zero_iff]; exact filter_nil_of' fun _ _ => rfl)

theorem workersOf_zero : ∀ (fr : List DecisionMap) (w : DecisionMap × Nat),
    w ∈ workersOf fr 0 → w.2 = 0 := by
  intro fr w h
  have hz : ∀ s ∈ split 0 fr.length, s = 0 := by
    intro s hs
    unfold split at hs
    split at hs
    · cases hs
    · rcases List.mem_append.mp hs with h | h
      · rw [Nat.zero_mod] at h; cases h
      · rw [List.eq_of_mem_replicate h, Nat.zero_div]
  exact hz _ (List.of_mem_zip h).2

/-- A filter that keeps nothing (without the classical `List.filter_eq_nil_iff`). -/
theorem filter_nil_of {β : Type} {p : β → Bool} : ∀ {l : List β}, (∀ a ∈ l, p a = false) →
    l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, h a (List.mem_cons_self ..)]
    exact filter_nil_of fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem Chunk.live_false : ∀ (c : List (DecisionMap × Nat)), (∀ w ∈ c, w.2 = 0) →
    Chunk.live c = false
  | [], _ => rfl
  | w :: c, h => by
    show (decide (0 < w.2) || c.any fun w => decide (0 < w.2)) = false
    rw [h w (List.mem_cons_self ..)]
    exact Chunk.live_false c fun v hv => h v (List.mem_cons_of_mem _ hv)

/-- **No budget left, no task**: when the prefix uses the whole budget, every share is zero and
the chunked round starts nothing. -/
theorem taskCount_zero (t : α) (d budget k : Nat) {pre fr : List DecisionMap}
    (h : prefixUpTo t budget d [] [[]] = some (pre, fr)) (hb : budget ≤ pre.length) :
    taskCount t d budget k = 0 := by
  unfold taskCount
  rw [h]
  simp only
  rw [List.length_eq_zero_iff]
  apply filter_nil_of
  intro c hc
  have hall : ∀ w ∈ c, w.2 = 0 := by
    intro w hw
    have hw' : w ∈ workersOf fr (budget - pre.length) := by
      rw [← flatten_chunksOf k (workersOf fr _)]
      exact List.mem_flatten.mpr ⟨c, hc, hw⟩
    rw [show budget - pre.length = 0 by omega] at hw'
    exact workersOf_zero fr w hw'
  show (k != 0 && Chunk.live c) = false
  rw [Chunk.live_false c hall, Bool.and_false]

/-- One chunked round at fuel `n`. -/
def parSearchAtChunked (P : Program α) (n d budget k : Nat) (sched : Schedule) : Result α :=
  parRoundChunked (P n Supply.root) d budget k sched

omit [Normalize α] in
/-- **The chunked round agrees with the sequential one** whenever the model does
(`parSearchAt_agrees`, unchanged). -/
theorem parSearchAtChunked_agrees [Normalize α] (P : Program α) (n d budget k : Nat)
    (sched : Schedule)
    (hp : (parSearchAtChunked P n d budget k sched).flags.budgetCut = false)
    (hs : (searchAt P n budget).flags.budgetCut = false) :
    (parSearchAtChunked P n d budget k sched).Equiv (searchAt P n budget) := by
  unfold parSearchAtChunked at hp ⊢
  rw [parRoundChunked_eq] at hp ⊢
  exact parSearchAt_agrees P n d budget sched hp hs

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.parRoundChunked_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parRoundChunked_eq
/-- info: 'KicsLean.taskCount_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms taskCount_le
/-- info: 'KicsLean.taskCount_le_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms taskCount_le_limit
/-- info: 'KicsLean.taskCount_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms taskCount_zero
/-- info: 'KicsLean.parSearchAtChunked_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parSearchAtChunked_agrees

end KicsLean
