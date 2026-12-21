import KicsLean.BranchPrune
theorem CleapLibraryModule.KicsLean.BranchPar.runtime : True := trivial

/-!
# Parallel rounds of the pruned search (step C3c, part 2)

Step C4's parallel round, for the pruned search of step C3b. A sequential prefix expands the
tree level by level down to a fork depth, while the node budget covers each level; each node of
the frontier then goes to a worker, which runs the engine `gbfs` from it with its share of the
rest of the node budget. Results merge as a bag (D25).

* **Credit rides in the nodes** (Fable's design review before C3c). A frontier node carries its
  own solver credit, as every node of `pbfs` does; only the node budget is split among workers.
  The fuel spent over the round is at most the round's credit (`parP_spent_le`), with no shared
  counter.
* **No sequential fallback.** A prefix that the budget doesn't cover stops early: its frontier
  goes to the workers. A worker with no share cuts at once (`pcut`), so a round never silently
  drops a node.
* `finishP` is the leaf check and the accounting that `searchP` applies to `pbfs`
  (`searchP_eq_finishP`, by `rfl`); `parP` applies it to the merged result.

Theorems: Q0 `parP_valid`; Q1 `parP_sound`; Q2 `parP_covers`; Q3 `parP_witnessed`;
Q4 `parP_exhaustive`; Q5 `parP_spent_le`; Q6 `parP_schedule`; Q7 `parPTasks_eq`. The engine
laws for the prefix are `glevel_inv`, `glevel_weight`, `glevel_covers` and the same three for
`gprefix`.
-/

namespace KicsLean

open Linear

/-! ## The engine, level by level -/

section Level

variable {ν ρ : Type} (visit : ν → ρ → List ν × ρ)

/-- Visit a level of nodes in order; the children of the level, in order, are the next level. -/
def glevel : List ν → ρ → List ν × ρ
  | [], r => ([], r)
  | n :: ns, r =>
    let a := visit n r
    let b := glevel ns a.2
    (a.1 ++ b.1, b.2)

/-- **The sequential prefix**: expand up to `d` levels while the node budget `b` covers each
whole level. Returns the frontier, the result and the budget left. The level is bound once
(step K2, A5), so that each level is visited once in compiled code whatever the compiler shares;
`gprefix_level` unfolds it. -/
def gprefix : Nat → Nat → List ν → ρ → List ν × ρ × Nat
  | 0, b, ns, r => (ns, r, b)
  | _ + 1, b, [], r => ([], r, b)
  | d + 1, b, n :: ns, r =>
    if (n :: ns).length ≤ b then
      let l := glevel visit (n :: ns) r
      gprefix d (b - (n :: ns).length) l.1 l.2
    else (n :: ns, r, b)

/-- The prefix as it read before the level was bound once: the same function. -/
theorem gprefix_level (d b : Nat) (n : ν) (ns : List ν) (r : ρ) :
    gprefix visit (d + 1) b (n :: ns) r =
      if (n :: ns).length ≤ b then
        gprefix visit d (b - (n :: ns).length) (glevel visit (n :: ns) r).1 (glevel visit (n :: ns) r).2
      else (n :: ns, r, b) := rfl

/-- An invariant of a level. -/
theorem glevel_inv (Q : ν → Prop) (P : ρ → Prop)
    (hv : ∀ n r, Q n → P r → P (visit n r).2 ∧ ∀ c ∈ (visit n r).1, Q c) :
    ∀ (ns : List ν) (r : ρ), (∀ n ∈ ns, Q n) → P r →
      P (glevel visit ns r).2 ∧ ∀ c ∈ (glevel visit ns r).1, Q c
  | [], r, _, hr => ⟨hr, fun _ h => nomatch h⟩
  | n :: ns, r, hq, hr => by
    obtain ⟨h1, h2⟩ := hv n r (hq n (List.mem_cons_self ..)) hr
    obtain ⟨h3, h4⟩ := glevel_inv Q P hv ns _ (fun m hm => hq m (List.mem_cons_of_mem _ hm)) h1
    refine ⟨h3, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h2 c hc
    · exact h4 c hc

/-- **An invariant of the prefix**, of its result and its frontier. -/
theorem gprefix_inv (Q : ν → Prop) (P : ρ → Prop)
    (hv : ∀ n r, Q n → P r → P (visit n r).2 ∧ ∀ c ∈ (visit n r).1, Q c) :
    ∀ (d b : Nat) (ns : List ν) (r : ρ), (∀ n ∈ ns, Q n) → P r →
      P (gprefix visit d b ns r).2.1 ∧ ∀ c ∈ (gprefix visit d b ns r).1, Q c
  | 0, _, _, _, hq, hr => ⟨hr, hq⟩
  | _ + 1, _, [], _, _, hr => ⟨hr, fun _ h => nomatch h⟩
  | d + 1, b, n :: ns, r, hq, hr => by
    simp only [gprefix]
    split
    · obtain ⟨h1, h2⟩ := glevel_inv visit Q P hv (n :: ns) r hq hr
      exact gprefix_inv Q P hv d _ _ _ h2 h1
    · exact ⟨hr, hq⟩

/-- A weight bound for a level. -/
theorem glevel_weight (w : ν → Nat) (W : ρ → Nat)
    (hv : ∀ n r, W (visit n r).2 + natSum ((visit n r).1.map w) ≤ W r + w n) :
    ∀ (ns : List ν) (r : ρ),
      W (glevel visit ns r).2 + natSum ((glevel visit ns r).1.map w) ≤ W r + natSum (ns.map w)
  | [], r => by simp only [glevel, List.map_nil, natSum]; exact Nat.le_refl _
  | n :: ns, r => by
    have h1 := hv n r
    have h2 := glevel_weight w W hv ns (visit n r).2
    simp only [glevel, List.map_append, natSum_append, List.map_cons, natSum]
    omega

/-- **A weight bound for the prefix**: the result's weight and the frontier's are at most the
start's. -/
theorem gprefix_weight (w : ν → Nat) (W : ρ → Nat)
    (hv : ∀ n r, W (visit n r).2 + natSum ((visit n r).1.map w) ≤ W r + w n) :
    ∀ (d b : Nat) (ns : List ν) (r : ρ),
      W (gprefix visit d b ns r).2.1 + natSum ((gprefix visit d b ns r).1.map w) ≤
        W r + natSum (ns.map w)
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, [], _ => Nat.le_refl _
  | d + 1, b, n :: ns, r => by
    simp only [gprefix]
    split
    · exact Nat.le_trans (gprefix_weight w W hv d _ _ _) (glevel_weight visit w W hv _ r)
    · exact Nat.le_refl _

/-- Coverage of a level: a node with `I` reaches the goal, has a child with `I` in the next
level, or marks the result `Bad`. -/
theorem glevel_covers (I : ν → Prop) (M Bad : ρ → Prop)
    (hMv : ∀ n r, M r → M (visit n r).2) (hBv : ∀ n r, Bad r → Bad (visit n r).2)
    (hstep : ∀ n r, I n → M (visit n r).2 ∨ (∃ c ∈ (visit n r).1, I c) ∨ Bad (visit n r).2) :
    ∀ (ns : List ν) (r : ρ), ∀ n ∈ ns, I n →
      M (glevel visit ns r).2 ∨ (∃ c ∈ (glevel visit ns r).1, I c) ∨ Bad (glevel visit ns r).2 := by
  have hM := glevel_inv visit (fun _ => True) M (fun n r _ h => ⟨hMv n r h, fun _ _ => trivial⟩)
  have hB := glevel_inv visit (fun _ => True) Bad (fun n r _ h => ⟨hBv n r h, fun _ _ => trivial⟩)
  intro ns
  induction ns with
  | nil => intro _ n hn; nomatch hn
  | cons n₀ ns ih =>
    intro r n hn hI
    simp only [glevel]
    rcases List.mem_cons.mp hn with rfl | hn
    · rcases hstep n r hI with h | ⟨c, hc, hIc⟩ | h
      · exact .inl (hM ns _ (fun _ _ => trivial) h).1
      · exact .inr (.inl ⟨c, List.mem_append_left _ hc, hIc⟩)
      · exact .inr (.inr (hB ns _ (fun _ _ => trivial) h).1)
    · rcases ih (visit n₀ r).2 n hn hI with h | ⟨c, hc, hIc⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨c, List.mem_append_right _ hc, hIc⟩)
      · exact .inr (.inr h)

/-- **Coverage of the prefix**: a node with `I` reaches the goal, leaves a node with `I` in the
frontier, or marks the result `Bad`. -/
theorem gprefix_covers (I : ν → Prop) (M Bad : ρ → Prop)
    (hMv : ∀ n r, M r → M (visit n r).2) (hBv : ∀ n r, Bad r → Bad (visit n r).2)
    (hstep : ∀ n r, I n → M (visit n r).2 ∨ (∃ c ∈ (visit n r).1, I c) ∨ Bad (visit n r).2) :
    ∀ (d b : Nat) (ns : List ν) (r : ρ), ∀ n ∈ ns, I n →
      M (gprefix visit d b ns r).2.1 ∨ (∃ c ∈ (gprefix visit d b ns r).1, I c) ∨
        Bad (gprefix visit d b ns r).2.1 := by
  have hM := gprefix_inv visit (fun _ => True) M (fun n r _ h => ⟨hMv n r h, fun _ _ => trivial⟩)
  have hB := gprefix_inv visit (fun _ => True) Bad (fun n r _ h => ⟨hBv n r h, fun _ _ => trivial⟩)
  intro d
  induction d with
  | zero => intro _ ns _ n hn hI; exact .inr (.inl ⟨n, hn, hI⟩)
  | succ d ih =>
    intro b ns r n hn hI
    cases ns with
    | nil => nomatch hn
    | cons n₀ ns =>
      simp only [gprefix]
      split
      · rcases glevel_covers visit I M Bad hMv hBv hstep (n₀ :: ns) r n hn hI with
          h | ⟨c, hc, hIc⟩ | h
        · exact .inl (hM d _ _ _ (fun _ _ => trivial) h).1
        · exact ih _ _ _ c hc hIc
        · exact .inr (.inr (hB d _ _ _ (fun _ _ => trivial) h).1)
      · exact .inr (.inl ⟨n, hn, hI⟩)

end Level

/-! ## Merging pruned results -/

/-- The empty pruned result. -/
def emptyP {α : Type} : PResult α := ⟨[], Flags.none, [], 0, 0, 0⟩

/-- Merge two pruned results: answers and refused keys joined, flags or-ed, counts added. -/
def PResult.merge {α : Type} (a b : PResult α) : PResult α :=
  ⟨a.answers ++ b.answers,
    ⟨a.flags.narrowingCut || b.flags.narrowingCut, a.flags.budgetCut || b.flags.budgetCut,
      a.flags.undecided || b.flags.undecided⟩,
    a.refused ++ b.refused, a.nodes + b.nodes, a.spent + b.spent, a.calls + b.calls⟩

/-- Merge the workers' results into the prefix's, in the order given (the order in which the
workers finish), in closed form. -/
def PResult.mergeAll {α : Type} (r : PResult α) (ws : List (PResult α)) : PResult α :=
  ⟨r.answers ++ ws.flatMap (·.answers),
    ⟨r.flags.narrowingCut || ws.any (·.flags.narrowingCut),
      r.flags.budgetCut || ws.any (·.flags.budgetCut),
      r.flags.undecided || ws.any (·.flags.undecided)⟩,
    r.refused ++ ws.flatMap (·.refused), r.nodes + natSum (ws.map (·.nodes)),
    r.spent + natSum (ws.map (·.spent)), r.calls + natSum (ws.map (·.calls))⟩

/-! ## The leaf check, factored -/

section Finish

variable {α : Type} (S : TypingCtx) (solver : List Atom → Verdict)

/-- The leaf check and the accounting that `searchP` applies to the result of `pbfs`. -/
def finishP (r : PResult α) : PSearchResult α :=
  let cs := r.answers.reverse.filterMap fun x =>
    (leafLabel S solver x.2 x.1.branch).map (⟨x.1, ·⟩)
  ⟨cs, { r.flags with undecided := r.flags.undecided || cs.any (·.label.isUnresolved) },
    r.refused, r.nodes, r.spent + natSum (r.answers.map leafFuel),
    r.calls + natSum (r.answers.map leafCall)⟩

theorem searchP_eq_finishP [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (credit slice : Nat) (t : α)
    (budget : Nat) :
    searchP S solver credit slice t budget = finishP S solver (pbfs S solver slice t credit budget) :=
  rfl

theorem mem_finishP {r : PResult α} {c : Candidate α} (hc : c ∈ (finishP S solver r).candidates) :
    ∃ k, (c.answer, k) ∈ r.answers ∧ leafLabel S solver k c.answer.branch = some c.label := by
  simp only [finishP, List.mem_filterMap, List.mem_reverse] at hc
  obtain ⟨x, hx, hxc⟩ := hc
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hxc
  exact ⟨x.2, hx, hl⟩

/-- An exhaustive finished round has only witnessed candidates. -/
theorem finishP_exhaustive {r : PResult α} (h : (finishP S solver r).exhaustive = true) :
    ∀ c ∈ (finishP S solver r).candidates, ∃ m, c.label = .witnessed m := by
  intro c hc
  simp only [PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true',
    finishP, Bool.or_eq_false_iff] at h
  have hany := h.1.2.2
  cases hl : c.label with
  | witnessed m => exact ⟨m, rfl⟩
  | unresolved =>
    exfalso
    have : (finishP S solver r).candidates.any (·.label.isUnresolved) = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hl, BLabel.isUnresolved]⟩
    simp only [finishP] at this
    rw [this] at hany; cases hany

/-- The leaf fuel is at most the credit left on the answers. -/
theorem finishP_spent (r : PResult α) :
    (finishP S solver r).spent ≤ r.spent + natSum (r.answers.map Prod.snd) := by
  have hleaf : ∀ l : List (BAnswer α × Nat), natSum (l.map leafFuel) ≤ natSum (l.map Prod.snd) := by
    intro l; induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      simp only [List.map_cons, natSum, leafFuel]
      split <;> omega
  have := hleaf r.answers
  show r.spent + natSum (r.answers.map leafFuel) ≤ _
  omega

theorem finishP_flags (r : PResult α) :
    (finishP S solver r).flags.budgetCut = r.flags.budgetCut ∧ (finishP S solver r).refused = r.refused :=
  ⟨rfl, rfl⟩

end Finish

/-! ## The parallel round -/

section Par

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict)
  (slice : Nat)

/-- The workers: the frontier's nodes, each with its share of the node budget left. -/
def pworkers (fr : List (Branch × Nat)) (rest : Nat) : List ((Branch × Nat) × Nat) :=
  fr.zip (split rest fr.length)

/-- One worker: the engine from its node, with its share of the node budget. -/
def pworker (t : α) (w : (Branch × Nat) × Nat) : PResult α :=
  gbfs (pvisit S solver slice t) pcut w.2 [w.1] [] emptyP

/-- The prefix of the parallel round: from the root with the whole credit. -/
def pprefix (t : α) (credit d budget : Nat) : List (Branch × Nat) × PResult α × Nat :=
  gprefix (pvisit S solver slice t) d budget [(Branch.root, credit)] emptyP

/-- The merged result of the parallel round. -/
def parPRaw (t : α) (credit d budget : Nat) (sched : Schedule) : PResult α :=
  let pre := pprefix S solver slice t credit d budget
  pre.2.1.mergeAll (sched.order ((pworkers pre.1 pre.2.2).map (pworker S solver slice t)))

/-- **The parallel pruned round** at fork depth `d`, with the leaf check. -/
def parP (credit : Nat) (t : α) (d budget : Nat) (sched : Schedule) : PSearchResult α :=
  finishP S solver (parPRaw S solver slice t credit d budget sched)

/-- The same round with each worker in a task. -/
def parPTasks (credit : Nat) (t : α) (d budget : Nat) (sched : Schedule) : PSearchResult α :=
  let pre := pprefix S solver slice t credit d budget
  finishP S solver (pre.2.1.mergeAll (sched.order (((pworkers pre.1 pre.2.2).map fun w =>
    Task.spawn fun _ => pworker S solver slice t w).map Task.get)))

/-- **Q7. The version with tasks is the model.** -/
theorem parPTasks_eq (credit : Nat) (t : α) (d budget : Nat) (sched : Schedule) :
    parPTasks S solver slice credit t d budget sched = parP S solver slice credit t d budget sched := by
  unfold parPTasks parP parPRaw
  simp only [List.map_map]; rfl

/-- Every frontier node has a worker. -/
theorem mem_pworkers {fr : List (Branch × Nat)} {rest : Nat} {c : Branch × Nat} (hc : c ∈ fr) :
    ∃ s, (c, s) ∈ pworkers fr rest := by
  have hl : fr.length ≤ (split rest fr.length).length := by rw [split_length]; exact Nat.le_refl _
  unfold pworkers
  generalize split rest fr.length = ss at hl
  induction fr generalizing ss with
  | nil => nomatch hc
  | cons a fr ih =>
    cases ss with
    | nil => exact absurd hl (Nat.not_succ_le_zero _)
    | cons s ss =>
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨s, List.mem_cons_self ..⟩
      · obtain ⟨s', hs'⟩ := ih hc ss (Nat.le_of_succ_le_succ hl)
        exact ⟨s', List.mem_cons_of_mem _ hs'⟩

/-- The workers' nodes are the frontier. -/
theorem pworkers_fst (fr : List (Branch × Nat)) (rest : Nat) :
    (pworkers fr rest).map Prod.fst = fr := by
  unfold pworkers
  exact List.map_fst_zip (by rw [split_length]; exact Nat.le_refl _)

end Par

/-! ## Q0–Q7 -/

section Theorems

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx} {solver : List Atom → Verdict}
  {credit slice : Nat}

omit [NonDet α] [Normalize α] in
/-- Answers of the merged results. -/
theorem mem_mergeAll {r : PResult α} {ws : List (PResult α)} {x : BAnswer α × Nat}
    (h : x ∈ (r.mergeAll ws).answers) : x ∈ r.answers ∨ ∃ w ∈ ws, x ∈ w.answers := by
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · obtain ⟨w, hw, hx⟩ := List.mem_flatMap.mp h
    exact .inr ⟨w, hw, hx⟩

/-- The answers valid for `t`. -/
def AllValid (S : TypingCtx) (t : α) (r : PResult α) : Prop :=
  ∀ x ∈ r.answers, x.1.branch.Valid S ∧ BranchProbe.bprobe x.1.branch t = .value x.1.value

theorem pvisit_valid {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    (n : Branch × Nat) (r : PResult α) (hn : n.1.Valid S) (hr : AllValid S t r) :
    AllValid S t (pvisit S solver slice t n r).2 ∧
      ∀ c ∈ (pvisit S solver slice t n r).1, c.1.Valid S := by
  refine ⟨fun x hx => ?_, fun c hc => bchildren_valid hG ht hn c.1
    (pvisit_kids S solver slice t n r c hc)⟩
  rcases pvisit_answers S solver slice t n r hx with h | ⟨h1, _, h3⟩
  · exact hr x h
  · rw [h1]; exact ⟨hn, h3⟩

/-- **Q0.** Every answer of the merged parallel round of a good, typed term has a valid branch
and is the value of its branch's probe. -/
theorem parP_valid {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (d budget : Nat)
    (sched : Schedule) : AllValid S t (parPRaw S solver slice t credit d budget sched) := by
  have hv := fun n r hn hr => pvisit_valid (solver := solver) (slice := slice) hG ht n r hn hr
  obtain ⟨hpre, hfr⟩ := gprefix_inv (pvisit S solver slice t) (fun n : Branch × Nat => n.1.Valid S)
    (AllValid S t) (fun n r hn hr => hv n r hn hr) d budget [(Branch.root, credit)] emptyP
    (fun n hn => by rw [List.mem_singleton.mp hn]; exact Branch.valid_root S)
    (fun _ h => nomatch h)
  intro x hx
  rcases mem_mergeAll hx with h | ⟨w, hw, hx⟩
  · exact hpre x h
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp ((Schedule.perm _ _).mem_iff.mp hw)
    have hw1 : w'.1.1.Valid S := hfr _ (by
      have := List.mem_map_of_mem (f := Prod.fst) hw'
      rwa [pworkers_fst] at this)
    exact gbfs_inv (pvisit S solver slice t) pcut (fun n : Branch × Nat => n.1.Valid S)
      (AllValid S t) (fun n r hn hr => hv n r hn hr) (fun r h => h) w'.2 [w'.1] []
      emptyP (fun n hn => by simp at hn; rw [hn]; exact hw1) (fun _ h => nomatch h) x hx

/-- **Q1, soundness of instances.** -/
theorem parP_sound {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (d budget : Nat)
    (sched : Schedule) {c : Candidate α}
    (hc : c ∈ (parP S solver slice credit t d budget sched).candidates)
    {σ : Valuation} {v : β} (hH : c.answer.branch.Holds S σ) (hI : Instance σ c.answer.value v) :
    BranchTerm.semA σ t = .value v := by
  obtain ⟨k, hx, _⟩ := mem_finishP S solver hc
  obtain ⟨hV, hp⟩ := parP_valid hG ht d budget sched _ hx
  exact branch_sound hG hV hp hH hI

/-- **Q3, presence.** -/
theorem parP_witnessed {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (d budget : Nat)
    (sched : Schedule) {c : Candidate α}
    (hc : c ∈ (parP S solver slice credit t d budget sched).candidates) {m : List Int}
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v := by
  obtain ⟨k, hx, hlab⟩ := mem_finishP S solver hc
  obtain ⟨hV, hp⟩ := parP_valid hG ht d budget sched _ hx
  exact branch_witnessed ht hV hp hlab hl

/-- **Q4.** An exhaustive parallel round has only witnessed candidates. -/
theorem parP_exhaustive {t : α} {d budget : Nat} {sched : Schedule}
    (h : (parP S solver slice credit t d budget sched).exhaustive = true) :
    ∀ c ∈ (parP S solver slice credit t d budget sched).candidates, ∃ m, c.label = .witnessed m :=
  finishP_exhaustive S solver h

/-- **Q2, coverage.** A parallel round with no budget cut and nothing refused has, for every
solution, a candidate whose branch holds under its valuation, with the solution as an instance. -/
theorem parP_covers {t : α} (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (d budget : Nat)
    (sched : Schedule)
    (hcut : (parP S solver slice credit t d budget sched).flags.budgetCut = false)
    (href : (parP S solver slice credit t d budget sched).refused = [])
    {σ : Valuation} {v : β} (hσ : Coherent σ) (hs : WellTypedValuation S σ)
    (hv : BranchTerm.semA σ t = .value v) :
    ∃ c ∈ (parP S solver slice credit t d budget sched).candidates, c.answer.branch.Holds S σ ∧
      Instance σ c.answer.value v := by
  let I : Branch × Nat → Prop := fun n => n.1.Valid S ∧ n.1.Holds S σ
  let M : PResult α → Prop := fun r => ∃ x ∈ r.answers, I (x.1.branch, x.2) ∧
    BranchProbe.bprobe x.1.branch t = .value x.1.value
  let Bad : PResult α → Prop := fun r => r.flags.budgetCut = true ∨ r.refused ≠ []
  have hstep := covers_step (S := S) hG ht hv
  have hMv : ∀ n r, M r → M (pvisit S solver slice t n r).2 :=
    fun n r ⟨x, hx, h⟩ => ⟨x, pvisit_answers_mono S solver slice t n r hx, h⟩
  have hBv : ∀ n r, Bad r → Bad (pvisit S solver slice t n r).2 := fun n r h => by
    rcases h with h | h
    · exact .inl (by rw [pvisit_budgetCut]; exact h)
    · refine .inr fun he => ?_
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ h
      have := pvisit_refused_mono S solver slice t n r hg
      rw [he] at this; cases this
  have hst : ∀ n r, I n → M (pvisit S solver slice t n r).2 ∨
      (∃ c ∈ (pvisit S solver slice t n r).1, I c) ∨ Bad (pvisit S solver slice t n r).2 := by
    intro n r hn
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
    · exact .inr (.inr (.inr (pvisit_refused S solver slice t n r hr)))
  -- the merged result is not `Bad`
  let pre := pprefix S solver slice t credit d budget
  let ws := sched.order ((pworkers pre.1 pre.2.2).map (pworker S solver slice t))
  have hraw : parPRaw S solver slice t credit d budget sched = pre.2.1.mergeAll ws := rfl
  have hcut' : (pre.2.1.mergeAll ws).flags.budgetCut = false := by rw [← hraw]; exact hcut
  have href' : (pre.2.1.mergeAll ws).refused = [] := by rw [← hraw]; exact href
  simp only [PResult.mergeAll, Bool.or_eq_false_iff] at hcut'
  simp only [PResult.mergeAll, List.append_eq_nil_iff] at href'
  have hpreB : ¬ Bad pre.2.1 := by
    rintro (h | h)
    · rw [hcut'.1] at h; cases h
    · exact h href'.1
  have hwB : ∀ w ∈ ws, ¬ Bad w := by
    intro w hw hb
    rcases hb with h | h
    · have : ws.any (·.flags.budgetCut) = true := List.any_eq_true.mpr ⟨w, hw, h⟩
      rw [hcut'.2] at this; cases this
    · have : w.refused = [] := List.flatMap_eq_nil_iff.mp href'.2 w hw
      exact h this
  have hM : M (pre.2.1.mergeAll ws) := by
    have hroot : I (Branch.root, credit) :=
      ⟨Branch.valid_root S, hσ, hs, (fun _ h => by cases h), AtomLog.true_nil σ⟩
    rcases gprefix_covers (pvisit S solver slice t) I M Bad hMv hBv hst d budget
        [(Branch.root, credit)] emptyP _ (List.mem_singleton_self _) hroot with
      h | ⟨c, hc, hIc⟩ | h
    · obtain ⟨x, hx, hxI⟩ := h
      exact ⟨x, List.mem_append_left _ hx, hxI⟩
    · obtain ⟨s, hs⟩ := mem_pworkers (rest := pre.2.2) hc
      have hw : pworker S solver slice t (c, s) ∈ ws :=
        (sched.perm _).mem_iff.mpr (List.mem_map_of_mem hs)
      obtain ⟨x, hx, hxI⟩ := gbfs_covers (pvisit S solver slice t) pcut I M Bad hMv
        (fun r h => h) hBv (fun r => .inl rfl) hst s [c] [] emptyP (hwB _ hw) c
        (List.mem_singleton_self _) hIc
      exact ⟨x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hw, hx⟩), hxI⟩
    · exact absurd h hpreB
  obtain ⟨x, hx, ⟨hV, hH⟩, hpx⟩ := hM
  obtain ⟨l, hl⟩ := leafLabel_some (S := S) (solver := solver) (credit := x.2) hV hH.coherent hH.sat
    hH.atoms
  refine ⟨⟨x.1, l⟩, ?_, hH, branch_instance hG hV hpx hH hv⟩
  show _ ∈ (finishP S solver (parPRaw S solver slice t credit d budget sched)).candidates
  rw [hraw]
  simp only [finishP, List.mem_filterMap, List.mem_reverse]
  exact ⟨x, hx, by simp [hl]⟩

/-- **Q5. The work account.** The fuel the parallel round hands to the solver, at guards and at
leaves, over the prefix and all workers, is at most the round's credit. -/
theorem parP_spent_le (t : α) (d budget : Nat) (sched : Schedule) :
    (parP S solver slice credit t d budget sched).spent ≤ credit := by
  let W : PResult α → Nat := fun r => r.spent + natSum (r.answers.map Prod.snd)
  have hv := fun n r => pvisit_weight S solver slice t n r
  have hpre := gprefix_weight (pvisit S solver slice t) Prod.snd W hv d budget
    [(Branch.root, credit)] emptyP
  have hwk : ∀ w : (Branch × Nat) × Nat, W (pworker S solver slice t w) ≤ w.1.2 := by
    intro w
    have := gbfs_weight (pvisit S solver slice t) pcut Prod.snd W hv (fun r => Nat.le_refl _) w.2
      [w.1] [] emptyP
    simp only [List.map_cons, List.map_nil, natSum] at this
    show W (gbfs _ _ _ _ _ _) ≤ _
    have h0 : W (emptyP : PResult α) = 0 := rfl
    omega
  let pre := pprefix S solver slice t credit d budget
  let ws := sched.order ((pworkers pre.1 pre.2.2).map (pworker S solver slice t))
  have hraw : parPRaw S solver slice t credit d budget sched = pre.2.1.mergeAll ws := rfl
  -- the weight of the merge is the sum of the weights
  have hmerge : W (pre.2.1.mergeAll ws) = W pre.2.1 + natSum (ws.map W) := by
    show _ + natSum ((pre.2.1.answers ++ ws.flatMap (·.answers)).map Prod.snd) = _
    rw [List.map_append, natSum_append]
    have : ∀ l : List (PResult α), natSum ((l.flatMap (·.answers)).map Prod.snd) +
        natSum (l.map (·.spent)) = natSum (l.map W) := by
      intro l; induction l with
      | nil => rfl
      | cons w l ih =>
        simp only [List.flatMap_cons, List.map_append, natSum_append, List.map_cons, natSum]
        show _ = (w.spent + natSum (w.answers.map Prod.snd)) + _
        omega
    have := this ws
    show (pre.2.1.spent + natSum (ws.map (·.spent))) + _ = (pre.2.1.spent + _) + _
    omega
  have hws : natSum (ws.map W) ≤ natSum (pre.1.map Prod.snd) := by
    have hp : natSum (ws.map W) =
        natSum (((pworkers pre.1 pre.2.2).map (pworker S solver slice t)).map W) :=
      natSum_perm (List.Perm.map _ (sched.perm _))
    have hl : ∀ l : List ((Branch × Nat) × Nat),
        natSum ((l.map (pworker S solver slice t)).map W) ≤ natSum (l.map (·.1.2)) := by
      intro l; induction l with
      | nil => exact Nat.le_refl _
      | cons w l ih =>
        simp only [List.map_cons, natSum]
        have := hwk w
        omega
    have he : natSum ((pworkers pre.1 pre.2.2).map (·.1.2)) = natSum (pre.1.map Prod.snd) := by
      have : (pworkers pre.1 pre.2.2).map (·.1.2) = ((pworkers pre.1 pre.2.2).map Prod.fst).map
          Prod.snd := by rw [List.map_map]; rfl
      rw [this, pworkers_fst]
    rw [hp, ← he]
    exact hl _
  have hfin := finishP_spent S solver (parPRaw S solver slice t credit d budget sched)
  have h0 : W (emptyP : PResult α) = 0 := rfl
  simp only [List.map_cons, List.map_nil, natSum] at hpre
  show (finishP S solver (parPRaw S solver slice t credit d budget sched)).spent ≤ credit
  rw [hraw] at hfin ⊢
  have : W (pre.2.1.mergeAll ws) ≤ credit := by
    rw [hmerge]
    show W pre.2.1 + _ ≤ _
    have : W pre.2.1 + natSum (pre.1.map Prod.snd) ≤ W emptyP + (credit + 0) := hpre
    omega
  exact Nat.le_trans hfin this

/-- Pruned results equal up to the order of answers and refused keys. -/
def PResult.Equiv {α : Type} (a b : PSearchResult α) : Prop :=
  List.Perm a.candidates b.candidates ∧ a.flags = b.flags ∧ List.Perm a.refused b.refused ∧
    a.nodes = b.nodes ∧ a.spent = b.spent ∧ a.calls = b.calls

/-- **Q6. The round does not depend on the completion order**: any two schedules give the same
candidates and refused keys up to order, and the same flags and counts. -/
theorem parP_schedule (t : α) (d budget : Nat) (s s' : Schedule) :
    PResult.Equiv (parP S solver slice credit t d budget s) (parP S solver slice credit t d budget s') := by
  let pre := pprefix S solver slice t credit d budget
  let l := (pworkers pre.1 pre.2.2).map (pworker S solver slice t)
  have hp : List.Perm (s.order l) (s'.order l) := (s.perm _).trans (s'.perm _).symm
  show PResult.Equiv (finishP S solver (pre.2.1.mergeAll (s.order l)))
    (finishP S solver (pre.2.1.mergeAll (s'.order l)))
  generalize s.order l = A at hp
  generalize s'.order l = B at hp
  have ha : List.Perm (pre.2.1.mergeAll A).answers (pre.2.1.mergeAll B).answers :=
    List.Perm.append_left _ (List.Perm.flatMap_right _ hp)
  have hc : List.Perm (finishP S solver (pre.2.1.mergeAll A)).candidates
      (finishP S solver (pre.2.1.mergeAll B)).candidates :=
    List.Perm.filterMap _ (List.Perm.trans (List.reverse_perm _)
      (ha.trans (List.reverse_perm _).symm))
  have hany : ∀ (p : Candidate α → Bool), (finishP S solver (pre.2.1.mergeAll A)).candidates.any p =
      (finishP S solver (pre.2.1.mergeAll B)).candidates.any p := fun p => Bag.perm_any _ hc
  have hsum : ∀ (f : BAnswer α × Nat → Nat), natSum ((pre.2.1.mergeAll A).answers.map f) =
      natSum ((pre.2.1.mergeAll B).answers.map f) := fun f => natSum_perm (List.Perm.map _ ha)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : (pre.2.1.mergeAll A).flags = (pre.2.1.mergeAll B).flags := by
      simp only [PResult.mergeAll]
      rw [Bag.perm_any _ hp, Bag.perm_any _ hp, Bag.perm_any _ hp]
    show { (pre.2.1.mergeAll A).flags with undecided := (pre.2.1.mergeAll A).flags.undecided ||
        (finishP S solver (pre.2.1.mergeAll A)).candidates.any (·.label.isUnresolved) } =
      { (pre.2.1.mergeAll B).flags with undecided := (pre.2.1.mergeAll B).flags.undecided ||
        (finishP S solver (pre.2.1.mergeAll B)).candidates.any (·.label.isUnresolved) }
    rw [hf, hany]
  · exact List.Perm.append_left _ (List.Perm.flatMap_right _ hp)
  · show _ + _ = _ + _; rw [natSum_perm (List.Perm.map _ hp)]
  · show (_ + _) + _ = (_ + _) + _
    rw [natSum_perm (List.Perm.map _ hp), hsum leafFuel]
  · show (_ + _) + _ = (_ + _) + _
    rw [natSum_perm (List.Perm.map _ hp), hsum leafCall]

end Theorems

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.glevel_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms glevel_inv
/-- info: 'KicsLean.gprefix_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gprefix_inv
/-- info: 'KicsLean.glevel_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms glevel_weight
/-- info: 'KicsLean.gprefix_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gprefix_weight
/-- info: 'KicsLean.glevel_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms glevel_covers
/-- info: 'KicsLean.gprefix_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gprefix_covers
/-- info: 'KicsLean.searchP_eq_finishP' does not depend on any axioms -/
#guard_msgs in #print axioms searchP_eq_finishP
/-- info: 'KicsLean.finishP_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finishP_exhaustive
/-- info: 'KicsLean.finishP_spent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finishP_spent
/-- info: 'KicsLean.parPTasks_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms parPTasks_eq
/-- info: 'KicsLean.parP_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_valid
/-- info: 'KicsLean.parP_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_sound
/-- info: 'KicsLean.parP_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_witnessed
/-- info: 'KicsLean.parP_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_exhaustive
/-- info: 'KicsLean.parP_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_covers
/-- info: 'KicsLean.parP_spent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_spent_le
/-- info: 'KicsLean.parP_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parP_schedule

end KicsLean
