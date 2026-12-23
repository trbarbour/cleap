import KicsLean.RefSolver
import KicsLean.SolverProgress
import KicsLean.FairDiscovery
theorem CleapLibraryModule.KicsLean.LocalDiscovery.runtime : True := trivial

/-!
# KicsLean.LocalDiscovery: a finite joint derivation is answered from some stage on (step K2, A2)

doc/TASK-K2.md W4–W6, H4–H6; doc/DESIGN.md L19, D40, Q20.

Coverage from an exhaustive last round (`searchPStages_complete`) cannot show convergence when an
infinite sibling keeps every round from being exhaustive. This module proves convergence locally,
from one finite derivation:

* **A joint derivation** (`JPath`, `JDerivation`): a path of branches from the root, each a child
  of the one before in the unpruned branch tree and each holding under one coherent, well-typed
  valuation `σ`, ending at a branch whose probe is a value.
* **The engine visits level by level** (`gbfs_levels`): a breadth-first run whose children do not
  depend on the result so far, given budget for every node up to depth `d`, visits each of them.
* **H4, local discovery** (`local_discovery`): under bounded branching, the pruned round with node
  budget `width A d` answers the derivation's leaf with some credit `k`, and a credit path of
  depth `d` leads to it. Certified pruning never drops a branch that holds under `σ`
  (`refute_sound`), so the path survives. No exhaustive round is assumed. The derivation survives
  more fuel (`JDerivation.mono`).
* **H5, the combined theorem** (`witnessed_of_derivation`): with the reference solver at a radius
  that reaches a model of the leaf's store, the round answers the leaf with a witnessed candidate
  from an explicit stage on: nodes `width A d`, credit `(refFuel r Γ + d * slice) * A ^ d`, fuel `n`,
  radius `r`. The threshold is the leaf's store's, fixed for a fixed derivation (W5). No progress
  hypothesis is left: the staged law (`refSolverC_staged`) is proved.
-/

namespace KicsLean

open Linear

/-! ## The engine, level by level -/

section Levels

variable {ν ρ : Type} (visit : ν → ρ → List ν × ρ) (cutF : ρ → ρ) (ch : ν → List ν)

/-- The record of a list of nodes, in order. -/
def grecAll : List ν → ρ → ρ
  | [], r => r
  | n :: ns, r => grecAll ns (visit n r).2

/-- The nodes at depth `d` below `root`. -/
def glevels (root : ν) : Nat → List ν
  | 0 => [root]
  | d + 1 => (glevels root d).flatMap ch

/-- The number of nodes at depth at most `d`. -/
def gcount (root : ν) : Nat → Nat
  | 0 => 1
  | d + 1 => gcount root d + (glevels ch root (d + 1)).length

variable {visit ch}

omit ch in
theorem gbfs_nil_front (b : Nat) (back : List ν) (r : ρ) :
    gbfs visit cutF b [] back r = gbfs visit cutF b back.reverse [] r := by
  cases b with
  | zero =>
    cases back with
    | nil => rfl
    | cons n back =>
      cases h : (n :: back).reverse with
      | nil => simp at h
      | cons m front => rfl
  | succ b =>
    cases h : back.reverse with
    | nil =>
      have : back = [] := List.reverse_eq_nil_iff.mp h
      subst this; rfl
    | cons n front =>
      simp only [gbfs, h, List.append_nil]

theorem gbfs_front (hch : ∀ n r, (visit n r).1 = ch n) :
    ∀ (xs : List ν) (b : Nat) (back : List ν) (r : ρ),
      gbfs visit cutF (b + xs.length) xs back r =
        gbfs visit cutF b [] ((xs.flatMap ch).reverse ++ back) (grecAll visit xs r)
  | [], b, back, r => by simp [grecAll]
  | n :: xs, b, back, r => by
    rw [show b + (n :: xs).length = (b + xs.length) + 1 by simp; omega]
    simp only [gbfs]
    rw [gbfs_front hch xs b, hch]
    simp [grecAll, List.flatMap_cons, List.reverse_append, List.append_assoc]

theorem grecAll_append : ∀ (xs ys : List ν) (r : ρ),
    grecAll visit (xs ++ ys) r = grecAll visit ys (grecAll visit xs r)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => grecAll_append xs ys _

/-- **Level by level.** After budget for every node up to depth `d`, the queue is the next level
and the result is the record of a list containing every node up to depth `d`. -/
theorem gbfs_levels_state (hch : ∀ n r, (visit n r).1 = ch n) (root : ν) :
    ∀ (d b : Nat) (r : ρ), ∃ L : List ν, (∀ j, j ≤ d → ∀ x ∈ glevels ch root j, x ∈ L) ∧
      gbfs visit cutF (b + gcount ch root d) [root] [] r =
        gbfs visit cutF b (glevels ch root (d + 1)) [] (grecAll visit L r)
  | 0, b, r => by
    refine ⟨[root], fun j hj x hx => ?_, ?_⟩
    · have : j = 0 := Nat.le_zero.mp hj
      subst this; exact hx
    · show gbfs visit cutF (b + [root].length) [root] [] r = _
      rw [gbfs_front cutF hch, gbfs_nil_front]
      simp [glevels]
  | d + 1, b, r => by
    obtain ⟨L, hL, heq⟩ := gbfs_levels_state hch root d (b + (glevels ch root (d + 1)).length) r
    refine ⟨L ++ glevels ch root (d + 1), fun j hj x hx => ?_, ?_⟩
    · rcases Nat.lt_or_ge j (d + 1) with h | h
      · exact List.mem_append_left _ (hL j (Nat.le_of_lt_succ h) x hx)
      · have : j = d + 1 := Nat.le_antisymm hj h
        subst this
        exact List.mem_append_right _ hx
    · have : b + gcount ch root (d + 1) = b + (glevels ch root (d + 1)).length + gcount ch root d := by
        simp only [gcount]; omega
      rw [this, heq, gbfs_front cutF hch, gbfs_nil_front, grecAll_append]
      simp [glevels]

theorem glevels_length_le {A : Nat} (hA : ∀ n, (ch n).length ≤ A) (root : ν) :
    ∀ j, (glevels ch root j).length ≤ A ^ j
  | 0 => by simp [glevels]
  | j + 1 => by
    simp only [glevels]
    have ih := glevels_length_le hA root j
    have h : ∀ xs : List ν, (xs.flatMap ch).length ≤ A * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hA x; rw [Nat.mul_succ]; omega
    rw [Nat.pow_succ]
    calc _ ≤ A * (glevels ch root j).length := h _
      _ ≤ A * A ^ j := Nat.mul_le_mul_left _ ih
      _ = A ^ j * A := Nat.mul_comm _ _

/-- The budget the nodes up to depth `d` need under branching at most `A`. -/
theorem gcount_le_width {A : Nat} (hA : ∀ n, (ch n).length ≤ A) (root : ν) :
    ∀ d, gcount ch root d ≤ width A d
  | 0 => by simp [gcount, width]
  | d + 1 => by
    simp only [gcount]
    rw [width_succ]
    exact Nat.add_le_add (gcount_le_width hA root d) (glevels_length_le hA root (d + 1))

end Levels

/-! ## Joint derivations -/

section Joint

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (t : α) (σ : Valuation)

/-- **A path of a joint derivation**: from `b` to `b'` in `d` steps of the unpruned branch tree,
each branch valid and holding under `σ`. -/
inductive JPath : Branch → Nat → Branch → Prop
  | nil {b : Branch} : b.Valid S → b.Holds S σ → JPath b 0 b
  | step {b b₁ b' : Branch} {d : Nat} : b.Valid S → b.Holds S σ →
      b₁ ∈ bchildren S b (BranchProbe.bprobe b t) → JPath b₁ d b' → JPath b (d + 1) b'

/-- **A finite successful joint derivation** of depth `d`: a path from the root to a branch whose
probe is the value `v`. -/
def JDerivation (d : Nat) (b : Branch) (v : α) : Prop :=
  JPath S t σ Branch.root d b ∧ BranchProbe.bprobe b t = .value v

/-- Bounded branching of the branch tree (Q20): every branch has at most `A` children. -/
def BBranching (A : Nat) : Prop := ∀ b : Branch, (bchildren S b (BranchProbe.bprobe b t)).length ≤ A

theorem JPath.holds_end {b b' : Branch} {d : Nat} (h : JPath S t σ b d b') : b'.Holds S σ := by
  induction h with
  | nil _ hh => exact hh
  | step _ _ _ _ ih => exact ih

end Joint

/-- **Persistence** (W4): a joint derivation at fuel `n` is one at every fuel `m ≥ n`, for a program
whose branch probes refine with fuel. A step leaves a branch with children, so its probe is not a
cut, and the leaf's probe is a value. -/
theorem JPath.mono {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] {S : TypingCtx} {σ : Valuation}
    {t t' : α} (hle : ApproxOrder.le t t') {b b' : Branch} {d : Nat} (h : JPath S t σ b d b') :
    JPath S t' σ b d b' := by
  induction h with
  | nil hv hh => exact .nil hv hh
  | @step b b₁ b' d hv hh hc _ ih =>
    refine .step hv hh ?_ ih
    rcases LawfulBProbe.bprobe_approx (β := β) b hle with hcut | heq
    · rw [hcut] at hc; simp [bchildren] at hc
    · rw [heq]; exact hc

theorem JDerivation.mono {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] {S : TypingCtx}
    {σ : Valuation} {t t' : α} (hle : ApproxOrder.le t t') {d : Nat} {b : Branch} {v : α}
    (h : JDerivation S t σ d b v) : JDerivation S t' σ d b v := by
  refine ⟨h.1.mono hle, ?_⟩
  rcases LawfulBProbe.bprobe_approx (β := β) b hle with hcut | heq
  · rw [h.2] at hcut; cases hcut
  · rw [heq]; exact h.2

/-! ## H4: local discovery -/

section Discovery

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat)
  (t : α) {σ : Valuation}

theorem kept_length_le {A : Nat} (hA : BBranching S t A) (n : Branch × Nat) :
    (kept S solver slice t n).length ≤ A := by
  have h : ∀ (kids : List Branch) (ss : List Nat), (prune S solver slice kids ss).1.length ≤ kids.length := by
    intro kids
    induction kids with
    | nil => intro ss; simp [prune]
    | cons b bs ih =>
      intro ss
      cases ss with
      | nil => simp [prune]
      | cons s ss =>
        simp only [prune]
        have := ih ss
        split <;> simp <;> omega
  exact Nat.le_trans (h _ _) (hA n.1)

/-- A branch that holds under `σ` is never refuted, at any fuel. -/
theorem refute_false_of_holds {b : Branch} (hV : b.Valid S) (h : b.Holds S σ) :
    ∀ f, refute S solver f b = false :=
  fun f => by
    cases hr : refute S solver f b
    · rfl
    · exact absurd h.atoms (refute_sound S solver hr hV h.coherent h.sat)

/-- The kept child that a holding child becomes. -/
theorem kept_of_holds {n : Branch × Nat} {b₁ : Branch}
    (hc : b₁ ∈ bchildren S n.1 (BranchProbe.bprobe n.1 t)) (hV : b₁.Valid S) (hh : b₁.Holds S σ) :
    ∃ c, (b₁, c) ∈ kept S solver slice t n :=
  prune_keep S solver slice _ _ (by rw [split_length]; exact Nat.le_refl _) b₁ hc
    (refute_false_of_holds S solver hV hh)

/-- Along a joint path, the pruned tree keeps every branch, at the matching depth, with a credit
path to it. -/
theorem JPath.toKept {A : Nat} (hA : BBranching S t A) {root : Branch × Nat} :
    ∀ {b b' : Branch} {d : Nat}, JPath S t σ b d b' → ∀ (i c : Nat),
      (b, c) ∈ glevels (KicsLean.kept S solver slice t) root i →
      ∃ k m, (b', k) ∈ glevels (KicsLean.kept S solver slice t) root (i + d) ∧
        CreditPath S solver slice t A (b, c) (b', k) d m ∧ m ≤ d := by
  intro b b' d h
  induction h with
  | nil _ _ => exact fun i c hm => ⟨c, 0, hm, .nil, Nat.le_refl _⟩
  | @step b b₁ b' d _ _ hc hj ih =>
    intro i c hm
    obtain ⟨c₁, hc₁⟩ := kept_of_holds S solver slice t (n := (b, c)) hc
      (match hj with
        | .nil hv _ => hv
        | .step hv _ _ _ => hv)
      (match hj with
        | .nil _ hh => hh
        | .step _ hh _ _ => hh)
    have hm₁ : (b₁, c₁) ∈ glevels (KicsLean.kept S solver slice t) root (i + 1) :=
      List.mem_flatMap.mpr ⟨(b, c), hm, hc₁⟩
    obtain ⟨k, m, hk, hp, hmd⟩ := ih (i + 1) c₁ hm₁
    refine ⟨k, m + if b₁.log.isEmpty then 0 else 1, by rw [Nat.add_assoc, Nat.add_comm 1 d] at hk; exact hk,
      .step (hA b) hc₁ hp, ?_⟩
    split <;> omega

/-- Answers of a pruned round persist through the engine. -/
theorem gbfs_answers_mono (k : Nat) (F B : List (Branch × Nat)) (r : PResult α)
    {x : BAnswer α × Nat} (hx : x ∈ r.answers) :
    x ∈ (gbfs (pvisit S solver slice t) pcut k F B r).answers :=
  gbfs_inv (pvisit S solver slice t) pcut (fun _ => True) (fun r => x ∈ r.answers)
    (fun n r _ h => ⟨pvisit_answers_mono S solver slice t n r h, fun _ _ => trivial⟩)
    (fun _ h => h) k F B r (fun _ _ => trivial) hx

theorem grecAll_answers_mono : ∀ (L : List (Branch × Nat)) (r : PResult α)
    {x : BAnswer α × Nat}, x ∈ r.answers → x ∈ (grecAll (pvisit S solver slice t) L r).answers
  | [], _, _, hx => hx
  | n :: L, r, _, hx => grecAll_answers_mono L _ (pvisit_answers_mono S solver slice t n r hx)

theorem grecAll_answers : ∀ (L : List (Branch × Nat)) (r : PResult α) {n : Branch × Nat} {v : α},
    n ∈ L → BranchProbe.bprobe n.1 t = .value v →
    (⟨v, n.1⟩, n.2) ∈ (grecAll (pvisit S solver slice t) L r).answers
  | [], _, _, _, h, _ => by cases h
  | m :: L, r, n, v, hn, hv => by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact grecAll_answers_mono S solver slice t L _
        (by rw [pvisit_eq]; show _ ∈ (precord S n r _).answers; rw [hv]; simp [precord])
    · exact grecAll_answers L _ hn hv

/-- **H4, local discovery** (W4). Under bounded branching by `A`, a joint derivation of depth `d`
is answered by every pruned round with node budget at least `width A d`, whatever the solver and
the credit: its leaf comes with some credit `k`, reached from the root along a credit path of
depth `d` with at most `d` charges. No exhaustive round is assumed. -/
theorem local_discovery {A : Nat} (hA : BBranching S t A) {d : Nat} {b : Branch} {v : α}
    (hD : JDerivation S t σ d b v) (credit : Nat) {budget : Nat} (hb : width A d ≤ budget) :
    ∃ k m, (⟨v, b⟩, k) ∈ (pbfs S solver slice t credit budget).answers ∧
      CreditPath S solver slice t A (Branch.root, credit) (b, k) d m ∧ m ≤ d := by
  have hch : ∀ n r, (pvisit S solver slice t n r).1 = kept S solver slice t n :=
    pvisit_fst S solver slice t
  obtain ⟨k, m, hk, hp, hmd⟩ := hD.1.toKept S solver slice t hA (root := (Branch.root, credit)) 0 credit
    (by simp [glevels])
  have hc := gcount_le_width (kept_length_le S solver slice t hA) (Branch.root, credit) d
  obtain ⟨L, hL, heq⟩ := gbfs_levels_state (visit := pvisit S solver slice t) pcut hch
    (Branch.root, credit) d (budget - gcount (kept S solver slice t) (Branch.root, credit) d)
    ⟨[], Flags.none, [], 0, 0, 0⟩
  refine ⟨k, m, ?_, hp, hmd⟩
  unfold pbfs
  rw [show budget = budget - gcount (kept S solver slice t) (Branch.root, credit) d +
    gcount (kept S solver slice t) (Branch.root, credit) d by omega, heq]
  exact gbfs_answers_mono S solver slice t _ _ _ _
    (grecAll_answers S solver slice t L _ (hL d (Nat.le_refl _) _ (by simpa using hk)) hD.2)

end Discovery

/-! ## H5: the combined theorem, with the reference solver -/

section Combined

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

/-- **H5** (W6), for one round. A joint derivation of depth `d` under bounded branching by `A`,
whose leaf has the exact store `E` and a non-empty log, gives a witnessed candidate on the leaf's
branch (which holds under `σ`, so the candidate covers the derivation's solution) in every round
of the reference solver, with any closer, whose node budget is at least `width A d`, whose radius
`r` reaches a model `ρ` of the leaf's store, and whose credit is at least
`(refFuel r Γ + d * slice) * A ^ d` for that store `Γ`. The witness need not be `ρ` or `σ`. -/
theorem witnessed_of_derivation (closer : List Atom → Option Comb) (slice : Nat) {t : α}
    {σ : Valuation} {A d : Nat} (hA : BBranching S t A) {b : Branch} {v : α}
    (hD : JDerivation S t σ d b v) (hne : b.log.isEmpty = false) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) {ρ : Nat → Int}
    (hρ : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) {r : Nat}
    (hr : ∀ i < storeWidth (E.atoms ++ b.clog.toAtoms), (ρ i).natAbs ≤ r) {credit budget : Nat}
    (hb : width A d ≤ budget)
    (hc : (refFuel r (E.atoms ++ b.clog.toAtoms) + d * slice) * A ^ d ≤ credit) :
    ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈ (searchP S (refSolverC closer r) credit slice t budget).candidates ∧
      b.Holds S σ := by
  obtain ⟨k, mc, hx, hp, hmd⟩ := local_discovery S (refSolverC closer r) slice t hA hD credit hb
  have hk : refFuel r (E.atoms ++ b.clog.toAtoms) ≤ k := by
    have hd := delivery S (refSolverC closer r) slice t hp
    simp only at hd
    rcases Nat.eq_zero_or_pos (A ^ d) with h0 | hpos
    · cases hp with
      | nil => simp at h0
      | step hA' h₁ _ =>
        have hA0 : A = 0 := by
          rcases Nat.eq_zero_or_pos A with e | e
          · exact e
          · exact absurd h0 (Nat.ne_of_gt (Nat.pow_pos e))
        rw [hA0] at hA'
        have e : (bchildren S Branch.root (BranchProbe.bprobe Branch.root t)).length = 0 :=
          Nat.le_zero.mp hA'
        simp [kept, keptP, e, split, prune] at h₁
    · have h1 : (refFuel r (E.atoms ++ b.clog.toAtoms) + mc * slice) * A ^ d ≤ credit :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ hmd) _)) hc
      have : refFuel r (E.atoms ++ b.clog.toAtoms) + mc * slice ≤ credit / A ^ d :=
        (Nat.le_div_iff_mul_le hpos).mpr h1
      omega
  obtain ⟨m, hm⟩ := refSolverC_staged closer hρ hr k hk
  refine ⟨b.log.expand b.map m, mem_searchP_of (refSolverC closer r) slice hx ?_, hD.1.holds_end⟩
  unfold leafLabel
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true), hE]
  simp only
  rw [ite_eq_right (by rw [all_closed_false_of_model hm]; exact Bool.false_ne_true), hm]

end Combined


/-! ## A branch that never ends keeps every round from being exhaustive -/

section Cut

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (t : α)

/-- **A path to a cut** through children with empty logs (which no check refutes). -/
inductive CutPath : Branch → Prop
  | here {b : Branch} : BranchProbe.bprobe b t = .cut → CutPath b
  | step {b b₁ : Branch} : b₁ ∈ bchildren S b (BranchProbe.bprobe b t) → b₁.log = [] →
      CutPath b₁ → CutPath b

/-- **No exhaustive round** (H6, first half). If a cut is reachable from the root, every pruned
round, at every credit, slice and node budget, either meets the cut (a narrowing cut), runs out of
nodes, or refuses a probe: it is never exhaustive. -/
theorem not_exhaustive_of_cutPath (h : CutPath S t Branch.root) (solver : List Atom → Verdict)
    (credit slice budget : Nat) : (searchP S solver credit slice t budget).exhaustive = false := by
  let I : Branch × Nat → Prop := fun n => CutPath S t n.1
  let M : PResult α → Prop := fun r => r.flags.narrowingCut = true
  let Bad : PResult α → Prop := fun r => r.flags.budgetCut = true ∨ r.refused ≠ []
  have hcov := gbfs_covers (pvisit S solver slice t) pcut I M Bad
    (fun n r hm => pvisit_narrowingCut S solver slice t n r hm)
    (fun r hm => hm)
    (fun n r hb => by
      rcases hb with hb | hb
      · exact .inl (by rw [pvisit_budgetCut]; exact hb)
      · refine .inr fun he => ?_
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hb
        have := pvisit_refused_mono S solver slice t n r hg
        rw [he] at this; cases this)
    (fun r => .inl rfl)
    (fun n r hn => by
      cases hn with
      | here hc => exact .inl (pvisit_cut S solver slice t n r hc)
      | step hc hl hp =>
        refine .inr (.inl ?_)
        obtain ⟨c, hc'⟩ := prune_keep S solver slice _
          (split n.2 (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length)
          (by rw [split_length]; exact Nat.le_refl _) _ hc (fun f => by unfold refute; rw [hl]; rfl)
        exact ⟨(_, c), by rw [pvisit_eq]; exact hc', hp⟩)
  simp only [PSearchResult.exhaustive, searchP, Flags.exhaustive, Bool.and_eq_false_iff,
    Bool.not_eq_false', List.isEmpty_eq_false_iff]
  by_cases hb : Bad (pbfs S solver slice t credit budget)
  · rcases hb with hb | hb
    · exact .inl (.inl (.inr hb))
    · exact .inr hb
  · have := hcov budget _ _ _ hb (Branch.root, credit) (by simp) h
    exact .inl (.inl (.inl this))

end Cut

/-! ## Pins -/

/-- info: 'KicsLean.local_discovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms local_discovery
/-- info: 'KicsLean.witnessed_of_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms witnessed_of_derivation
/-- info: 'KicsLean.JDerivation.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms JDerivation.mono
/-- info: 'KicsLean.not_exhaustive_of_cutPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_exhaustive_of_cutPath

end KicsLean
