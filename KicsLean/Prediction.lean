import KicsLean.DeliveryPolicy
import KicsLean.LocalDiscovery
theorem CleapLibraryModule.KicsLean.Prediction.runtime : True := trivial

/-!
# KicsLean.Prediction: predicting delivery from a derivation (after K2, W8)

doc/REVIEW-K2-DESIGN.md W8 (Astra's review of step K2, accepted 17 December).

H8 (`backward_sufficient`) bounds the credit a *known path of the pruned tree* needs. A client
that predicts a run does not have that path: it has a joint derivation, a path of the *unpruned*
tree on which every branch holds. Here the prediction starts from the derivation alone:

* `JEdges`: a joint path that records, at each edge, a bound `k` on the node's children and a bound
  `c` on the fee of the child taken. It mentions neither `keptP` nor credit;
* `JEdges.toEdgePath`: from a node of the pruned search at the path's start, the pruned search
  keeps the whole path (a holding branch is never refuted), and the kept path has the same edges;
* `predicted_delivery`: under branching bound `A`, a round with node budget `width A d` and credit
  `reqBack es L` answers the derivation's leaf with credit at least `L`, for any fee policy and any
  solver;
* `JPath.toJEdges`, `predicted_delivery_capped`: a joint path of depth `d` under a policy capped
  by `cap` has the uniform edges `(A, cap)`, so the forward bound of `delivery_stage` follows
  (`reqBack_le_forward_of_le`); exact edges give less.
-/

namespace KicsLean

open Linear

section Edges

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (t : α) (σ : Valuation) (pol : FeePolicy)

/-- **A joint path with its edges**: as `JPath`, and each step records `k`, a bound on the node's
children, and `c`, a bound on what the policy may take from the child. -/
inductive JEdges : Branch → List (Nat × Nat) → Branch → Prop
  | nil {b : Branch} : b.Valid S → b.Holds S σ → JEdges b [] b
  | step {b b₁ b' : Branch} {k c : Nat} {es : List (Nat × Nat)} : b.Valid S → b.Holds S σ →
      b₁ ∈ bchildren S b (BranchProbe.bprobe b t) →
      (bchildren S b (BranchProbe.bprobe b t)).length ≤ k → (∀ s, fee pol b₁ s ≤ c) →
      JEdges b₁ es b' → JEdges b ((k, c) :: es) b'

variable {S t σ pol}

theorem JEdges.holds_start {b b' : Branch} {es : List (Nat × Nat)}
    (h : JEdges S t σ pol b es b') : b.Holds S σ := by
  cases h with
  | nil _ hh => exact hh
  | step _ hh _ _ _ _ => exact hh

theorem JEdges.valid_start {b b' : Branch} {es : List (Nat × Nat)}
    (h : JEdges S t σ pol b es b') : b.Valid S := by
  cases h with
  | nil hv _ => exact hv
  | step hv _ _ _ _ _ => exact hv

/-- Forgetting the edges gives the joint path. -/
theorem JEdges.toJPath {b b' : Branch} {es : List (Nat × Nat)}
    (h : JEdges S t σ pol b es b') : JPath S t σ b es.length b' := by
  induction h with
  | nil hv hh => exact .nil hv hh
  | step hv hh hc _ _ _ ih => exact .step hv hh hc ih

/-- A policy capped by `cap` takes at most `cap` from any child. -/
theorem fee_le_of_capped {cap : Nat} (hc : pol.Capped cap) (b : Branch) (s : Nat) :
    fee pol b s ≤ cap := by
  unfold fee
  split
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.min_le_left _ _) (hc s)

/-- Under branching bound `A` and a policy capped by `cap`, a joint path of depth `d` has the
uniform edges `(A, cap)`. -/
theorem JPath.toJEdges {A cap : Nat} (hA : BBranching S t A) (hc : pol.Capped cap) {b b' : Branch}
    {d : Nat} (h : JPath S t σ b d b') : JEdges S t σ pol b (List.replicate d (A, cap)) b' := by
  induction h with
  | nil hv hh => exact .nil hv hh
  | step hv hh hch _ ih => exact .step hv hh hch (hA _) (fee_le_of_capped hc _) ih

end Edges

/-! ## The pruned search keeps a joint path -/

section Keep

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict) (pol : FeePolicy)
  (t : α) {σ : Valuation}

theorem keptP_length_le {A : Nat} (hA : BBranching S t A) (n : Branch × Nat) :
    (keptP S solver pol t n).length ≤ A := by
  have h : ∀ (kids : List Branch) (ss : List Nat), (prune S solver pol kids ss).1.length ≤ kids.length := by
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

/-- **The kept path**: from a node of level `i` of the pruned tree at the start of a joint path,
the pruned tree keeps the path's end at level `i + d`, along a path with the same edges. -/
theorem JEdges.toEdgePath {root : Branch × Nat} :
    ∀ {b b' : Branch} {es : List (Nat × Nat)}, JEdges S t σ pol b es b' → ∀ (i c : Nat),
      (b, c) ∈ glevels (keptP S solver pol t) root i →
      ∃ k, (b', k) ∈ glevels (keptP S solver pol t) root (i + es.length) ∧
        EdgePath S solver pol t (b, c) (b', k) es := by
  intro b b' es h
  induction h with
  | nil _ _ => exact fun i c hm => ⟨c, hm, .nil⟩
  | @step b b₁ b' k c es _ _ hc hk hf hj ih =>
    intro i c₀ hm
    obtain ⟨c₁, hc₁⟩ := prune_keep S solver pol _ (split c₀ (bchildren S b (BranchProbe.bprobe b t)).length)
      (by rw [split_length]; exact Nat.le_refl _) b₁ hc
      (refute_false_of_holds S solver hj.valid_start hj.holds_start)
    have hm₁ : (b₁, c₁) ∈ glevels (keptP S solver pol t) root (i + 1) :=
      List.mem_flatMap.mpr ⟨(b, c₀), hm, hc₁⟩
    obtain ⟨k', hk', hp⟩ := ih (i + 1) c₁ hm₁
    refine ⟨k', ?_, .step hk hc₁ hf hp⟩
    have e : i + (es.length + 1) = i + 1 + es.length := by omega
    simp only [List.length_cons, e]
    exact hk'

theorem grecAll_answers_monoP : ∀ (L : List (Branch × Nat)) (r : PResult α)
    {x : BAnswer α × Nat}, x ∈ r.answers → x ∈ (grecAll (pvisit S solver pol t) L r).answers
  | [], _, _, hx => hx
  | n :: L, r, _, hx => grecAll_answers_monoP L _ (pvisit_answers_mono S solver pol t n r hx)

theorem grecAll_answersP : ∀ (L : List (Branch × Nat)) (r : PResult α) {n : Branch × Nat} {v : α},
    n ∈ L → BranchProbe.bprobe n.1 t = .value v →
    (⟨v, n.1⟩, n.2) ∈ (grecAll (pvisit S solver pol t) L r).answers
  | [], _, _, _, h, _ => by cases h
  | m :: L, r, n, v, hn, hv => by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact grecAll_answers_monoP S solver pol t L _
        (by rw [pvisit_eq]; show _ ∈ (precord S n r _).answers; rw [hv]; simp [precord])
    · exact grecAll_answersP L _ hn hv

theorem gbfs_answers_monoP (k : Nat) (F B : List (Branch × Nat)) (r : PResult α)
    {x : BAnswer α × Nat} (hx : x ∈ r.answers) :
    x ∈ (gbfs (pvisit S solver pol t) pcut k F B r).answers :=
  gbfs_inv (pvisit S solver pol t) pcut (fun _ => True) (fun r => x ∈ r.answers)
    (fun n r _ h => ⟨pvisit_answers_mono S solver pol t n r h, fun _ _ => trivial⟩)
    (fun _ h => h) k F B r (fun _ _ => trivial) hx

/-! ## W8: the prediction -/

/-- **W8, predicted delivery.** Under branching bound `A`, a joint path from the root with edges
`es` to a leaf whose probe is the value `v` is answered by the pruned round with credit at least
`reqBack es L` and node budget at least `width A es.length`, with leaf credit at least `L`, for
any fee policy and any solver. The hypotheses mention the derivation only, not the pruned tree. -/
theorem predicted_delivery {A : Nat} (hA : BBranching S t A) {es : List (Nat × Nat)} {b : Branch}
    {v : α} (hJ : JEdges S t σ pol Branch.root es b) (hv : BranchProbe.bprobe b t = .value v)
    {L credit budget : Nat} (hL : reqBack es L ≤ credit) (hb : width A es.length ≤ budget) :
    ∃ k, (⟨v, b⟩, k) ∈ (pbfs S solver pol t credit budget).answers ∧ L ≤ k := by
  have hch : ∀ n r, (pvisit S solver pol t n r).1 = keptP S solver pol t n :=
    pvisit_fstP S solver pol t
  obtain ⟨k, hk, hp⟩ := hJ.toEdgePath S solver pol t (root := (Branch.root, credit)) 0 credit
    (by simp [glevels])
  have hc := gcount_le_width (keptP_length_le S solver pol t hA) (Branch.root, credit) es.length
  obtain ⟨Ls, hLs, heq⟩ := gbfs_levels_state (visit := pvisit S solver pol t) pcut hch
    (Branch.root, credit) es.length
    (budget - gcount (keptP S solver pol t) (Branch.root, credit) es.length)
    ⟨[], Flags.none, [], 0, 0, 0⟩
  refine ⟨k, ?_, backward_sufficient S solver pol t hp hL⟩
  unfold pbfs
  rw [show budget = budget - gcount (keptP S solver pol t) (Branch.root, credit) es.length +
    gcount (keptP S solver pol t) (Branch.root, credit) es.length by omega, heq]
  exact gbfs_answers_monoP S solver pol t _ _ _ _
    (grecAll_answersP S solver pol t Ls _ (hLs es.length (Nat.le_refl _) _ (by simpa using hk)) hv)

/-- **The forward bound from a derivation**: under a policy capped by `cap`, a joint derivation
of depth `d` is answered with leaf credit at least `L` once the credit is at least
`(L + d * cap) * A ^ d`. -/
theorem predicted_delivery_capped {A cap : Nat} (hA1 : 1 ≤ A) (hA : BBranching S t A)
    (hc : pol.Capped cap) {d : Nat} {b : Branch} {v : α} (hD : JDerivation S t σ d b v)
    {L credit budget : Nat} (hL : (L + d * cap) * A ^ d ≤ credit) (hb : width A d ≤ budget) :
    ∃ k, (⟨v, b⟩, k) ∈ (pbfs S solver pol t credit budget).answers ∧ L ≤ k := by
  have hJ := hD.1.toJEdges hA hc
  have hfw := reqBack_le_forward_of_le (L := L) hA1
    (es := List.replicate d (A, cap)) (c := cap) (by
      intro e he
      rw [(List.eq_of_mem_replicate he)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
  simp only [List.length_replicate] at hfw
  exact predicted_delivery S solver pol t hA hJ hD.2 (Nat.le_trans hfw hL)
    (by simpa using hb)

end Keep

/-! ## Axiom pins -/

/-- info: 'KicsLean.JPath.toJEdges' depends on axioms: [propext] -/
#guard_msgs in #print axioms JPath.toJEdges

/-- info: 'KicsLean.JEdges.toEdgePath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JEdges.toEdgePath

/-- info: 'KicsLean.predicted_delivery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms predicted_delivery

/-- info: 'KicsLean.predicted_delivery_capped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms predicted_delivery_capped

end KicsLean
