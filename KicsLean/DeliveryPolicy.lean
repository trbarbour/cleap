import KicsLean.BranchReserve
import KicsLean.BranchDelivery
theorem CleapLibraryModule.KicsLean.DeliveryPolicy.runtime : True := trivial

/-!
# KicsLean.DeliveryPolicy: delivery for every capped fee policy, and the backward bound (K2, A3)

doc/TASK-K2.md W7, W8, H7, H8; doc/DESIGN.md D14, D25, L19, Q18.

Step K1 proved delivery for the slice policy (`delivery`, `delivery_stage`). Here:

* **H7** (`deliveryP`): delivery for any `FeePolicy` whose check takes at most `cap` of a share
  (`Capped`): the share at the end of a path of depth `d` with `m` charges is at least
  `credit / A ^ d - m * cap`. The slice policy is capped by its slice (`slice_capped`), the reserve
  by its slice too (`reserve_capped`, which is what `reserve_fee_le_slice` gives). A policy that
  may take the whole share (`FeePolicy.whole`) has no delivery bound: a charged child keeps
  nothing, at any credit (`whole_kept_zero`).
* **W7, W8 after Astra's review** (doc/REVIEW-K2-DESIGN.md): the backward bound on edges that
  differ (`reqBack_mono`, `reqBack_le_forward_of_le`); a cap is sufficient and not necessary
  (`half_keeps`, `half_not_capped`, `parity_no_threshold`, `parity_unbounded`).
* **H8** (`backward_sufficient`): for a known path, the requirement computed backwards from the
  leaf, `r ↦ k * (r + c)` at an edge with `k` children and charge cap `c`, is sufficient. It never
  exceeds the forward bound of `delivery_stage` on a uniform path (`reqBack_le_forward`), and is
  smaller in general: 34 against 44 for two binary charged edges, cap 5, target 1
  (`backward_two_binary`).

The statements of `delivery` and `delivery_stage` are unchanged; they are the slice instance.
-/

namespace KicsLean

open Linear

/-- **A capped policy**: no check takes more than `cap`, whatever the share. -/
def FeePolicy.Capped (pol : FeePolicy) (cap : Nat) : Prop := ∀ s, pol.allow s ≤ cap

theorem slice_capped (slice : Nat) : (FeePolicy.slice slice).Capped slice := fun _ => Nat.le_refl _

theorem reserve_capped (sl r : Nat) : (FeePolicy.reserve sl r).Capped sl := fun _ => Nat.min_le_left _ _

/-- The policy that lets a check take the whole share. -/
def FeePolicy.whole : FeePolicy := ⟨fun s => s⟩

section Prune

variable (S : TypingCtx) (solver : List Atom → Verdict) (pol : FeePolicy)

theorem prune_shareP : ∀ (kids : List Branch) (ss : List Nat),
    ∀ n ∈ (prune S solver pol kids ss).1, ∃ s ∈ ss, n.2 = s - fee pol n.1 s
  | [], _, n, h => by simp [prune] at h
  | _ :: _, [], n, h => by simp [prune] at h
  | b :: bs, s :: ss, n, h => by
    simp only [prune] at h
    split at h
    · obtain ⟨s', hs', he⟩ := prune_shareP bs ss n h
      exact ⟨s', List.mem_cons_of_mem _ hs', he⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨s, List.mem_cons_self .., rfl⟩
      · obtain ⟨s', hs', he⟩ := prune_shareP bs ss n h
        exact ⟨s', List.mem_cons_of_mem _ hs', he⟩

theorem fee_le_cap {cap : Nat} (hc : pol.Capped cap) (b : Branch) (s : Nat) :
    fee pol b s ≤ charge cap b := by
  unfold fee charge
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (Nat.min_le_left _ _) (hc s)

/-- **K1 for a capped policy.** -/
theorem kept_share_geP {cap : Nat} (hc : pol.Capped cap) {kids : List Branch} {c A : Nat}
    (hk : kids.length ≤ A) :
    ∀ n ∈ (prune S solver pol kids (split c kids.length)).1, c / A - charge cap n.1 ≤ n.2 := by
  intro n hn
  obtain ⟨s, hs, he⟩ := prune_shareP S solver pol kids _ n hn
  have h0 : 0 < kids.length := by
    cases kids with
    | nil => simp [prune] at hn
    | cons _ _ => exact Nat.succ_pos _
  rw [he]
  have h1 := split_ge_of_le hk h0 s hs
  have h2 := fee_le_cap pol hc n.1 s
  omega

/-- **No bound without a cap.** Under `whole`, a kept child with a non-empty log keeps nothing. -/
theorem whole_kept_zero : ∀ (kids : List Branch) (ss : List Nat),
    ∀ n ∈ (prune S solver FeePolicy.whole kids ss).1, n.1.log.isEmpty = false → n.2 = 0 := by
  intro kids ss n hn hne
  obtain ⟨s, -, he⟩ := prune_shareP S solver FeePolicy.whole kids ss n hn
  rw [he]
  simp only [fee, hne, Bool.false_eq_true, ite_false, FeePolicy.whole, Nat.min_self, Nat.sub_self]

end Prune

/-! ## H7: delivery along a path, for a capped policy -/

section Path

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β]
  (S : TypingCtx) (solver : List Atom → Verdict) (pol : FeePolicy) (t : α)

-- `keptP`, the kept children of a node under a policy, is in `KicsLean.BranchDelivery` (step E8.6),
-- where `kept` is `keptP` at the slice policy.

theorem pvisit_fstP (n : Branch × Nat) (r : PResult α) :
    (pvisit S solver pol t n r).1 = keptP S solver pol t n := by
  rw [pvisit_eq]; rfl

/-- A path under a policy, as `CreditPath`. -/
inductive CreditPathP (A : Nat) : Branch × Nat → Branch × Nat → Nat → Nat → Prop
  | nil {n : Branch × Nat} : CreditPathP A n n 0 0
  | step {n n₁ n' : Branch × Nat} {d m : Nat} :
      (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length ≤ A → n₁ ∈ keptP S solver pol t n →
      CreditPathP A n₁ n' d m → CreditPathP A n n' (d + 1) (m + if n₁.1.log.isEmpty then 0 else 1)

/-- **H7, delivery for a capped policy** (W7). -/
theorem deliveryP {cap : Nat} (hc : pol.Capped cap) {A : Nat} {n n' : Branch × Nat} {d m : Nat}
    (h : CreditPathP S solver pol t A n n' d m) : n.2 / A ^ d - m * cap ≤ n'.2 := by
  induction h with
  | nil => simp
  | @step n n₁ n' d m hA h₁ _ ih =>
    have k1 := kept_share_geP S solver pol hc hA n₁ h₁
    have hch : charge cap n₁.1 = (if n₁.1.log.isEmpty then 0 else 1) * cap := by
      unfold charge; split <;> simp
    have e : n.2 / A ^ (d + 1) = n.2 / A / A ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have step₁ : n.2 / A / A ^ d - charge cap n₁.1 ≤ n₁.2 / A ^ d := by
      calc n.2 / A / A ^ d - charge cap n₁.1
          ≤ (n.2 / A - charge cap n₁.1) / A ^ d := sub_div_ge _ _ _
        _ ≤ n₁.2 / A ^ d := Nat.div_le_div_right k1
    rw [e, Nat.add_mul]
    rw [hch] at step₁
    omega

/-- A path of the slice policy is a path of `CreditPathP` (the same kept children). -/
theorem CreditPath.toP {slice A : Nat} {n n' : Branch × Nat} {d m : Nat}
    (h : CreditPath S solver slice t A n n' d m) : CreditPathP S solver (FeePolicy.slice slice) t A n n' d m := by
  induction h with
  | nil => exact .nil
  | step hA h₁ _ ih => exact .step hA h₁ ih

/-- `delivery` is the slice instance of `deliveryP`. -/
theorem delivery_of_deliveryP {slice A : Nat} {n n' : Branch × Nat} {d m : Nat}
    (h : CreditPath S solver slice t A n n' d m) : n.2 / A ^ d - m * slice ≤ n'.2 :=
  deliveryP S solver _ t (slice_capped slice) h.toP

/-! ## H8: the backward bound -/

/-- **A path with its edges**: each step records `k`, a bound on the node's children, and `c`, a
bound on what the policy may take from the child kept. -/
inductive EdgePath : Branch × Nat → Branch × Nat → List (Nat × Nat) → Prop
  | nil {n : Branch × Nat} : EdgePath n n []
  | step {n n₁ n' : Branch × Nat} {k c : Nat} {es : List (Nat × Nat)} :
      (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length ≤ k → n₁ ∈ keptP S solver pol t n →
      (∀ s, fee pol n₁.1 s ≤ c) → EdgePath n₁ n' es → EdgePath n n' ((k, c) :: es)

/-- **The requirement computed backwards** from a leaf target `L`: `r ↦ k * (r + c)` per edge. -/
def reqBack : List (Nat × Nat) → Nat → Nat
  | [], L => L
  | (k, c) :: es, L => k * (reqBack es L + c)

/-- **H8, the backward bound is sufficient** (W8). -/
theorem backward_sufficient {n n' : Branch × Nat} {es : List (Nat × Nat)}
    (h : EdgePath S solver pol t n n' es) {L : Nat} (hL : reqBack es L ≤ n.2) : L ≤ n'.2 := by
  induction h with
  | nil => exact hL
  | @step n n₁ n' k c es hk h₁ hc _ ih =>
    apply ih
    simp only [reqBack] at hL
    obtain ⟨s, hs, he⟩ := prune_shareP S solver pol _ _ n₁ h₁
    have hne : 0 < (bchildren S n.1 (BranchProbe.bprobe n.1 t)).length := by
      cases hkids : bchildren S n.1 (BranchProbe.bprobe n.1 t) with
      | nil => simp [keptP, hkids, prune] at h₁
      | cons _ _ => exact Nat.succ_pos _
    have hk0 : 0 < k := Nat.lt_of_lt_of_le hne hk
    have h1 := split_ge_of_le hk hne s hs
    have h2 : reqBack es L + c ≤ n.2 / k := (Nat.le_div_iff_mul_le hk0).mpr (by
      rw [Nat.mul_comm]; exact hL)
    have h3 := hc s
    rw [he]
    omega

end Path

/-- The backward requirement on a uniform path of `d` edges never exceeds the forward bound
`(L + d * c) * A ^ d` of `delivery_stage`, for `A ≥ 1`. -/
theorem reqBack_le_forward {A c L : Nat} (hA : 1 ≤ A) :
    ∀ d, reqBack (List.replicate d (A, c)) L ≤ (L + d * c) * A ^ d
  | 0 => by simp [reqBack]
  | d + 1 => by
    have ih := reqBack_le_forward (c := c) (L := L) hA d
    simp only [List.replicate_succ, reqBack]
    have hp : A ≤ A ^ (d + 1) := by
      have := Nat.pow_le_pow_right hA (Nat.succ_le_succ (Nat.zero_le d))
      simpa using this
    calc A * (reqBack (List.replicate d (A, c)) L + c)
        ≤ A * ((L + d * c) * A ^ d + c) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)
      _ = (L + d * c) * A ^ (d + 1) + c * A := by
          rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm A c]
          rw [Nat.mul_comm A ((L + d * c) * A ^ d), Nat.mul_assoc]
      _ ≤ (L + d * c) * A ^ (d + 1) + c * A ^ (d + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _
      _ = (L + (d + 1) * c) * A ^ (d + 1) := by
          rw [← Nat.add_mul, Nat.succ_mul, Nat.add_assoc]

/-- **H8, the example**: two binary charged edges, cap 5, target 1: 34 backwards, 44 forwards. -/
theorem backward_two_binary :
    reqBack [(2, 5), (2, 5)] 1 = 34 ∧ (1 + 2 * 5) * 2 ^ 2 = 44 := ⟨rfl, rfl⟩

/-! ## W8: edges that differ (Astra's review of K2)

On a path whose edges differ, each bounded by the same maxima `A` and `c`, the backward
requirement still never exceeds the forward bound: the recurrence is monotone in every edge and
in the target (`reqBack_mono`). -/

/-- Two lists of edges of the same length, each edge of the first bounded by the second's. -/
inductive EdgesLe : List (Nat × Nat) → List (Nat × Nat) → Prop
  | nil : EdgesLe [] []
  | cons {k c k' c' : Nat} {es es' : List (Nat × Nat)} :
      k ≤ k' → c ≤ c' → EdgesLe es es' → EdgesLe ((k, c) :: es) ((k', c') :: es')

/-- The backward requirement is monotone in each edge's bounds and in the leaf target. -/
theorem reqBack_mono : ∀ {es es' : List (Nat × Nat)}, EdgesLe es es' →
    ∀ {L L' : Nat}, L ≤ L' → reqBack es L ≤ reqBack es' L'
  | _, _, .nil, _, _, h => h
  | _, _, .cons hk hc hr, _, _, h =>
    Nat.mul_le_mul hk (Nat.add_le_add (reqBack_mono hr h) hc)

theorem edgesLe_replicate {A c : Nat} : ∀ {es : List (Nat × Nat)}, (∀ e ∈ es, e.1 ≤ A ∧ e.2 ≤ c) →
    EdgesLe es (List.replicate es.length (A, c))
  | [], _ => .nil
  | (k, c') :: _, h =>
    have he := h (k, c') (List.mem_cons_self ..)
    .cons he.1 he.2 (edgesLe_replicate fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- **W8, varying edges**: a path whose edges are each bounded by `A` children and charge `c`
needs backwards at most what `delivery_stage` asks forwards. -/
theorem reqBack_le_forward_of_le {A c L : Nat} (hA : 1 ≤ A) {es : List (Nat × Nat)}
    (h : ∀ e ∈ es, e.1 ≤ A ∧ e.2 ≤ c) :
    reqBack es L ≤ (L + es.length * c) * A ^ es.length :=
  Nat.le_trans (reqBack_mono (edgesLe_replicate h) (Nat.le_refl L)) (reqBack_le_forward hA _)

/-! ## W7: a cap is sufficient, not necessary (Astra's review of K2, L24)

What a charged child keeps of a share `s` is `s - min (allow s) s`. The table of the review, row
by row: a capped policy needs `L + c` for `L`; the halving policy needs `2 L` and has no uniform
cap; the whole-share policy delivers nothing; and a policy that consumes every odd share has no
threshold at all, though its residual is unbounded. So a cap stays a convenient sufficient
condition (`deliveryP`) and is not a prerequisite of delivery. No `DeliveryBound` interface is
added: no client computes a threshold for an uncapped policy yet. -/

/-- What a charged check leaves of a share. -/
def FeePolicy.keeps (pol : FeePolicy) (s : Nat) : Nat := s - min (pol.allow s) s

/-- A capped policy: `L + c` suffices for `L`. -/
theorem capped_keeps {pol : FeePolicy} {c : Nat} (hc : pol.Capped c) {L s : Nat} (h : L + c ≤ s) :
    L ≤ pol.keeps s := by
  have := hc s
  unfold FeePolicy.keeps
  omega

/-- **The halving policy**: a check may take half the share, rounded down. -/
def FeePolicy.half : FeePolicy := ⟨fun s => s / 2⟩

/-- `2 L` suffices for `L`. -/
theorem half_keeps {L s : Nat} (h : 2 * L ≤ s) : L ≤ FeePolicy.half.keeps s := by
  show L ≤ s - min (s / 2) s
  omega

/-- The halving policy has no uniform cap. -/
theorem half_not_capped (cap : Nat) : ¬ FeePolicy.half.Capped cap := fun h => by
  have := h (2 * cap + 2)
  have e : FeePolicy.half.allow (2 * cap + 2) = cap + 1 := by
    show (2 * cap + 2) / 2 = cap + 1
    omega
  omega

/-- The whole-share policy leaves nothing. -/
theorem whole_keeps (s : Nat) : FeePolicy.whole.keeps s = 0 := by
  show s - min s s = 0
  rw [Nat.min_self, Nat.sub_self]

/-- **The parity policy**: even shares are left whole, odd ones consumed. -/
def FeePolicy.parity : FeePolicy := ⟨fun s => if s % 2 = 0 then 0 else s⟩

/-- No threshold guarantees the parity policy one unit: above every bound there is a share it
consumes. -/
theorem parity_no_threshold (N : Nat) : ∃ s, N ≤ s ∧ FeePolicy.parity.keeps s = 0 :=
  ⟨2 * N + 1, by omega, by
    show 2 * N + 1 - min (if (2 * N + 1) % 2 = 0 then 0 else 2 * N + 1) (2 * N + 1) = 0
    have e : (2 * N + 1) % 2 = 1 := by omega
    rw [e]
    show 2 * N + 1 - min (2 * N + 1) (2 * N + 1) = 0
    rw [Nat.min_self, Nat.sub_self]⟩

/-- Yet its residual is unbounded. -/
theorem parity_unbounded (N : Nat) : ∃ s, N ≤ FeePolicy.parity.keeps s :=
  ⟨2 * N, by
    show N ≤ 2 * N - min (if (2 * N) % 2 = 0 then 0 else 2 * N) (2 * N)
    have e : (2 * N) % 2 = 0 := by omega
    rw [e]
    show N ≤ 2 * N - min 0 (2 * N)
    rw [Nat.zero_min]
    omega⟩

/-! ## Pins -/

/-- info: 'KicsLean.deliveryP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deliveryP
/-- info: 'KicsLean.backward_sufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms backward_sufficient
/-- info: 'KicsLean.reqBack_le_forward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reqBack_le_forward
/-- info: 'KicsLean.whole_kept_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms whole_kept_zero
/-- info: 'KicsLean.reqBack_le_forward_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reqBack_le_forward_of_le
/-- info: 'KicsLean.half_not_capped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half_not_capped
/-- info: 'KicsLean.parity_no_threshold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parity_no_threshold

end KicsLean
