import KicsLean.BranchPrune
theorem CleapLibraryModule.KicsLean.BranchReserve.runtime : True := trivial

/-!
# A leaf reserve beside the slice policy (step K1.3)

C6 of doc/TASK-K1.md: a second fee policy, `FeePolicy.reserve slice r`, under which a guard check
may take at most `slice` of what its share holds above `r`; the rest is kept for the leaf. The
slice policy (`FeePolicy.slice`, step C3b) stays the default: a number passed as the policy is
the slice policy.

The pruned search and its theorems are stated once, for any `FeePolicy` (`KicsLean.BranchPrune`),
so the reserve policy has them by instantiation. K7 restates the work account, soundness and
coverage at the reserve policy, so that the trace names them.

* `reserve_fee_le_slice`: the reserve never charges more than the slice;
* `reserve_keeps`: a share of at least `r` keeps at least `r` after its fee;
* `slice_keeps`: under the slice policy a share keeps only what exceeds `slice`, so a share of
  exactly `slice` keeps nothing (the cause of `b6_starved`).

The comparison of the two policies (P1, P2) is in `Cleap/Tests/ReservePolicy.lean` and
doc/reports/REPORT-K1.md.
-/

namespace KicsLean

open Linear

section Fees

variable (sl r : Nat) (b : Branch) (s : Nat)

/-- The reserve never charges more than the slice. -/
theorem reserve_fee_le_slice : fee (FeePolicy.reserve sl r) b s ≤ fee (FeePolicy.slice sl) b s := by
  unfold fee
  split
  · exact Nat.le_refl _
  · show min (min sl (s - r)) s ≤ min sl s
    exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
      Nat.min_le_right _ _⟩

/-- **The leaf reserve.** A share of at least `r` keeps at least `r` after its fee. -/
theorem reserve_keeps (h : r ≤ s) : r ≤ s - fee (FeePolicy.reserve sl r) b s := by
  unfold fee
  split
  · exact Nat.le_trans h (Nat.le_of_eq (Nat.sub_zero s).symm)
  · show r ≤ s - min (min sl (s - r)) s
    have h1 : min (min sl (s - r)) s ≤ s - r :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    omega

/-- Under the slice policy a share keeps only what exceeds the slice: with a non-empty log, a
share of at most `slice` keeps nothing. -/
theorem slice_keeps (hb : b.log.isEmpty = false) (h : s ≤ sl) :
    s - fee (FeePolicy.slice sl) b s = 0 := by
  unfold fee
  rw [hb, ite_eq_right Bool.false_ne_true]
  show s - min sl s = 0
  rw [Nat.min_eq_right h]
  exact Nat.sub_self s

end Fees

/-! ## K7: the reserve policy keeps the work account, soundness and coverage -/

section K7

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx} {solver : List Atom → Verdict}
  {credit sl r : Nat}

/-- **K7, the work account**: under the reserve policy a round spends at most its credit. -/
theorem searchP_reserve_spent_le (t : α) (budget : Nat) :
    (searchP S solver credit (FeePolicy.reserve sl r) t budget).spent ≤ credit :=
  searchP_spent_le t budget

/-- **K7, soundness** under the reserve policy. -/
theorem searchP_reserve_sound {t : α} (budget : Nat) (hG : Simulates.Good [] t)
    (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchP S solver credit (FeePolicy.reserve sl r) t budget).candidates)
    {σ : Valuation} {v : β} (hH : c.answer.branch.Holds S σ) (hI : Instance σ c.answer.value v) :
    BranchTerm.semA σ t = .value v :=
  searchP_sound budget hG ht hc hH hI

/-- **K7, coverage** under the reserve policy. -/
theorem searchP_reserve_covers {t : α} (budget : Nat) (hG : Simulates.Good [] t)
    (ht : TermTyping.Typed S t)
    (hcut : (searchP S solver credit (FeePolicy.reserve sl r) t budget).flags.budgetCut = false)
    (href : (searchP S solver credit (FeePolicy.reserve sl r) t budget).refused = [])
    {σ : Valuation} {v : β} (hσ : Coherent σ) (hs : WellTypedValuation S σ)
    (hv : BranchTerm.semA σ t = .value v) :
    ∃ c ∈ (searchP S solver credit (FeePolicy.reserve sl r) t budget).candidates,
      c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v :=
  searchP_covers budget hG ht hcut href hσ hs hv

/-- **K7, witnesses** under the reserve policy: a witnessed candidate has a satisfying valuation. -/
theorem searchP_reserve_witnessed {t : α} (budget : Nat) (hG : Simulates.Good [] t)
    (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchP S solver credit (FeePolicy.reserve sl r) t budget).candidates)
    {m : List Int} (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v :=
  searchP_witnessed budget hG ht hc hl

end K7

/-- info: 'KicsLean.reserve_fee_le_slice' depends on axioms: [propext] -/
#guard_msgs in #print axioms reserve_fee_le_slice

/-- info: 'KicsLean.reserve_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reserve_keeps

/-- info: 'KicsLean.slice_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms slice_keeps

/-- info: 'KicsLean.searchP_reserve_spent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_reserve_spent_le

/-- info: 'KicsLean.searchP_reserve_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_reserve_sound

/-- info: 'KicsLean.searchP_reserve_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_reserve_covers

/-- info: 'KicsLean.searchP_reserve_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_reserve_witnessed

end KicsLean
