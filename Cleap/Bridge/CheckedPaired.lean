import Cleap.Bridge.OpenPaired
import Cleap.Tests.Precondition
import Cleap.Tests.SumTo
import Cleap.Source.Checked
open Cleap.Std (N)

/-!
# Cleap.Bridge.CheckedPaired: checked conditionals paired with the source (step N3, D35)

doc/REPORT-N3.md. The source rule of a checked conditional (`Cleap.Source.Derives.checked`)
reads both variables at once and fixes no order. The runtime makes the arguments the condition
mentions known in the *callee's* argument order (D35, `KicsLean.rigidDec2`). This module shows
that this order is operational: it changes the search flags, never the observations.

* `aFreeBFails` (step S3, S3.4, `Cleap.Tests.Precondition`): `a` free, `b` failed,
  `if h : b ≤ a then subP a b h else failed`. The callee takes `a` first, so the runtime narrows
  the free `a` before it meets the failed `b`: no answer, and no search is exhaustive.
* `afbF`: the same with `subQ b a`, whose first argument is `b`: the failed `b` ends the run at
  once, and the search is exhaustive and empty.
* **`afbf_paired`, `afbF_paired`.** Both pair with the one source term `afbfT`, which has no
  observation; **`d35_order_operational`** states that and the two flags together.
* **`twoMinusOne_paired`.** `2 − 1` with ground arguments observes exactly `1` and answers
  exactly `1`.
-/

namespace Cleap.Bridge

namespace CheckedPaired

open Cleap.Tests
open Cleap.Tests.Rigid (toNat)
open Cleap.Tests.Precondition (subP prog)
open Cleap.Source (Obs Val)
open Cleap.Source.Checked (afbfT twoMinusOneT afbf_obs twoMinusOne_obs)

/-- `subP` with its arguments in the other order. -/
def subQ (b a : N) (_h : toNat b ≤ toNat a) : N := n (toNat a - toNat b)

/-- The callee takes the failed `b` first. -/
@[logic] def afbF : N :=
  let a : N := free
  let b : N := failed
  if h : toNat b ≤ toNat a then subQ b a h else failed

/-- `2 − 1` on ground arguments. -/
@[logic] def twoMinusOne : N :=
  let a := Precondition.two
  let b : N := .succ .zero
  if h : toNat b ≤ toNat a then subP a b h else failed

/-! ## The reference readings -/

/-- `aFreeBFails` narrows `a`, then fails on `b`, at every fuel. -/
theorem toRef_afbf (m : Nat) (s : KicsLean.Supply) :
    (Precondition.aFreeBFails.L m s).toRef =
      KicsLean.N.L.known m (.hole (Cleap.Supply.idAt 0 s)) (fun _ => KicsLean.NonDet.fail) := by
  have e : Precondition.aFreeBFails.L m s = KicsLean.N.L.known m (.hole (Cleap.Supply.idAt 0 s))
      (fun _ => (KicsLean.NonDet.fail : N.L)) := by
    cases m <;> rfl
  rw [e, KicsLean.NonDetHom.n_known Milestone.toRef_hom]
  congr 1

/-- `afbF` is `fail`, at every fuel. -/
theorem afbF_fail (m : Nat) (s : KicsLean.Supply) : afbF.L m s = KicsLean.NonDet.fail := by
  cases m <;> rfl

/-- `twoMinusOne` is the embedded `1`, at every fuel. -/
theorem twoMinusOne_embed (m : Nat) :
    twoMinusOne.L m = KicsLean.embed (N.succ N.zero) := by
  cases m <;> rfl

/-! ## The target sides -/

theorem afbf_no_answer (v : N) : ¬ KicsLean.answersRaw Precondition.aFreeBFails.R.run v := by
  rintro ⟨m, σ, hσ, hv⟩
  have hv' := OpenAnswer.sem_value hv
  change KicsLean.N.L.sem σ (Precondition.aFreeBFails.L m KicsLean.Supply.root).toRef = _ at hv'
  rw [toRef_afbf] at hv'
  obtain ⟨_, _, h⟩ := KicsLean.N.L.known_sound (R := KicsLean.N.L) (β := Nat) hσ hv'
  exact KicsLean.sem_fail_ne h

theorem afbF_no_answer (v : N) : ¬ KicsLean.answersRaw afbF.R.run v := by
  rintro ⟨m, σ, hσ, hv⟩
  have hv' := OpenAnswer.sem_value hv
  change KicsLean.N.L.sem σ (afbF.L m KicsLean.Supply.root).toRef = _ at hv'
  rw [afbF_fail] at hv'
  exact KicsLean.sem_fail_ne (R := KicsLean.N.L) hv'

theorem twoMinusOne_sem (σ : KicsLean.Valuation) (m : Nat) :
    KicsLean.Semantics.sem σ (twoMinusOne.L m) = .value (N.succ N.zero) := by
  rw [twoMinusOne_embed, OpenAnswer.sem_eq]
  show KicsLean.Sem.map N.L.ofVal (KicsLean.N.L.sem σ (N.L.embed (N.succ N.zero)).toRef) = _
  rw [N.L.embed_toRef, SumTo.sem_ofNat]
  show KicsLean.Sem.value (N.L.ofVal (N.L.toVal (N.succ N.zero))) = _
  rw [N.L.ofVal_toVal]

theorem twoMinusOne_answers (v : N) :
    KicsLean.answersRaw (prog twoMinusOne.L) v ↔ v = N.succ N.zero := by
  constructor
  · rintro ⟨m, σ, _, hv⟩
    have h := (twoMinusOne_sem σ m).symm.trans hv
    injection h with h
    exact h.symm
  · rintro rfl
    exact ⟨0, OpenPaired.σM, OpenPaired.σM_coherent, twoMinusOne_sem _ 0⟩

/-! ## The pairings -/

/-- **`afbf_paired`.** Both sides are empty. -/
theorem afbf_paired : SourceLevelRaw afbfT Faithful.enc Precondition.aFreeBFails.R.run :=
  fun b => iff_of_false (afbf_obs _) (afbf_no_answer b)

/-- **`afbF_paired`.** Both sides are empty. -/
theorem afbF_paired : SourceLevelRaw afbfT Faithful.enc afbF.R.run :=
  fun b => iff_of_false (afbf_obs _) (afbF_no_answer b)

/-- **`d35_order_operational`.** The two programs pair with the same source term, so they have
the same observations, but only the one whose callee takes the failed argument first is
exhaustive: the order is operational, the source rule order-free (D35). -/
theorem d35_order_operational :
    SourceLevelRaw afbfT Faithful.enc Precondition.aFreeBFails.R.run ∧ SourceLevelRaw afbfT Faithful.enc afbF.R.run ∧
      (Precondition.aFreeBFails.R.search 4).flags.exhaustive = false ∧ (afbF.R.search 4).flags.exhaustive = true :=
  ⟨afbf_paired, afbF_paired, by decide +kernel, by decide +kernel⟩

-- The flags at other fuels: `aFreeBFails` is never exhaustive, `afbF` always is.
#guard [0, 1, 2, 6].all fun k => !(Precondition.aFreeBFails.R.search k).flags.exhaustive
#guard [0, 1, 2, 6].all fun k => (afbF.R.search k).flags.exhaustive

/-- **`twoMinusOne_paired`.** `2 − 1` observes and answers exactly `1`. -/
theorem twoMinusOne_paired : SourceLevelRaw twoMinusOneT Faithful.enc (prog twoMinusOne.L) := by
  intro b
  show Obs twoMinusOneT (encN b) ↔ _
  rw [twoMinusOne_obs, twoMinusOne_answers]
  exact ⟨fun h => encN_injective h, fun h => h ▸ rfl⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.CheckedPaired.d35_order_operational' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms d35_order_operational

/-- info: 'Cleap.Bridge.CheckedPaired.twoMinusOne_paired' depends on axioms: [propext] -/
#guard_msgs in #print axioms twoMinusOne_paired

end CheckedPaired

end Cleap.Bridge
