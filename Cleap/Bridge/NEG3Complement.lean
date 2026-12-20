import Cleap.Bridge.G2Query
import Cleap.Meta.NegClaim

/-!
# Cleap.Bridge.NEG3Complement: what a complement is, on examples (step NEG3; T1–T7, E2–E5)

doc/TASK-NEG3.md. The statements are in `KicsLean/Complement.lean`; the registry is
`Cleap/Meta/NegClaim.lean`. This module instantiates them at the two ends the brief names.

* **NEG3.4, the open predicate (E2, T1).** `G` and `E⁻` constantly false: the empty run is
  negatively sound and covers the rules; refutation completeness is false; the strong claim is false.
* **NEG3.5, a decidable arithmetic complement (E3, E4).** A linear atom over one public number root
  (`x ≤ c` against `x ≥ c + 1`, and `x ≥ c` against `x ≤ c - 1`), complemented by a checked
  procedure (`Lin.compl`): all three claims for every atom. An exact split, and an incomplete
  refutation procedure (`probeRun`, enumeration below a bound) that is sound and not exact.
* **NEG3.6 (E5, T5).** A display with one valid answer, a marked remainder and a rejected bogus
  alternative; it gives no coverage claim.
* **NEG3.1 (T2), D6 (T3)** on `succFree` from `Cleap/Bridge/G1Query.lean`: an undefined value (⊥ inside) is no
  observation; a negative answer about `(2, 4)` doesn't refute existence at `2`.
* **D7 (T4), T6, T7**: a complement of one branch refused as a complement of the union; a run of one
  specification can't be checked against another; a cut beside a witness establishes no absence.
-/

open KicsLean (Valuation ID GTerm)
open KicsLean.NegProjection (Interface Public Rel1)
open KicsLean.Graph (Query CutCause CutEvent RoundReport Gap PosCovers)
open KicsLean.Complement
open Cleap.Bridge.Graph (iface mem_iface_prog Dom canonAt canonAt_root gval_numeral)
open Cleap.Source (Val Total)
open Cleap.Tests.AtomSurface (gn val)
open Cleap.Bridge.G1Query

set_option guard_msgs.diff false

namespace Cleap.Bridge.NEG3Complement

/-! ## One public number root, read as a number -/

/-- The number a ground term spells (successors counted; anything else ends the count). -/
def natOf : GTerm → Nat
  | .app 1 [g] => natOf g + 1
  | _ => 0

theorem natOf_gn : ∀ n, natOf (gn n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (natOf_gn n)

/-- The public number at the root `p`. -/
def xAt (p : List Nat) (σ : Valuation) : Nat := natOf (σ (.prog p))

theorem xAt_agree {p : List Nat} {σ τ : Valuation} (h : (iface p).Agree σ τ) : xAt p σ = xAt p τ :=
  congrArg natOf (h _ (mem_iface_prog p))

/-- A valuation whose every root is the numeral `n`. -/
def vAt (n : Nat) : Valuation := val (fun _ => gn n)

theorem xAt_vAt (p : List Nat) (n : Nat) : xAt p (vAt n) = n := natOf_gn n

/-- Every valuation is public in the domain of all valuations. -/
theorem public_true (X : Interface) (ρ : Valuation) : Public (fun _ => True) X ρ :=
  ⟨ρ, trivial, Interface.Agree.refl X ρ⟩

/-! ## NEG3.5: a linear atom and its checked complement (E3, E4) -/

/-- A linear atom over one number: `x ≤ c`, `x ≥ c`, and (step A1, L8) *false* and the interval
`lo ≤ x ≤ hi`. *True* is the whole natural domain, `x ≥ 0`. -/
inductive Lin where
  | le (c : Nat)
  | ge (c : Nat)
  /-- No number (step A1, L8). -/
  | ff
  /-- `lo ≤ x ≤ hi` (step A1, L8); a singleton when `lo = hi`, empty when `hi < lo`. -/
  | iv (lo hi : Nat)
  deriving DecidableEq, Repr

def Lin.holds : Lin → Nat → Prop
  | .le c, n => n ≤ c
  | .ge c, n => c ≤ n
  | .ff, _ => False
  | .iv lo hi, n => lo ≤ n ∧ n ≤ hi

instance (a : Lin) (n : Nat) : Decidable (a.holds n) := by
  cases a <;> unfold Lin.holds <;> infer_instance

/-- **The checked procedure**: the complement of an atom, as a list of alternatives, any of which
may hold; `[]` when the atom always holds (`x ≥ 0`). The complement of an interval that doesn't
start at zero has two alternatives (step A1, L8). -/
def Lin.compl : Lin → List Lin
  | .le c => [.ge (c + 1)]
  | .ge 0 => []
  | .ge (c + 1) => [.le c]
  | .ff => [.ge 0]
  | .iv 0 hi => [.ge (hi + 1)]
  | .iv (lo + 1) hi => [.le lo, .ge (hi + 1)]

/-- Membership in a singleton, by the constructors (no `propext`). -/
theorem Lin.mem_single {b x : Lin} (h : b ∈ [x]) : b = x := by
  cases h with
  | head => rfl
  | tail _ h => nomatch h

theorem Lin.not_le_iff {m n : Nat} : ¬ m ≤ n ↔ n + 1 ≤ m :=
  ⟨fun h => Nat.not_le.mp h, fun h => Nat.not_le.mpr h⟩

/-- The procedure is correct: one of its alternatives holds exactly where the given atom fails. -/
theorem Lin.compl_spec : ∀ (a : Lin) (n : Nat), (∃ b, b ∈ a.compl ∧ b.holds n) ↔ ¬ a.holds n
  | .le c, n => by
    show (∃ b, b ∈ [Lin.ge (c + 1)] ∧ b.holds n) ↔ ¬ n ≤ c
    exact ⟨fun ⟨_, hb, h⟩ => by cases Lin.mem_single hb; exact Lin.not_le_iff.mpr h,
      fun h => ⟨_, .head _, Lin.not_le_iff.mp h⟩⟩
  | .ge 0, n => ⟨(fun ⟨_, hb, _⟩ => nomatch hb), fun h => absurd (Nat.zero_le n) h⟩
  | .ge (c + 1), n => by
    show (∃ b, b ∈ [Lin.le c] ∧ b.holds n) ↔ ¬ c + 1 ≤ n
    exact ⟨fun ⟨_, hb, h⟩ => by
        cases Lin.mem_single hb; exact Lin.not_le_iff.mpr (Nat.succ_le_succ h),
      fun h => ⟨_, .head _, Nat.le_of_succ_le_succ (Lin.not_le_iff.mp h)⟩⟩
  | .ff, n => ⟨fun _ h => h, fun _ => ⟨_, .head _, Nat.zero_le n⟩⟩
  | .iv 0 hi, n => by
    show (∃ b, b ∈ [Lin.ge (hi + 1)] ∧ b.holds n) ↔ ¬ (0 ≤ n ∧ n ≤ hi)
    constructor
    · rintro ⟨_, hb, h⟩ ⟨-, h'⟩
      cases Lin.mem_single hb
      exact Lin.not_le_iff.mpr h h'
    · intro h
      exact ⟨_, .head _, Lin.not_le_iff.mp fun h' => h ⟨Nat.zero_le n, h'⟩⟩
  | .iv (lo + 1) hi, n => by
    show (∃ b, b ∈ [Lin.le lo, Lin.ge (hi + 1)] ∧ b.holds n) ↔ ¬ (lo + 1 ≤ n ∧ n ≤ hi)
    constructor
    · rintro ⟨b, hb, h⟩ ⟨h₁, h₂⟩
      cases hb with
      | head => exact Lin.not_le_iff.mpr (Nat.succ_le_succ h) h₁
      | tail _ hb =>
        cases Lin.mem_single hb
        exact Lin.not_le_iff.mpr h h₂
    · intro h
      match Nat.decLe (lo + 1) n with
      | isTrue h₁ =>
        exact ⟨_, .tail _ (.head _),
          Lin.not_le_iff.mp fun h₂ => h ⟨h₁, h₂⟩⟩
      | isFalse h₁ =>
        exact ⟨_, .head _, Nat.le_of_succ_le_succ (Lin.not_le_iff.mp h₁)⟩

/-- An atom with no alternative in its complement always holds. -/
theorem Lin.compl_nil {a : Lin} (h : a.compl = []) (n : Nat) : a.holds n := by
  match a, h with
  | .ge 0, _ => exact Nat.zero_le n
  | .le _, h | .ge (_ + 1), h | .ff, h | .iv 0 _, h | .iv (_ + 1) _, h => cases h

/-- The declared negative evidence of an atom: an alternative of its complement holds. -/
def Lin.negHolds (a : Lin) (n : Nat) : Prop := ∃ b, b ∈ a.compl ∧ b.holds n

theorem Lin.negHolds_iff (a : Lin) (n : Nat) : a.negHolds n ↔ ¬ a.holds n := Lin.compl_spec a n

/-- **The specification of an atom** over the public root `p`, in the domain `A`: no observed
value (`Unit`), the graph is the atom, the declared negative evidence its complement. -/
def atomSpec (A : Valuation → Prop) (p : List Nat) (a : Lin) : Spec Unit where
  dom := A
  iface := iface p
  graph ρ _ := a.holds (xAt p ρ)
  invariant _ σ τ hag h := show a.holds (xAt p τ) from xAt_agree hag ▸ (h : a.holds (xAt p σ))
  obs _ := True
  negEv ρ _ := a.negHolds (xAt p ρ)
  negEv_invariant _ σ τ hag h :=
    show a.negHolds (xAt p τ) from xAt_agree hag ▸ (h : a.negHolds (xAt p σ))
  negEv_excl ρ _ _ hn := (a.negHolds_iff (xAt p ρ)).mp hn

/-- The result of an atom: the residual `b` on the public root. -/
def atomRes (p : List Nat) (b : Lin) : KicsLean.Graph.Result Unit :=
  ⟨(), 0, fun σ => b.holds (xAt p σ), Option.none⟩

/-- The positive run: the atom itself. -/
def posRun (A : Valuation → Prop) (p : List Nat) (a : Lin) : Run (atomSpec A p a) true where
  results r := r = atomRes p a
  obs_full _ _ _ := trivial

/-- **The negative run, from the checked procedure**: one residual per alternative of the
complement. -/
def negRun (A : Valuation → Prop) (p : List Nat) (a : Lin) : Run (atomSpec A p a) false where
  results r := ∃ b, b ∈ a.compl ∧ r = atomRes p b
  obs_full _ _ _ := trivial

theorem negRun_sound (A : Valuation → Prop) (p : List Nat) (a : Lin) : NegSound (negRun A p a) := by
  rintro _ ⟨b, hb, rfl⟩ _ σ _ hs
  exact ⟨b, hb, hs⟩

theorem negRun_covers (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    NegCoversRules (negRun A p a) := by
  rintro ⟨⟩ _ ρ ⟨σ, hA, hag⟩ hn
  obtain ⟨b, hb, hn⟩ : a.negHolds (xAt p ρ) := hn
  exact (negRun A p a).rel_of_mem ⟨b, hb, rfl⟩ rfl hA hag (show b.holds (xAt p σ) from xAt_agree hag ▸ hn)

theorem atom_refComplete (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    RefComplete (atomSpec A p a) :=
  fun _ _ ρ _ hng => (a.negHolds_iff (xAt p ρ)).mpr hng

/-- **E3.** For every linear atom over one public number root and every domain: the checked
complement is a complement (negatively sound, covers the rules), and the rules are refutation
complete. -/
theorem negRun_complement (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    IsComplement (negRun A p a) :=
  ⟨negRun_sound A p a, negRun_covers A p a, atom_refComplete A p a⟩

/-- **E3**, the strong claim, as a consequence (E1). -/
theorem negRun_refutesAll (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    RefutesAll (negRun A p a) :=
  (negRun_complement A p a).refutesAll

/-- **E4, the exact split**: every public valuation gets an answer of one sign. -/
theorem atom_exactSplit (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    ExactSplit (posRun A p a) (negRun A p a) := by
  rintro ⟨⟩ _ ρ hρ
  obtain ⟨σ, hA, hag⟩ := hρ
  by_cases h : a.holds (xAt p ρ)
  · exact .inl ((posRun A p a).rel_of_mem rfl rfl hA hag (show a.holds (xAt p σ) from xAt_agree hag ▸ h))
  · exact .inr (negRun_refutesAll A p a () trivial ρ ⟨σ, hA, hag⟩ h)

/-- **E4, a incomplete refutation procedure**: refute by enumerating the numbers below `k` where the
atom fails. Its results are residuals `x = n`. -/
def probeRun (A : Valuation → Prop) (p : List Nat) (a : Lin) (k : Nat) : Run (atomSpec A p a) false where
  results r := ∃ n, n < k ∧ ¬ a.holds n ∧ r = ⟨(), 0, fun σ => xAt p σ = n, Option.none⟩
  obs_full _ _ _ := trivial

/-- The incomplete procedure is negatively sound. -/
theorem probeRun_sound (A : Valuation → Prop) (p : List Nat) (a : Lin) (k : Nat) :
    NegSound (probeRun A p a k) := by
  rintro _ ⟨n, _, hn, rfl⟩ - σ _ hs
  show a.negHolds (xAt p σ)
  rw [Lin.negHolds_iff]; exact (show xAt p σ = n from hs) ▸ hn

/-- **E4, the incomplete procedure is not exact**: `x ≤ 0` probed below `3`, at a valuation whose root
is `5`, gets no answer of either sign. So it doesn't cover the rules either. -/
theorem probeRun_not_exact :
    ¬ ExactSplit (posRun (fun _ => True) [0] (.le 0)) (probeRun (fun _ => True) [0] (.le 0) 3) := by
  intro h
  rcases h () trivial (vAt 5) (public_true _ _) with hp | hn
  · obtain ⟨_, rfl, -, -, σ, -, hag, hs⟩ := (posRun _ _ _).rel_elim hp
    have : xAt [0] σ ≤ 0 := hs
    rw [← xAt_agree hag, xAt_vAt] at this
    exact absurd this (by decide)
  · obtain ⟨_, ⟨n, hk, -, rfl⟩, -, -, σ, -, hag, hs⟩ := (probeRun _ _ _ _).rel_elim hn
    have : xAt [0] σ = n := hs
    rw [← xAt_agree hag, xAt_vAt] at this
    subst this; exact absurd hk (by decide)

theorem probeRun_not_covers : ¬ NegCoversRules (probeRun (fun _ => True) [0] (.le 0) 3) := by
  intro h
  have hn := h () trivial (vAt 5) (public_true _ _)
    (show Lin.negHolds (.le 0) (xAt [0] (vAt 5)) by
      rw [xAt_vAt]; exact ⟨_, .head _, show 1 ≤ 5 by decide⟩)
  obtain ⟨_, ⟨n, hk, -, rfl⟩, -, -, σ, -, hag, hs⟩ := (probeRun _ _ _ _).rel_elim hn
  have : xAt [0] σ = n := hs
  rw [← xAt_agree hag, xAt_vAt] at this
  subst this; exact absurd hk (by decide)

/-- **E4, an exact split from the incomplete procedure fails, the complete one holds**: the exact
split is a property of the pair of runs, not of negative soundness. Both negative runs are sound. -/
example : NegSound (probeRun (fun _ => True) [0] (.le 0) 3) ∧
    NegSound (negRun (fun _ => True) [0] (.le 0)) ∧
    ¬ ExactSplit (posRun (fun _ => True) [0] (.le 0)) (probeRun (fun _ => True) [0] (.le 0) 3) ∧
    ExactSplit (posRun (fun _ => True) [0] (.le 0)) (negRun (fun _ => True) [0] (.le 0)) :=
  ⟨probeRun_sound _ _ _ _, negRun_sound _ _ _, probeRun_not_exact, atom_exactSplit _ _ _⟩

/-! ## The three registrations (D3) -/

/-- The specification `x ≤ 3` at the root `[0]`, in the domain of all valuations. -/
def le3 : Spec Unit := atomSpec (fun _ => True) [0] (.le 3)

@[logic_neg_claim negSound le3]
theorem le3_negSound : NegSound (negRun (fun _ => True) [0] (.le 3)) := negRun_sound _ _ _

@[logic_neg_claim coversRules le3]
theorem le3_coversRules : NegCoversRules (negRun (fun _ => True) [0] (.le 3)) := negRun_covers _ _ _

@[logic_neg_claim refComplete le3]
theorem le3_refComplete : RefComplete le3 := atom_refComplete _ _ _

@[logic_neg_claim complement le3]
theorem le3_complement : IsComplement (negRun (fun _ => True) [0] (.le 3)) := negRun_complement _ _ _

/--
info: negative claims of Cleap.Bridge.NEG3Complement.le3:
  negSound (R⁻ → E⁻): registered Cleap.Bridge.NEG3Complement.le3_negSound
    run: negRun (fun x => True) [0] (Lin.le 3)
  coversRules (E⁻ → R⁻): registered Cleap.Bridge.NEG3Complement.le3_coversRules
    run: negRun (fun x => True) [0] (Lin.le 3)
  refComplete (¬G → E⁻): registered Cleap.Bridge.NEG3Complement.le3_refComplete
  complement (all three, one run): registered Cleap.Bridge.NEG3Complement.le3_complement
    run: negRun (fun x => True) [0] (Lin.le 3)
  refutesAll (¬G → R⁻): offered by KicsLean.Complement.IsComplement.refutesAll, for the registered complement
    run: negRun (fun x => True) [0] (Lin.le 3)
-/
#guard_msgs in #logic_neg_claims le3

-- A claim of the wrong kind is refused.
/--
error: logic: `Cleap.Bridge.NEG3Complement.le3_wrongKind` does not state `KicsLean.Complement.NegCoversRules` (the claim coversRules, E⁻ → R⁻): NegSound
  (negRun (fun x => True) [0] (Lin.le 3))
-/
#guard_msgs in
@[logic_neg_claim coversRules le3]
theorem le3_wrongKind : NegSound (negRun (fun _ => True) [0] (.le 3)) := negRun_sound _ _ _

/-! ## NEG3.4: the open predicate with no rules (E2, T1) -/

/-- **The open predicate**: no positive rule and no negative rule. Its graph and its declared
negative evidence are constantly false. -/
def openSpec : Spec Unit where
  dom _ := True
  iface := iface [0]
  graph _ _ := False
  invariant _ _ _ _ h := h
  obs _ := True
  negEv _ _ := False
  negEv_invariant _ _ _ _ h := h
  negEv_excl _ _ _ h := h.elim

/-- **E2, T1.** The empty run is negatively sound and covers the (empty) rules; refutation
completeness is false; the strong claim is false. Requiring the strong claim would force a negative
answer at every input of a predicate nobody gave rules for. -/
theorem open_predicate :
    NegSound (Run.empty openSpec false) ∧ NegCoversRules (Run.empty openSpec false) ∧
      ¬ RefComplete openSpec ∧ ¬ RefutesAll (Run.empty openSpec false) :=
  ⟨negSound_empty, fun _ _ _ _ h => h.elim,
   fun h => h () trivial (vAt 0) (public_true _ _) id,
   fun h => Run.rel_empty () (vAt 0) (h () trivial (vAt 0) (public_true _ _) id)⟩

/-- T1, the strong claim fails for every sound run, not only the empty one. -/
theorem open_no_strong (r : Run openSpec false) (hs : NegSound r) : ¬ RefutesAll r :=
  fun h => open_predicate.2.2.1 (refComplete_of_refutesAll hs h)

@[logic_neg_claim negSound openSpec]
theorem open_negSound : NegSound (Run.empty openSpec false) := open_predicate.1

@[logic_neg_claim coversRules openSpec]
theorem open_coversRules : NegCoversRules (Run.empty openSpec false) := open_predicate.2.1

-- The open predicate's listing: no refutation completeness, so the strong claim is not derived.
/--
info: negative claims of Cleap.Bridge.NEG3Complement.openSpec:
  negSound (R⁻ → E⁻): registered Cleap.Bridge.NEG3Complement.open_negSound
    run: Run.empty openSpec false
  coversRules (E⁻ → R⁻): registered Cleap.Bridge.NEG3Complement.open_coversRules
    run: Run.empty openSpec false
  refComplete (¬G → E⁻): not registered
  complement (all three, one run): not registered
  refutesAll (¬G → R⁻): not offered (needs refComplete)
-/
#guard_msgs in #logic_neg_claims openSpec

/-! ## D7: a complement of one branch is no complement of the union (T4) -/

/-- Two branches: `x ≤ 1` or `x ≥ 5`. The declared negative evidence excludes both. -/
def band : Spec Unit where
  dom _ := True
  iface := iface [0]
  graph ρ _ := xAt [0] ρ ≤ 1 ∨ 5 ≤ xAt [0] ρ
  invariant _ σ τ hag h := show xAt [0] τ ≤ 1 ∨ 5 ≤ xAt [0] τ from
    xAt_agree hag ▸ (h : xAt [0] σ ≤ 1 ∨ 5 ≤ xAt [0] σ)
  obs _ := True
  negEv ρ _ := 2 ≤ xAt [0] ρ ∧ xAt [0] ρ ≤ 4
  negEv_invariant _ σ τ hag h := show 2 ≤ xAt [0] τ ∧ xAt [0] τ ≤ 4 from
    xAt_agree hag ▸ (h : 2 ≤ xAt [0] σ ∧ xAt [0] σ ≤ 4)
  negEv_excl _ _ _ hn hg :=
    hg.elim (fun h => absurd (Nat.le_trans hn.1 h) (by decide))
      (fun h => absurd (Nat.le_trans h hn.2) (by decide))

/-- The first branch alone, with its own complement `x ≥ 2`. -/
def low : Spec Unit := atomSpec (fun _ => True) [0] (.le 1)

/-- The complement of the first branch is a complement of that branch. -/
theorem low_complement : IsComplement (negRun (fun _ => True) [0] (.le 1)) := negRun_complement _ _ _

-- **T4, registration refused**: a complement of one branch, registered as a complement of the
-- union, states its claim about another specification.
/--
error: logic: `Cleap.Bridge.NEG3Complement.low_as_band` states complement of the specification atomSpec (fun x => True) [0]
  (Lin.le 1), not of `Cleap.Bridge.NEG3Complement.band`
-/
#guard_msgs in
@[logic_neg_claim complement band]
theorem low_as_band : IsComplement (negRun (fun _ => True) [0] (.le 1)) := low_complement

/-- **T4**, the same results taken as a negative run of the union: not negatively sound, since at
`x = 5` the residual `x ≥ 2` holds and so does the second branch. -/
def lowAsBand : Run band false where
  results r := r = atomRes [0] (.ge 2)
  obs_full _ _ _ := trivial

theorem lowAsBand_not_sound : ¬ NegSound lowAsBand := by
  intro h
  have := NegSound.excl_branch (S := band) (B := fun (i : Bool) ρ (_ : Unit) =>
      if i then 5 ≤ xAt [0] ρ else xAt [0] ρ ≤ 1)
    (fun ρ _ => ⟨fun h => h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩),
      fun ⟨i, h⟩ => match i, h with | false, h => Or.inl h | true, h => Or.inr h⟩) h
    (lowAsBand.rel_of_mem rfl rfl trivial (Interface.Agree.refl _ (vAt 5))
      (show 2 ≤ xAt [0] (vAt 5) by rw [xAt_vAt]; decide)) true
  exact this (show 5 ≤ xAt [0] (vAt 5) by rw [xAt_vAt]; decide)

/-! ## NEG3.6: one residual's validity against the family's coverage (E5, T5) -/

/-- The residual `x = n` on the public root, full or gapped. -/
def eqRes (n : Nat) (g : Option Gap := Option.none) : KicsLean.Graph.Result Unit :=
  ⟨(), 0, fun σ => xAt [0] σ = n, g⟩

/-- **The validation of a residual `x = n`** for the positive request of an atom: decided. -/
def validEq (a : Lin) (n : Nat) : Bool := decide (a.holds n)

/-- The validation is exact: it accepts a residual exactly when the residual is valid (D9). -/
theorem valid_iff (a : Lin) (n : Nat) :
    Valid (atomSpec (fun _ => True) [0] a) true (eqRes n) ↔ validEq a n = true := by
  unfold validEq
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨-, -, h⟩
    have : a.holds (xAt [0] (vAt n)) := h (vAt n) trivial (xAt_vAt [0] n)
    rwa [xAt_vAt] at this
  · intro h
    exact ⟨rfl, trivial, fun σ _ hs => (show xAt [0] σ = n from hs) ▸ h⟩

/-- `x ≤ 1`: two solutions. -/
def le1 : Spec Unit := atomSpec (fun _ => True) [0] (.le 1)

/-- **T5.** The procedure proved `x = 0` sufficient (an answer), left `x = 1` open (the marked
remainder), and proposed `x = 2`, which fails validation and is not shown. -/
def t5 : Display le1 true where
  answers := [eqRes 0]
  valid res h := by
    rw [List.mem_singleton] at h; subst h
    exact (valid_iff (.le 1) 0).mpr rfl
  diagnostics := []
  diag_gapped _ h := nomatch h
  remainder := [eqRes 1 (some .incomplete)]
  rem_marked res h := by rw [List.mem_singleton] at h; subst h; rfl

/-- T5, the bogus alternative fails validation. -/
theorem t5_bogus : ¬ Valid le1 true (eqRes 2) := fun h =>
  absurd ((valid_iff (.le 1) 2).mp h) (by decide)

/-- T5, the answer survives: it holds at a valuation whose root is `0`. -/
theorem t5_answer : t5.run.rel () (vAt 0) :=
  t5.run.rel_of_mem (Or.inl (.head _)) rfl trivial (Interface.Agree.refl _ _)
    (xAt_vAt [0] 0)

/-- T5, `x = 1` remains unknown: the remainder is not an answer, at a valuation whose root is `1`,
where the graph holds. -/
theorem t5_open : ¬ t5.run.rel () (vAt 1) ∧ le1.graph (vAt 1) () := by
  refine ⟨fun h => ?_, by show xAt [0] (vAt 1) ≤ 1; rw [xAt_vAt]; decide⟩
  obtain ⟨res, hm, -, ⟨σ, -, hag, hs⟩⟩ := t5.rel_answers h
  have hm : res = eqRes 0 := List.mem_singleton.mp hm
  subst hm
  have : xAt [0] σ = 0 := hs
  rw [← xAt_agree hag, xAt_vAt] at this
  cases this

/-- **E5.** Each shown answer is valid and the remainder is marked; still the display gives no
coverage claim: G1's `PosCovers` against the graph fails at `x = 1`. -/
theorem t5_no_coverage : ¬ PosCovers le1.dom (le1.query true) t5.run.results () :=
  fun h => t5_open.1 (h (vAt 1) (public_true _ _) t5_open.2)

/-! ## NEG3.1 and D6 on `succFree` (T2, T3) -/

/-- The specification of `succFree` (`v = x + 1` at the public root): the rules are complete on the
total values, the observations. -/
noncomputable def sf : Spec (Val .nat) :=
  Spec.ofComplete (Dom succFree.ctx (iface [0])) succFree.graph Total

/-- The public valuation of the input `2`. -/
def at2 : Valuation := canonAt [0] 2

theorem at2_dom : sf.dom at2 :=
  Cleap.Bridge.Graph.canonAt_dom succFree.natOnly succFree.pubTyped (iface [0]) 2

theorem at2_public : Public sf.dom sf.iface at2 := ⟨at2, at2_dom, Interface.Agree.refl _ _⟩

/-- **T2.** An undefined value with well-typed inputs: it is no observation; the source graph's
negation holds there; no run of either sign answers there; and the dual quantified over every value,
not only observations, would force a negative answer at it. -/
theorem t2_partial :
    ¬ Total (Val.bot : Val .nat) ∧ ¬ sf.graph at2 Val.bot ∧
      (∀ (s : Bool) (r : Run sf s) ρ, ¬ r.rel Val.bot ρ) ∧
      (∀ r : Run sf false, ¬ ∀ ρ, Public sf.dom sf.iface ρ → ¬ sf.graph ρ Val.bot → r.rel Val.bot ρ) :=
  have hnt : ¬ Total (Val.bot : Val .nat) := nofun
  have hng : ¬ sf.graph at2 Val.bot := fun h => hnt h.1
  have hnr : ∀ (s : Bool) (r : Run sf s) ρ, ¬ r.rel Val.bot ρ := fun _ r _ h => hnt (r.obs_of_rel h)
  ⟨hnt, hng, hnr, fun r h => hnr false r at2 (h at2 at2_public hng)⟩

/-- T2, the claims are untouched by the undefined value: the rules of `sf` are refutation complete on
the observations. -/
example : RefComplete sf := refComplete_ofComplete _ _ _

/-- **T3.** The negative answer about `(2, 4)`: the residual "the public root is `2`", value `4`. -/
noncomputable def t3 : Run sf false where
  results r := r = ⟨Val.ofNat 4, 0, fun σ => Cleap.Bridge.PVal.gval (σ (.prog [0])) = Val.ofNat 2, Option.none⟩
  obs_full _ h _ := by subst h; exact Cleap.Source.Total.ofNat 4

theorem t3_sound : NegSound t3 := by
  rintro _ rfl - σ - hs hg
  obtain ⟨n, hn, h4⟩ := (succFree_graph σ _).mp hg
  have h2 : n = 2 := Val.ofNat_injective (hn.symm.trans hs)
  subst h2
  exact absurd (Val.ofNat_injective h4) (by decide)

theorem t3_answer : t3.rel (Val.ofNat 4) at2 :=
  t3.rel_of_mem (σ := at2) rfl rfl at2_dom (Interface.Agree.refl _ _)
    (show Cleap.Bridge.PVal.gval (at2 (.prog [0])) = Val.ofNat 2 by
      rw [at2, canonAt_root, gval_numeral])

/-- **T3, hiding refused (D6).** At `2` the pair `(2, 4)` has a negative answer, yet `(2, 3)` is in
the graph: hiding the output after a nonmember would refute existence wrongly. -/
theorem t3_hiding_refused :
    t3.rel (Val.ofNat 4) at2 ∧ ∃ v, sf.obs v ∧ sf.graph at2 v :=
  ⟨t3_answer, Val.ofNat 3, Cleap.Source.Total.ofNat 3,
    (succFree_graph at2 _).mpr ⟨2, by rw [at2, canonAt_root, gval_numeral], rfl⟩⟩

/-- T3, and so no negatively sound run can state "no result at `2`" from `t3`. -/
theorem t3_not_absence : ¬ ∀ ρ, t3.rel (Val.ofNat 4) ρ → ¬ ∃ v, sf.obs v ∧ sf.graph ρ v :=
  fun h => h at2 t3_hiding_refused.1 t3_hiding_refused.2

/-- "No result at `ρ`" is another specification (D6): here with no rules. -/
noncomputable def sfNoResult : Spec Unit := sf.noResult (fun _ => False) (fun _ _ _ h => h) (fun _ h => h.elim)

-- **T3, by type**: `t3` is not a run of the request "no result at ρ".
/--
error: Type mismatch
  t3
has type
  Run sf false
but is expected to have type
  Run sfNoResult false
-/
#guard_msgs in
example : Run sfNoResult false := t3

/-! ## T6: one specification, two requests -/

/-- The two requests of `sf` have one graph, by construction. -/
example : (sf.query true).graph = (sf.query false).graph := rfl

/-- The positive request of the atom `x ≤ 0` and its negative request: both runs are indexed by one
specification. -/
example : ExactSplit (posRun (fun _ => True) [0] (.le 0)) (negRun (fun _ => True) [0] (.le 0)) :=
  atom_exactSplit _ _ _

-- **T6.** Checking a negative run of `x ≤ 3` against the graph of `x ≤ 1` does not type-check.
/--
error: Application type mismatch: The argument
  negRun (fun x => True) [0] (Lin.le 3)
has type
  Run (atomSpec (fun x => True) [0] (Lin.le 3)) false
but is expected to have type
  Run low false
in the application
  NegSound (negRun (fun x => True) [0] (Lin.le 3))
-/
#guard_msgs in
example : NegSound (S := low) (negRun (fun _ => True) [0] (.le 3)) := negRun_sound _ _ _

/-! ## D10: a cut beside a witnessed sibling in a negative request (T7) -/

/-- **T7.** A round of the negative request of `x ≤ 3`: one witnessed sibling (the residual
`x = 7`, from enumeration) and one cut sibling, a budget cut reported as an event. -/
def t7 : RoundReport Unit where
  results r := r = ⟨(), 0, fun σ => xAt [0] σ = 7, Option.none⟩
  cuts := [⟨.budget, 0, Option.none⟩]

def t7run : Run le3 false := Run.ofReport t7 (fun _ _ _ => trivial)

/-- T7: the cut is visible, the witness stands and is sound; the cut establishes no absence: at
`x = 5` there is no answer, the declared negative evidence holds, and the graph does not (no
positive conclusion follows from the missing answer), so the round doesn't cover the rules. -/
theorem t7_cut :
    t7.cuts ≠ [] ∧ t7run.rel () (vAt 7) ∧ NegSound t7run ∧
      ¬ t7run.rel () (vAt 5) ∧ le3.negEv (vAt 5) () ∧ ¬ le3.graph (vAt 5) () ∧
      ¬ NegCoversRules t7run := by
  have hn5 : ¬ t7run.rel () (vAt 5) := fun h => by
    obtain ⟨_, rfl, -, -, σ, -, hag, hs⟩ := t7run.rel_elim h
    have : xAt [0] σ = 7 := hs
    rw [← xAt_agree hag, xAt_vAt] at this
    cases this
  have hneg : le3.negEv (vAt 5) () := show Lin.negHolds (.le 3) (xAt [0] (vAt 5)) by
    rw [xAt_vAt]; exact ⟨_, .head _, show 4 ≤ 5 by decide⟩
  refine ⟨nofun, t7run.rel_of_mem rfl rfl trivial (Interface.Agree.refl _ _) (xAt_vAt [0] 7), ?_,
    hn5, hneg, ?_, fun h => hn5 (h () trivial (vAt 5) (public_true _ _) hneg)⟩
  · rintro _ rfl - σ - hs
    show Lin.negHolds (.le 3) (xAt [0] σ)
    rw [show xAt [0] σ = 7 from hs]; exact ⟨_, .head _, show 4 ≤ 7 by decide⟩
  · show ¬ xAt [0] (vAt 5) ≤ 3
    rw [xAt_vAt]; decide

/-! ## Axioms (acceptance 1: no classical axiom in E1–E5; `propext` and `Quot.sound` are not classical) -/

/-- info: 'Cleap.Bridge.NEG3Complement.negRun_complement' does not depend on any axioms -/
#guard_msgs in #print axioms negRun_complement
/-- info: 'Cleap.Bridge.NEG3Complement.atom_exactSplit' does not depend on any axioms -/
#guard_msgs in #print axioms atom_exactSplit
/-- info: 'Cleap.Bridge.NEG3Complement.probeRun_not_exact' does not depend on any axioms -/
#guard_msgs in #print axioms probeRun_not_exact
/-- info: 'Cleap.Bridge.NEG3Complement.open_predicate' does not depend on any axioms -/
#guard_msgs in #print axioms open_predicate
/-- info: 'Cleap.Bridge.NEG3Complement.t5_no_coverage' depends on axioms: [propext] -/
#guard_msgs in #print axioms t5_no_coverage
/-- info: 'Cleap.Bridge.NEG3Complement.t3_hiding_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t3_hiding_refused
/-- info: 'Cleap.Bridge.NEG3Complement.t7_cut' depends on axioms: [propext] -/
#guard_msgs in #print axioms t7_cut

end Cleap.Bridge.NEG3Complement
