import Cleap.Tests.OpenAnswer
import Cleap.Bridge.Statement
import Cleap.Bridge.Extract
import Cleap.Source.Unknowns
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.OpenPaired: open answers paired with the source (step S3, S3.3)

doc/TASK-S3.md, X1, B1–B3, M4; decisions G1, G2, G6, G7.

* The faithful encoding of the tests' Peano numbers `Cleap.Tests.N` as `nat` (G2, C1).
* **X1.** The reader reads `free`, `=:=`, `&>` and the Peano constructors: `source% positive`
  is U4's tree and `source% cyclic` is U5's, by `rfl`.
* **B1.** `positive` (step R1) pairs with U4: the source observes exactly the successors, the
  program answers exactly the successors (`answers_iff`). Registered as `source`.
* **B2.** `cyclic` pairs with U5: both sides are empty (`cyclic_no_answer`, `u5_obs`).
* **B3.** U6 as a query, `u6q`: the generated program has no answer at any fuel, by binding
  alone (two unifications of `x`, with `succ y` and with `zero`, cannot both hold), and the
  pairing holds. Source side of `doc/TASK-C1b.md`'s regression.
* **M4.** A mutant of `positive` whose result is a fresh unknown `z`, not `x`, answers `zero`,
  which U4 excludes: no pairing with `source% positive` holds for it.

Not in this module: `Cleap.Bridge.Target`'s `Bit`, since both it and `Cleap.Tests.Basic` derive
`Lifted` for `Prod`.
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm Total)

/-! ## Peano numbers as `nat` (G2) -/


open Cleap.Tests (N)

/-- The source value of a number. -/
def encN : N → Val .nat
  | .zero => .nzero
  | .succ n => .succ (encN n)

theorem encN_injective : ∀ {x y : N}, encN x = encN y → x = y
  | .zero, .zero, _ => rfl
  | .succ _, .succ _, h => congrArg N.succ (encN_injective (Val.succ.inj h))
  | .zero, .succ _, h => nomatch h
  | .succ _, .zero, h => nomatch h

theorem encN_total : ∀ n : N, Total (encN n)
  | .zero => .nzero
  | .succ n => .succ (encN_total n)

theorem encN_onto : ∀ {v : Val .nat}, Total v → ∃ n, encN n = v
  | .nzero, _ => ⟨.zero, rfl⟩
  | .succ _, h =>
    let ⟨n, hn⟩ := encN_onto (Total.succ_iff.mp h)
    ⟨.succ n, congrArg Val.succ hn⟩

instance : Faithful N .nat where
  enc := encN
  injective := encN_injective
  onto := encN_onto
  total := encN_total
  ctors := (N.zero, N.succ)
  preserves := ⟨rfl, fun _ => rfl⟩

theorem faithful_N_enc : (Faithful.enc : N → Val .nat) = encN := rfl


/-! ## The queries -/

namespace OpenPaired

open Cleap.Tests
open Cleap.Tests.OpenAnswer
open Cleap.Source.Unknowns
open KicsLean (Valuation Coherent)

/-- U6 as a query. -/
@[logic] def u6q : N :=
  let x : N := free
  let y : N := free
  (x =:= N.succ y) &> ((x =:= N.zero) &> x)

/-- M4: `positive` with a fresh unknown `z` as its result in place of `x`. -/
@[logic] def positiveM : N :=
  let x : N := free
  let y : N := free
  let z : N := free
  (x =:= N.succ y) &> z

/-! ## X1 -/

theorem x1_positive : source% positive = u4 := rfl
theorem x1_cyclic : source% cyclic = u5 := rfl
theorem x1_u6q : source% u6q = u6 := rfl
theorem x1_positiveM : source% positiveM =
    (.let_ .free (.let_ .free (.let_ .free
      (.guard (.eq (.var (.there (.there .here))) (.succ (.var (.there .here)))) (.var .here)))) :
      Tm [] .nat) := rfl

/-- A `match` on a number is read as `caseNat`, its predecessor bound (G5). -/
@[logic] def pred : N :=
  match (N.succ N.zero <|> N.zero : N) with
  | .zero => N.zero
  | .succ n => n

theorem x1_pred : source% pred =
    (.caseNat (.choice (.succ .nzero) .nzero) .nzero (.var .here) : Tm [] .nat) := rfl

/-! ## B1: `positive` -/

/-- The encoded successors are exactly the encodings of successors. -/
theorem encN_succ_iff (b : N) : (∃ w, Total w ∧ encN b = .succ w) ↔ ∃ n, b = N.succ n := by
  cases b with
  | zero => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  | succ n => exact ⟨fun _ => ⟨n, rfl⟩, fun _ => ⟨encN n, encN_total n, rfl⟩⟩

/-- **B1.** -/
@[logic_capability Cleap.Tests.OpenAnswer.positive source]
theorem b1 : SourceLevel positive.ctx (source% positive) Faithful.enc positive.R.run := by
  intro b
  rw [x1_positive, u4_obs, OpenAnswer.wellTyped_answers_iff]
  exact encN_succ_iff b

/-- B1 over raw answers, registered as the raw claim `sourceRaw` (step N2). -/
@[logic_capability Cleap.Tests.OpenAnswer.positive sourceRaw]
theorem b1_raw : SourceLevelRaw (source% positive) Faithful.enc positive.R.run := by
  intro b
  rw [x1_positive, u4_obs, OpenAnswer.answers_iff]
  exact encN_succ_iff b

/-- A query that applies a function value has no generated typing context (step N1). -/
@[logic] def lamQ : N := let f : N → N := fun _ => (free : N); f N.zero

-- So `source` cannot be stated for it (step N2); the raw claim is `sourceRaw`.
/-- error: logic: `Cleap.Bridge.OpenPaired.lamQ` has no generated typing context: the lifter declined to emit one (a logic variable inside a lambda), so `source` (answers over well-typed valuations, step N2) cannot be stated for it; the raw claim is `sourceRaw` -/
#guard_msgs in
@[logic_capability lamQ source]
theorem lamQ_true : True := trivial

/-! ## B2: `cyclic` -/

/-- **B2.** Both sides are empty. -/
@[logic_capability Cleap.Tests.OpenAnswer.cyclic source]
theorem b2 : SourceLevel cyclic.ctx (source% cyclic) Faithful.enc cyclic.R.run := by
  intro b
  rw [x1_cyclic]
  exact iff_of_false (u5_obs _) fun h => OpenAnswer.cyclic_no_answer b h.raw

/-! ## B3: U6 as a query -/

/-- The reference reading of `u6q`. -/
theorem toRef_u6q (n : Nat) (s : KicsLean.Supply) :
    (u6q.L n s).toRef = KicsLean.ensure.L n
      (KicsLean.unify (Cleap.Supply.site 2 s) (KicsLean.N.L.hole (Cleap.Supply.idAt 0 s))
        (KicsLean.N.L.succ (.hole (Cleap.Supply.idAt 1 s))))
      (KicsLean.ensure.L n
        (KicsLean.unify (Cleap.Supply.site 3 s) (KicsLean.N.L.hole (Cleap.Supply.idAt 0 s))
          KicsLean.N.L.zero)
        (.hole (Cleap.Supply.idAt 0 s))) := by
  simp only [u6q.L, _root_.Bool.L.toRef_ofRef]
  rw [Milestone.toRef_hom.ensure_L, Milestone.toRef_hom.ensure_L, Milestone.unify_eq,
    Milestone.unify_eq]
  rfl

/-- **B3, target side.** `u6q` has no answer at any fuel under any coherent valuation: `x` would
mean both a successor and zero. Binding alone, no narrowing. -/
theorem u6q_no_answer (v : N) : ¬ KicsLean.answersRaw u6q.L v := by
  rintro ⟨m, σ, hσ, hv⟩
  have hv' := sem_value hv
  change KicsLean.N.L.sem σ (u6q.L m KicsLean.Supply.root).toRef = _ at hv'
  rw [toRef_u6q] at hv'
  obtain ⟨hb₁, hv₂⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv'
  obtain ⟨hb₂, -⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv₂
  obtain ⟨g, hg₁, hg₂⟩ := KicsLean.N.L.unify_sound hσ _ hb₁
  obtain ⟨g', hg₁', hg₂'⟩ := KicsLean.N.L.unify_sound hσ _ hb₂
  have e : g = g' := by rw [hg₁] at hg₁'; injection hg₁'
  subst e
  simp only [KicsLean.N.L.gsem] at hg₂ hg₂'
  cases hg₂'
  cases hy : σ (Cleap.Supply.idAt 1 KicsLean.Supply.root) <;> rw [hy] at hg₂ <;> cases hg₂

/-- **B3.** The pairing holds: both sides are empty. -/
@[logic_capability u6q source]
theorem b3 : SourceLevel u6q.ctx (source% u6q) Faithful.enc u6q.L := by
  intro b
  rw [x1_u6q]
  exact iff_of_false (u6_obs _) fun h => u6q_no_answer b h.raw

/-! ## M4: the mutant whose result is a fresh unknown -/

/-- The root variables `x`, `y`, `z`. -/
abbrev zId : KicsLean.ID := Cleap.Supply.idAt 2 KicsLean.Supply.root

/-- `x := 1`, `y := 0`, `z := 0`. -/
def σM : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then KicsLean.Tests.Milestone.num 1 else KicsLean.Tests.Milestone.num 0

theorem σM_coherent : Coherent σM := Valuation.ofRoots_coherent _

/-- The mutant answers `zero` (at fuel 0). -/
theorem positiveM_answers_zero : KicsLean.answersRaw positiveM.L N.zero := by
  refine ⟨0, σM, σM_coherent, ?_⟩
  decide +kernel

/-- The witness is well-typed by the mutant's generated context (every root a number). -/
theorem σM_wellTyped : KicsLean.WellTypedValuation positiveM.ctx σM := by
  have hF : KicsLean.FlatCtx positiveM.ctx := by
    intro p a b h
    simp only [positiveM.ctx, positiveM.ctxR] at h
    repeat (first | (split at h) | cases h)
  refine KicsLean.wellTyped_ofRoots hF fun p s h => ?_
  simp only [positiveM.ctx, positiveM.ctxR] at h
  repeat (first | (split at h) | (cases h; split <;> exact OpenAnswer.num_matchesTypeCode _) | cases h)

/-- **M4, well-typed.** The mutant answers `zero` under its own context too, so it does not pair
with `source% positive` under the well-typed statement either. -/
theorem m4_wellTyped : KicsLean.answers positiveM.ctx positiveM.L N.zero ∧
    ¬ SourceLevel positiveM.ctx (source% positive) Faithful.enc positiveM.L := by
  have hz : KicsLean.answers positiveM.ctx positiveM.L N.zero :=
    ⟨0, σM, σM_coherent, σM_wellTyped, by decide +kernel⟩
  refine ⟨hz, fun h => ?_⟩
  have hn : ¬ Obs (source% positive) (Faithful.enc N.zero) := by
    rw [x1_positive, u4_obs]
    rintro ⟨_, _, h⟩
    cases h
  exact hn ((h N.zero).mpr hz)

/-- **M4.** The mutant answers `zero`, which the source of `positive` excludes, so the mutant
does not pair with `source% positive` under the registered encoding. -/
theorem m4 : KicsLean.answersRaw positiveM.L N.zero ∧ ¬ Obs (source% positive) (Faithful.enc N.zero) ∧
    ¬ SourceLevelRaw (source% positive) Faithful.enc positiveM.L := by
  have hn : ¬ Obs (source% positive) (Faithful.enc N.zero) := by
    rw [x1_positive, u4_obs]
    rintro ⟨_, _, h⟩
    cases h
  exact ⟨positiveM_answers_zero, hn, fun h => hn ((h N.zero).mpr positiveM_answers_zero)⟩

/-! ## Capabilities -/

/--
info: Cleap.Tests.OpenAnswer.positive: iterates proved, good proved, exact proved, source proved, sourceRaw proved
-/
#guard_msgs in #logic_outcomes Cleap.Tests.OpenAnswer.positive

/--
info: Cleap.Tests.OpenAnswer.cyclic: iterates proved, good proved, exact proved, source proved
-/
#guard_msgs in #logic_outcomes Cleap.Tests.OpenAnswer.cyclic

/-- info: Cleap.Bridge.OpenPaired.u6q: iterates proved, good proved, exact proved, source proved -/
#guard_msgs in #logic_outcomes u6q

/-- info: N: faithful encoding instFaithfulNNat as Ty.nat; constructors Cleap.Tests.N.zero, Cleap.Tests.N.succ read by the reader as the source constructors -/
#guard_msgs in #logic_encoding N

end OpenPaired

end Cleap.Bridge
