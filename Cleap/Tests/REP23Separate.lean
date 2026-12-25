import Cleap.Bridge.REP23Residual

/-!
# Step REP23, tests: what tells residual pairs apart, and what the relation doesn't tell

* `diag` `(u, u)` against `indep` `(u, v)`: the same projections, the same answer to every single test, and different
  after one test on each field (`one_test_fails`, `two_tests_tell`). A second read after refining one field shows the
  link (`second_diag`, `second_indep`).
* `padded`, `diag` with an unused private bit: the same relation, every source client agrees, twice the extensions.
* The controls: a client that counts extensions (`count_tells`), a client that is shown a hidden bit (`hidden_tells`),
  a client that reads one field of a pair with a failing field (`lazy_tells`), a refinement that runs the pair again
  (`rerun_fails`), and a condition that runs a choice again (`choice_fails`).
-/

namespace Cleap.Tests.REP23Separate

open Cleap.Bridge.REP23
open Cleap.Source
open Cleap.Source.Examples (v0)
open Cleap.Source.Unknowns (v1)
open Cleap.Bridge.PairResultRun (Γ2 sharedP twoFreeP)

/-! ## The residual pairs -/

/-- `(u, u)`. -/
def diag : Residual 1 := ⟨.one, v0, v0⟩
/-- `(u, v)`. -/
def indep : Residual 2 := ⟨.one, v1, v0⟩
/-- `(u, u)` beside a private bit that nothing reads. -/
def padded : Residual 2 := ⟨.one, v1, v1⟩
/-- `(u, u)` beside a private bit that the condition makes `0`. -/
def pinned : Residual 2 := ⟨.eq v0 (lit false), v1, v1⟩

theorem read0 {Γ : Ctx} {ρ : Env Γ} {b x : Bool} : Derives (.cons (bitV b) ρ) v0 (bitV x) ↔ x = b :=
  Derives.var_iff.trans (bitV_le.trans eq_comm)

theorem read1 {Γ : Ctx} {ρ : Env Γ} {b c x : Bool} :
    Derives (.cons (bitV c) (.cons (bitV b) ρ)) v1 (bitV x) ↔ x = b :=
  Derives.var_iff.trans (bitV_le.trans eq_comm)

theorem diag_ext (b : Bool) (σ : Valu 0) (x y : Bool) : diag.Ext (b, σ) x y ↔ x = b ∧ y = b :=
  ⟨fun h => ⟨read0.mp h.2.1, read0.mp h.2.2⟩, fun h => ⟨.one, read0.mpr h.1, read0.mpr h.2⟩⟩

theorem indep_ext (b c : Bool) (σ : Valu 0) (x y : Bool) : indep.Ext (c, b, σ) x y ↔ x = b ∧ y = c :=
  ⟨fun h => ⟨read1.mp h.2.1, read0.mp h.2.2⟩, fun h => ⟨.one, read1.mpr h.1, read0.mpr h.2⟩⟩

theorem padded_ext (b c : Bool) (σ : Valu 0) (x y : Bool) : padded.Ext (c, b, σ) x y ↔ x = b ∧ y = b :=
  ⟨fun h => ⟨read1.mp h.2.1, read1.mp h.2.2⟩, fun h => ⟨.one, read1.mpr h.1, read1.mpr h.2⟩⟩

theorem pinned_ext (b c : Bool) (σ : Valu 0) (x y : Bool) :
    pinned.Ext (c, b, σ) x y ↔ c = false ∧ x = b ∧ y = b :=
  ⟨fun h => ⟨(read0.mp (eq_lit.mp h.1)).symm, read1.mp h.2.1, read1.mp h.2.2⟩,
    fun h => ⟨eq_lit.mpr (read0.mpr h.1.symm), read1.mpr h.2.1, read1.mpr h.2.2⟩⟩

theorem diag_rel (x y : Bool) : Joint diag.prog x y ↔ x = y := by
  rw [Residual.rel_iff]
  constructor
  · rintro ⟨⟨b, σ⟩, h⟩
    obtain ⟨rfl, rfl⟩ := (diag_ext b σ x y).mp h
    rfl
  · rintro rfl
    exact ⟨(x, ()), (diag_ext _ _ _ _).mpr ⟨rfl, rfl⟩⟩

theorem indep_rel (x y : Bool) : Joint indep.prog x y :=
  indep.rel_iff.mpr ⟨(y, x, ()), (indep_ext _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- They are the shared and the independent pair of the library, `let x := free; (x, x)` and `(free, free)`. -/
theorem library_pairs : SameRel diag.prog PairObs.sharedFree ∧ SameRel indep.prog PairObs.twoFree := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [diag_rel, Joint, PairObs.sharedFree_obs]
    cases x <;> cases y <;> simp [bitV]
  · refine iff_of_true (indep_rel x y) ?_
    rw [Joint, PairObs.twoFree_obs]
    cases x <;> cases y <;> simp [bitV]

/-! ## Diagonal against independent -/

/-- **Both have full projections.** -/
theorem same_projections : (∀ x, (∃ y, Joint diag.prog x y) ∧ ∃ y, Joint indep.prog x y) ∧
    ∀ y, (∃ x, Joint diag.prog x y) ∧ ∃ x, Joint indep.prog x y :=
  ⟨fun x => ⟨⟨x, (diag_rel _ _).mpr rfl⟩, x, indep_rel _ _⟩, fun y => ⟨⟨y, (diag_rel _ _).mpr rfl⟩, y, indep_rel _ _⟩⟩

/-- **No single test tells them apart**, so tests without conjunction don't decide the relation. -/
theorem one_test_fails (t : Test) : HasAnswer (refine t diag.prog) ∧ HasAnswer (refine t indep.prog) := by
  cases t with
  | fst b => exact ⟨hasAnswer_iff.mpr ⟨b, b, rel_refine.mpr ⟨(diag_rel _ _).mpr rfl, rfl⟩⟩,
      hasAnswer_iff.mpr ⟨b, b, rel_refine.mpr ⟨indep_rel _ _, rfl⟩⟩⟩
  | snd b => exact ⟨hasAnswer_iff.mpr ⟨b, b, rel_refine.mpr ⟨(diag_rel _ _).mpr rfl, rfl⟩⟩,
      hasAnswer_iff.mpr ⟨b, b, rel_refine.mpr ⟨indep_rel _ _, rfl⟩⟩⟩

/-- **One test for each field does**: the second field `1`, and then the first `0`. -/
theorem two_tests_tell : ¬ HasAnswer (refines [.snd true, .fst false] diag.prog) ∧
    HasAnswer (refines [.snd true, .fst false] indep.prog) := by
  constructor
  · intro h
    obtain ⟨x, y, h⟩ := hasAnswer_iff.mp h
    obtain ⟨h, hs⟩ := rel_refines.mp h
    have hy : y = true := hs (.snd true) List.mem_cons_self
    have hx : x = false := hs (.fst false) (List.mem_cons_of_mem _ List.mem_cons_self)
    subst hx hy
    cases (diag_rel _ _).mp h
  · refine hasAnswer_iff.mpr ⟨false, true, rel_refines.mpr ⟨indep_rel _ _, fun t ht => ?_⟩⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · cases List.mem_singleton.mp ht
      rfl

theorem not_same : ¬ SameRel diag.prog indep.prog :=
  fun h => two_tests_tell.1 ((rel_iff_tests.mp h _).mpr two_tests_tell.2)

/-- **A second read**: the second field is refined to `b` and then the first field is read. -/
def second (b : Bool) (e : Tm [] Bits) : Tm [] .bit := .let_ (refine (.snd b) e) (.fst v0)

theorem diag_defined : diag.Defined := fun (b, _) _ => ⟨⟨b, read0.mpr rfl⟩, b, read0.mpr rfl⟩
theorem indep_defined : indep.Defined := fun (c, b, _) _ => ⟨⟨b, read1.mpr rfl⟩, c, read0.mpr rfl⟩
theorem padded_defined : padded.Defined := fun (_, b, _) _ => ⟨⟨b, read1.mpr rfl⟩, b, read1.mpr rfl⟩
theorem pinned_defined : pinned.Defined := fun (_, b, _) _ => ⟨⟨b, read1.mpr rfl⟩, b, read1.mpr rfl⟩

/-- Reading the first field of a whole program gives its projection. -/
theorem read_fst {e : Tm [] Bits} (h : Whole e) (x : Bool) : Obs (.let_ e (.fst v0)) (bitV x) ↔ ∃ y, Joint e x y := by
  constructor
  · rintro ⟨-, hd⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp hd
    rcases Derives.fst_iff.mp hb with hb | hb
    · exact absurd hb (total_bitV x).ne_bot
    · have hl := Derives.var_iff.mp hb
      rcases h u hu with rfl | ⟨v, hv, hl'⟩
      · cases hl
      · obtain ⟨x', y, rfl⟩ := total_bits hv.1
        cases hl.trans hl' with
        | pair h₁ _ => exact ⟨y, bitV_le.mp h₁ ▸ hv⟩
  · rintro ⟨y, hv⟩
    exact ⟨total_bitV x, .let_ hv.2 (.fst (.var (.pair (Le.refl _) .bot)))⟩

/-- On the diagonal the refined field fixes the other one. -/
theorem second_diag (b x : Bool) : Obs (second b diag.prog) (bitV x) ↔ x = b := by
  refine (read_fst (diag_defined.whole.refine _) x).trans ?_
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h, hy⟩ := rel_refine.mp h
    exact ((diag_rel _ _).mp h).trans hy
  · rintro rfl
    exact ⟨x, rel_refine.mpr ⟨(diag_rel _ _).mpr rfl, rfl⟩⟩

/-- On the independent pair it says nothing about the other one. -/
theorem second_indep (b x : Bool) : Obs (second b indep.prog) (bitV x) :=
  (read_fst (indep_defined.whole.refine _) x).mpr ⟨b, rel_refine.mpr ⟨indep_rel _ _, rfl⟩⟩

/-- **The running programs** with one hole in both fields and with a hole in each differ in the same way. -/
theorem running : (∀ x y, KicsLean.answers Γ2 sharedP (x, y) ↔ x = y) ∧
    ∀ x y, KicsLean.answers Γ2 twoFreeP (x, y) :=
  ⟨fun x y => (rel_answers Cleap.Bridge.PairSource.shared_source x y).symm.trans
      ((library_pairs.1 x y).symm.trans (diag_rel x y)),
    fun x y => (rel_answers Cleap.Bridge.PairSource.twoFree_source x y).mp ((library_pairs.2 x y).mp (indep_rel x y))⟩

/-! ## Each of the four pairs of tests is needed -/

/-- The program `(x, y)` with known fields and the program `failed` differ after the tests for `(x, y)`, and agree after
the tests for any other pair. -/
theorem each_needed (x y : Bool) :
    HasAnswer (refines (single x y) (.pair (lit x) (lit y))) ∧ ¬ HasAnswer (refines (single x y) .failed) ∧
      ∀ x' y', ¬ (x' = x ∧ y' = y) →
        ¬ HasAnswer (refines (single x' y') (.pair (lit x) (lit y))) ∧
          ¬ HasAnswer (refines (single x' y') .failed) := by
  have none (x y : Bool) : ¬ Joint .failed x y := fun h => by cases Derives.failed_iff.mp h.2
  have one (x' y' : Bool) : Joint (.pair (lit x) (lit y)) x' y' ↔ x' = x ∧ y' = y := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := Derives.pair_pair_iff.mp h.2
      exact ⟨(bitV_le.mp (lit_iff.mp h₁)).symm, (bitV_le.mp (lit_iff.mp h₂)).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨.pair (total_bitV _) (total_bitV _),
        Derives.pair_pair_iff.mpr ⟨lit_iff.mpr (Le.refl _), lit_iff.mpr (Le.refl _)⟩⟩
  refine ⟨hasAnswer_single.mpr ((one x y).mpr ⟨rfl, rfl⟩), fun h => none x y (hasAnswer_single.mp h),
    fun x' y' hn => ?_⟩
  exact ⟨fun h => hn ((one x' y').mp (hasAnswer_single.mp h)), fun h => none x' y' (hasAnswer_single.mp h)⟩

/-! ## An unused private bit, and a client that counts -/

theorem padded_unused : Unused diag padded := fun c (b, σ) x y =>
  (padded_ext b c σ x y).trans (diag_ext b σ x y).symm

/-- **Every source client agrees** on the pair with and without the unused bit. -/
theorem padded_clients {a : Ty} (t : Tm [Bits] a) (v : Val a) :
    Obs (.let_ padded.prog t) v ↔ Obs (.let_ diag.prog t) v :=
  (every_client_iff padded_defined.whole diag_defined.whole).mp padded_unused.sameRel t v

/-- **A client that counts extensions tells more than the relation**: `(0, 0)` has two extensions with the unused bit
and one without. -/
theorem count_tells : SameRel padded.prog diag.prog ∧ Twice padded false false ∧ ¬ Twice diag false false := by
  refine ⟨padded_unused.sameRel, padded_unused.twice ((diag_rel _ _).mpr rfl), ?_⟩
  · rintro ⟨⟨b, ⟨⟩⟩, ⟨c, ⟨⟩⟩, hne, h, h'⟩
    cases ((diag_ext _ _ _ _).mp h).1
    cases ((diag_ext _ _ _ _).mp h').1
    exact hne rfl

/-! ## A client that is shown a hidden bit -/

/-- The program that returns the innermost private bit beside the pair. -/
def shown (r : Residual 2) : Tm [] (.pair Bits .bit) := close 2 (.guard r.cond (.pair (.pair r.fst r.snd) v0))

theorem pinned_same : SameRel pinned.prog padded.prog := fun x y => by
  rw [Residual.rel_iff, Residual.rel_iff]
  constructor
  · rintro ⟨⟨c, b, σ⟩, h⟩
    exact ⟨(c, b, σ), (padded_ext _ _ _ _ _).mpr ((pinned_ext _ _ _ _ _).mp h).2⟩
  · rintro ⟨⟨c, b, σ⟩, h⟩
    exact ⟨(false, b, σ), (pinned_ext _ _ _ _ _).mpr ⟨rfl, (padded_ext _ _ _ _ _).mp h⟩⟩

/-- **A client that sees a hidden bit tells more than the relation**: the two pairs have the same relation, and the
hidden bit can be `1` in only one of them. -/
theorem hidden_tells : SameRel pinned.prog padded.prog ∧
    Obs (shown padded) (.pair (.pair .zero .zero) .one) ∧ ¬ Obs (shown pinned) (.pair (.pair .zero .zero) .one) := by
  have ht : Total (Val.pair (Val.pair Val.zero Val.zero) Val.one) := .pair (.pair .zero .zero) .one
  refine ⟨pinned_same, ⟨ht, (close_iff 2 _).mpr ⟨(true, false, ()), ?_⟩⟩, fun h => ?_⟩
  · have h₀ := (read1 (ρ := .nil) (b := false) (c := true) (x := false)).mpr rfl
    exact .guard .one (.pair (.pair h₀ h₀) ((read0 (x := true)).mpr rfl))
  · obtain ⟨⟨c, b, σ⟩, h⟩ := (close_iff 2 _).mp h.2
    obtain ⟨hc, hp⟩ := Unknowns.guard_total ht h
    have h₁ : true = c := read0.mp (Derives.pair_pair_iff.mp hp).2
    have h₀ : false = c := read0.mp (eq_lit.mp hc)
    cases h₁.trans h₀.symm

/-! ## A client that reads one field only -/

/-- **`Whole` can't be dropped.** `(zero, failed)` and `failed` have the same relation, the empty one, so no list of
tests tells them apart. A client that reads the first field only does. -/
theorem lazy_tells : SameRel PairObs.zeroFailed .failed ∧
    (∀ ts, HasAnswer (refines ts PairObs.zeroFailed) ↔ HasAnswer (refines ts .failed)) ∧
    Obs (.let_ PairObs.zeroFailed (.fst v0)) .zero ∧ ¬ Obs (.let_ (.failed : Tm [] Bits) (.fst v0)) .zero := by
  have h : SameRel PairObs.zeroFailed .failed := fun x y =>
    iff_of_false (PairObs.zeroFailed_obs _) fun h => by cases Derives.failed_iff.mp h.2
  refine ⟨h, rel_iff_tests.mp h, ⟨.zero, .let_ PairObs.zeroFailed_partial (.fst (.var (Le.refl _)))⟩, fun h => ?_⟩
  obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h.2
  cases Derives.failed_iff.mp hu
  rcases Derives.fst_iff.mp hb with hb | hb
  · cases hb
  · cases Derives.var_iff.mp hb

theorem not_whole : ¬ Whole PairObs.zeroFailed := fun h => by
  rcases h _ PairObs.zeroFailed_partial with h | ⟨v, hv, -⟩
  · cases h
  · exact PairObs.zeroFailed_obs v hv

/-! ## Refinements that run something again -/

/-- The wrong refinement: the pair in the test and the pair in the result are two runs of `e`. -/
def rerun (b : Bool) (e : Tm [] Bits) : Tm [] Bits := .guard (.eq (.snd e) (lit b)) e

/-- **The pair must be bound once.** After the wrong refinement to second field `1`, the pair `(0, 0)` is
still there. -/
theorem rerun_fails : Joint (rerun true diag.prog) false false ∧
    ¬ Joint (refine (.snd true) diag.prog) false false := by
  have h (b : Bool) : Derives .nil diag.prog (.pair (bitV b) (bitV b)) := ((diag_rel b b).mpr rfl).2
  refine ⟨⟨.pair .zero .zero, .guard ?_ (h false)⟩, fun h => ?_⟩
  · exact eq_lit.mpr (.snd ((h true).mono (.pair .bot (Le.refl _))))
  · cases (rel_refine.mp h).2

/-- A first field that chooses. -/
def choosing : Residual 0 := ⟨.one, .coin, .zero⟩

/-- **`Fixed` can't be dropped** for the refinement of the condition: the test passes with one choice and the field is
then read with the other. -/
theorem choice_fails : Joint (choosing.refine (.fst true)).prog false false ∧
    ¬ Joint (refine (.fst true) choosing.prog) false false ∧ ¬ choosing.Fixed := by
  have h₀ : Derives .nil choosing.fst .zero := .choiceL .zero
  have h₁ : Derives .nil choosing.fst .one := .choiceR .one
  refine ⟨(Residual.rel_iff _).mpr ⟨(), .guard .one (eq_lit.mpr h₁), h₀, .zero⟩, fun h => ?_, fun h => ?_⟩
  · cases (rel_refine.mp h).2
  · cases (h () false true).1 h₀ h₁

/-- The pairs of variables are fixed, so there both refinements agree. -/
theorem diag_fixed : diag.Fixed := fun (_, _) _ _ =>
  ⟨fun h h' => (read0.mp h).trans (read0.mp h').symm, fun h h' => (read0.mp h).trans (read0.mp h').symm⟩

example (t : Test) : SameRel (diag.refine t).prog (refine t diag.prog) := Residual.refine_prog diag_fixed t

end Cleap.Tests.REP23Separate

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.REP23.rel_iff_tests' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.rel_iff_tests
/-- info: 'Cleap.Bridge.REP23.rel_iff_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.rel_iff_two
/-- info: 'Cleap.Bridge.REP23.every_client_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.every_client_iff
/-- info: 'Cleap.Bridge.REP23.rel_refines' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.rel_refines
/-- info: 'Cleap.Bridge.REP23.refines_append' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.refines_append
/-- info: 'Cleap.Bridge.REP23.Residual.rel_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.Residual.rel_iff
/-- info: 'Cleap.Bridge.REP23.Residual.refine_prog' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.Residual.refine_prog
/-- info: 'Cleap.Bridge.REP23.Unused.sameRel' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.Unused.sameRel
/-- info: 'Cleap.Bridge.REP23.answers_iff_tests' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.REP23.answers_iff_tests
/-- info: 'Cleap.Tests.REP23Separate.two_tests_tell' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.two_tests_tell
/-- info: 'Cleap.Tests.REP23Separate.count_tells' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.count_tells
/-- info: 'Cleap.Tests.REP23Separate.hidden_tells' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.hidden_tells
/-- info: 'Cleap.Tests.REP23Separate.lazy_tells' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.lazy_tells
/-- info: 'Cleap.Tests.REP23Separate.rerun_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.rerun_fails
/-- info: 'Cleap.Tests.REP23Separate.choice_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.choice_fails
/-- info: 'Cleap.Tests.REP23Separate.running' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP23Separate.running
