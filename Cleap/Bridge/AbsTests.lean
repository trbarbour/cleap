import Cleap.Bridge.AbsRules
import Cleap.Bridge.NEG4Atom

/-!
# Cleap.Bridge.AbsTests: the tests of step A1 (C1–C5, T1–T5)

doc/TASK-A1.md. The rules are in `Cleap/Bridge/AbsRules.lean`; the bounds in
`Cleap/Bridge/NEG3Complement.lean` (`Lin`, `Lin.compl`) and `Cleap/Bridge/NEG4Atom.lean` (`toLin`).
T6 (NEG4's and G4's absence tests, unchanged) is `Cleap/Bridge/NEG4Tests.lean` and
`Cleap/Bridge/G4Query.lean`, which build unchanged.

The query of C3 has one public input `x` and a private unknown `y`:
`let y := free; atom!(1 ≤ y) &> atom!(y ≤ 0) &> body`. In the source syntax an atom is
`Σ c · v + k rel 0`, so `1 ≤ y` is `-y + 1 ≤ 0` and `y ≤ 0` is `y + 0 ≤ 0`.
-/

open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (toLin toLin_truth)
open Cleap.Bridge.AbsRules

namespace Cleap.Bridge.AbsTests

/-! ## The query of C3 and its neighbour -/

/-- The context under the private binding: `y` (here), then the public input `x`. -/
abbrev Γy : Ctx := [.nat, .nat]

/-- `1 ≤ y`, written `-y + 1 ≤ 0`. -/
def geY1 : Tm Γy .bit := .atom .le [(-1, .here)] 1

/-- `y ≤ 0`. -/
def leY0 : Tm Γy .bit := .atom .le [(1, .here)] 0

/-- `y ≤ 1`, written `y - 1 ≤ 0`. -/
def leY1 : Tm Γy .bit := .atom .le [(1, .here)] (-1)

/-- An unbounded generator: a fresh unknown number. -/
def gen : Tm Γy .nat := .free

/-- **C3's query**, for any body. -/
def c3 (body : Tm Γy .nat) : Tm [.nat] .nat := .let_ .free (.guard geY1 (.guard leY0 body))

/-- **T1's neighbour**: `1 ≤ y ∧ y ≤ 1`, returning `y`. -/
def t1 : Tm [.nat] .nat := .let_ .free (.guard geY1 (.guard leY1 (.var .here)))

/-! ## C3: absence at every input -/

theorem srcLin_geY1 (ρ : Env [.nat]) : srcLin ρ ⟨.le, [(-1, .here)], 1⟩ = .ok (.ge 1) := rfl
theorem srcLin_leY0 (ρ : Env [.nat]) : srcLin ρ ⟨.le, [(1, .here)], 0⟩ = .ok (.le 0) := rfl

/-- **C3**, the rule, for **every** body and at **every** input: the private-binding rule with the
joint rule under it. The body may hold an unbounded generator: it is never inspected. -/
theorem c3_rule (body : Tm Γy .nat) (ρ : Env [.nat]) : AbsRuleA (.letFree .guardJoint) ρ (c3 body) := by
  refine .letFree fun u => .guardJoint fun hall => ?_
  have h₁ := hall ⟨.le, [(-1, .here)], 1⟩ (.head _)
  have h₂ := hall ⟨.le, [(1, .here)], 0⟩ (.tail _ (.head _))
  obtain ⟨n, hn, hge⟩ := (srcLin_truth (srcLin_geY1 ρ) u).mp h₁
  obtain ⟨m, hm, hle⟩ := (srcLin_truth (srcLin_leY0 ρ) u).mp h₂
  rw [hn] at hm; cases hm
  exact absurd (Nat.le_trans hge hle) (by decide)

/-- **C3**, as exclusion: at every input, no total value. -/
theorem c3_excl (body : Tm Γy .nat) (ρ : Env [.nat]) : Excl ρ (c3 body) := (c3_rule body ρ).excl

/-- **C3**, from the checker, with the unbounded generator as the body, at every input: the checker
finds the certificate by the bounds procedure (`x ≥ 1` meet `x ≤ 0` is empty). -/
theorem c3_checker (ρ : Env [.nat]) : absCert? ρ (c3 gen) = some (.letFree .guardJoint) := rfl

/-- **C3** at every input numeral: no value of the user's graph. -/
theorem c3_absent (x : Nat) (v : Val .nat) : ¬ Cleap.Bridge.Graph.numGraph (c3 gen) x v :=
  absent_numGraph (c3_checker _) v

/-- **C3** through the absence request (`absSpecA`): at every public valuation, absence. -/
theorem c3_absent_spec {A : KicsLean.Valuation → Prop} {p : List Nat} {ρ : KicsLean.Valuation}
    (hρ : KicsLean.NegProjection.Public A (Cleap.Bridge.Graph.iface p) ρ) :
    KicsLean.Complement.Absent (Cleap.Bridge.NEG4Absence.srcSpec A (c3 gen) p) ρ :=
  absent_of_cert hρ (c3_checker _)

/-- **L4, no single atom is false**: each conjunct alone is satisfied by some `y` (`1` and `0`),
so neither NEG4 rule applies to it, at any input. -/
theorem c3_no_single (ρ : Env [.nat]) :
    Derives (.cons (Val.ofNat 1) ρ) geY1 .one ∧ Derives (.cons (Val.ofNat 0) ρ) leY0 .one ∧
    absCert? ρ (.let_ .free (.guard geY1 gen)) = none ∧
    absCert? ρ (.let_ .free (.guard leY0 gen)) = none :=
  ⟨.atom rfl rfl, .atom rfl rfl, rfl, rfl⟩

/-- `y ≤ x` then `x + 1 ≤ y`: jointly unsatisfiable at every input, with the bounds computed from the
input (F1 of the report). -/
def outer : Tm [.nat] .nat :=
  .let_ .free (.guard (.atom .le [(1, .here), (-1, .there .here)] 0)
    (.guard (.atom .le [(-1, .here), (1, .there .here)] 1) gen))

/-- The bounds procedure reads the outer variable in the environment: certified at the inputs `0`
and `5`, and at an undefined input (`⊥`), where both atoms are false. -/
theorem outer_checker :
    absCert? (.cons (Val.ofNat 0) .nil) outer = some (.letFree .guardJoint) ∧
    absCert? (.cons (Val.ofNat 5) .nil) outer = some (.letFree .guardJoint) ∧
    absCert? (.cons .bot .nil) outer = some (.letFree .guardJoint) :=
  ⟨rfl, rfl, rfl⟩

/-! ## T1: the neighbour is not absent -/

/-- **T1.** `1 ≤ y ∧ y ≤ 1`: the procedure finds no certificate; the joint premise fails at `y = 1`
(`jointEmpty_complete`); and the result `y = 1` is exhibited at every input. -/
theorem t1_not_absent (ρ : Env [.nat]) :
    absCert? ρ t1 = none ∧
    (∃ n, ∀ c ∈ leadAtoms (.guard geY1 (.guard leY1 (.var .here)) : Tm Γy .nat),
      c.Holds (.cons (Val.ofNat n) ρ)) ∧
    Derives ρ t1 (Val.ofNat 1) ∧ ¬ ∃ c, AbsRuleA c ρ t1 := by
  have hd : Derives ρ t1 (Val.ofNat 1) :=
    .let_ (u := Val.ofNat 1) .free (.guard (.atom rfl rfl) (.guard (.atom rfl rfl)
      (.var (Cleap.Source.Le.refl _))))
  exact ⟨rfl, jointEmpty_complete (bs := [.ge 1, .le 1]) rfl rfl, hd,
    fun ⟨_, h⟩ => h.excl _ (Total.ofNat 1) hd⟩

/-! ## C1: failure, choice, joint guards -/

/-- **C1, L2.** `failed` is absent; its certificate. -/
theorem c1_fail (ρ : Env [.nat]) : absCert? ρ (.failed : Tm [.nat] .nat) = some .fail ∧
    Excl ρ (.failed : Tm [.nat] .nat) :=
  ⟨rfl, fail_excl⟩

/-- **C1, L3.** A choice of two absent alternatives (C3's query and `failed`) is absent. -/
theorem c1_choice (ρ : Env [.nat]) :
    absCert? ρ (.choice (c3 gen) .failed) = some (.choice (.letFree .guardJoint) .fail) :=
  rfl

/-! ## T2: a choice with one absent alternative -/

/-- **T2.** `failed ? 0`: not absent. The checker finds nothing, and `0` is derived. -/
theorem t2 (ρ : Env [.nat]) :
    absCert? ρ (.choice .failed .nzero : Tm [.nat] .nat) = none ∧
    Derives ρ (.choice .failed .nzero : Tm [.nat] .nat) .nzero ∧
    ¬ ∃ c, AbsRuleA c ρ (.choice .failed .nzero : Tm [.nat] .nat) :=
  ⟨rfl, .choiceR .nzero, fun ⟨_, h⟩ => h.excl _ .nzero (.choiceR .nzero)⟩

/-! ## C4, T3: totality, and cases on the input -/

/-- `(0, failed)`. -/
def pairFail : Tm [.nat] (.pair .nat .nat) := .pair .nzero .failed

/-- **T3.** A pair with a failing second component: no total result (absent as a total request),
while the incomplete observation `(0, ⊥)` is derived. -/
theorem t3 (ρ : Env [.nat]) :
    absCert? ρ pairFail = some (.pairSnd .fail) ∧ Excl ρ pairFail ∧
    Derives ρ pairFail (.pair .nzero .bot) ∧ Total (Val.nzero) :=
  ⟨rfl, (absCert?_sound (c := .pairSnd .fail) rfl).excl, .pair .nzero .bot, .nzero⟩

/-- `match x with | 0 => failed | n + 1 => n`. -/
def caseX : Tm [.nat] .nat := .caseNat (.var .here) .failed (.var .here)

/-- **C4, L7.** At the input `0`, the selected branch is absent, so the match is; at the input `3`,
the selected branch isn't, and `2` is derived. -/
theorem c4_case :
    absCert? (.cons (Val.ofNat 0) .nil) caseX = some (.caseZero .fail) ∧
    Excl (.cons (Val.ofNat 0) .nil) caseX ∧
    absCert? (.cons (Val.ofNat 3) .nil) caseX = none ∧
    Derives (.cons (Val.ofNat 3) .nil) caseX (Val.ofNat 2) :=
  ⟨rfl, (absCert?_sound (c := .caseZero .fail) rfl).excl, rfl,
    .caseSucc (u := Val.ofNat 2) (.var (Cleap.Source.Le.refl _)) (.var (Cleap.Source.Le.refl _))⟩

/-- **C4, L7**, a successor branch with C3's query below: absent at every input that is a successor. -/
theorem c4_caseSucc (n : Nat) :
    absCert? (.cons (Val.ofNat (n + 1)) .nil)
        (.caseNat (.var .here) .nzero (.let_ .free (.guard (.atom .le [(-1, .here)] 1)
          (.guard (.atom .le [(1, .here)] 0) .free))) : Tm [.nat] .nat) =
      some (.caseSucc (.letFree .guardJoint)) :=
  rfl

/-! ## C5, T4: bounds with false and intervals; equality -/

/-- The root `[0]`. -/
abbrev x0 : KicsLean.ID := .prog [0]

/-- **T4.** `2x - 3 = 0`: false; `2x - 4 = 0`: the singleton `2`; `x = 0` and `2x = 0` at endpoint
zero: the singleton `0`; `-3x + 6 = 0`: the singleton `2`; `x + y = 0` with `y` another ID (a
non-numeral operand): refused by name. -/
theorem t4 :
    toLin x0 ⟨[(x0, 2)], -3, .eq⟩ = .ok .ff ∧
    toLin x0 ⟨[(x0, 2)], -4, .eq⟩ = .ok (.iv 2 2) ∧
    toLin x0 ⟨[(x0, 1)], 0, .eq⟩ = .ok (.iv 0 0) ∧
    toLin x0 ⟨[(x0, 2)], 0, .eq⟩ = .ok (.iv 0 0) ∧
    toLin x0 ⟨[(x0, -3)], 6, .eq⟩ = .ok (.iv 2 2) ∧
    toLin x0 ⟨[(x0, 1), (.prog [1], 1)], 0, .eq⟩ = .error (.otherId (.prog [1])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [toLin, Cleap.Bridge.NEG4Atom.coeffSum] <;> rfl

/-- **C5, T4**, the meaning: `2x - 4 = 0` holds exactly where the root decodes to `2`; `2x - 3 = 0`
nowhere. Both directions, at every valuation. -/
theorem t4_meaning (σ : KicsLean.Valuation) :
    (KicsLean.LinAtom.truth σ ⟨[(x0, 2)], -4, .eq⟩ = true ↔
      ∃ n, KicsLean.N.L.decode (σ x0) = some n ∧ 2 ≤ n ∧ n ≤ 2) ∧
    KicsLean.LinAtom.truth σ ⟨[(x0, 2)], -3, .eq⟩ = false :=
  ⟨toLin_truth t4.2.1 σ, Bool.eq_false_iff.mpr fun h =>
    let ⟨_, _, hf⟩ := (toLin_truth t4.1 σ).mp h; hf⟩

/-- **C5, L8**, the complement: an interval away from zero has two alternatives, at zero one; false
has the whole domain; true has none. -/
theorem c5_compl :
    (Lin.iv 2 5).compl = [.le 1, .ge 6] ∧ (Lin.iv 0 5).compl = [.ge 6] ∧
    Lin.ff.compl = [.ge 0] ∧ (Lin.ge 0).compl = [] ∧
    ∀ n, (Lin.iv 2 5).negHolds n ↔ ¬ (Lin.iv 2 5).holds n :=
  ⟨rfl, rfl, rfl, rfl, Lin.negHolds_iff _⟩

/-- **C5, L9, at the source**: under a private unknown, `2 * y = 3` has no solution, so the checker
certifies absence at every input; `2 * y = 4` has the solution `2`. -/
theorem c5_src (ρ : Env [.nat]) :
    absCert? ρ (.let_ .free (.guard (.atom .eq [(2, .here)] (-3)) gen) : Tm [.nat] .nat) =
      some (.letFree .guardJoint) ∧
    absCert? ρ (.let_ .free (.guard (.atom .eq [(2, .here)] (-4)) gen) : Tm [.nat] .nat) = none ∧
    Derives ρ (.let_ .free (.guard (.atom .eq [(2, .here)] (-4)) gen) : Tm [.nat] .nat) .nzero :=
  ⟨rfl, rfl, .let_ (u := Val.ofNat 2) .free (.guard (.atom rfl rfl) .free)⟩

/-! ## T5: cancellation keeps demand (L10) -/

/-- **T5, at run time.** `x + y - y ≤ 0` over the root `x`: cancelling `y` would drop a read that
may fail; the translation refuses it by name. -/
theorem t5_runtime :
    toLin x0 ⟨[(x0, 1), (.prog [1], 1), (.prog [1], -1)], 0, .le⟩ = .error (.otherId (.prog [1])) := by
  simp only [toLin, Cleap.Bridge.NEG4Atom.coeffSum]; rfl

/-- `y + x - x ≤ 0` under the private binding. -/
def cancelAtom : Atom Γy := ⟨.le, [(1, .here), (1, .there .here), (-1, .there .here)], 0⟩

/-- **T5, at the source.** `y + x - x ≤ 0`, at an input `x` that is undefined (`⊥`): naive
cancellation gives `y ≤ 0`, which `y = 0` satisfies; the translation keeps `x`'s demand and gives
*false*, which is the atom's meaning: it holds at no `y`. At `x = 3` it is `y ≤ 0`. -/
theorem t5_source :
    srcLin (.cons .bot .nil) cancelAtom = .ok .ff ∧
    (∀ u, ¬ cancelAtom.Holds (.cons u (.cons .bot .nil))) ∧
    srcLin (.cons (Val.ofNat 3) .nil) cancelAtom = .ok (.le 0) ∧
    cancelAtom.Holds (.cons (Val.ofNat 0) (.cons (Val.ofNat 3) .nil)) :=
  ⟨rfl, fun u h => let ⟨_, _, hf⟩ := (srcLin_truth (c := cancelAtom) (b := .ff) rfl u).mp h; hf, rfl,
    .atom rfl rfl⟩

/-! ## Axioms (acceptance 1: no classical axiom) -/

/-- info: 'Cleap.Bridge.AbsRules.AbsRuleA.excl' depends on axioms: [propext] -/
#guard_msgs in #print axioms AbsRuleA.excl
/-- info: 'Cleap.Bridge.AbsRules.absCert?_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms absCert?_sound
/-- info: 'Cleap.Bridge.AbsRules.absent_of_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms absent_of_cert
/-- info: 'Cleap.Bridge.AbsRules.srcLin_truth' depends on axioms: [propext] -/
#guard_msgs in #print axioms srcLin_truth
/-- info: 'Cleap.Bridge.AbsTests.c3_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms c3_rule
/-- info: 'Cleap.Bridge.AbsTests.t1_not_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms t1_not_absent
/-- info: 'Cleap.Bridge.AbsTests.t4_meaning' depends on axioms: [propext] -/
#guard_msgs in #print axioms t4_meaning

end Cleap.Bridge.AbsTests
