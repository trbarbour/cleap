import Cleap.Bridge.NEG4Absence
import Cleap.Bridge.NEG4Atom
import Cleap.Bridge.NEG4ConflictA
import Cleap.Bridge.NEG4ConflictB
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.NEG4Tests: certified negative answers on examples (step NEG4; T1–T7, B4, B5)

doc/TASK-NEG4.md. The statements are in `KicsLean/NegCertified.lean` (NEG4.1, NEG4.3, NEG4.4),
`Cleap/Meta/NegClaim.lean` (NEG4.2), `Cleap/Bridge/NEG4Absence.lean` (NEG4.4, the rule) and
`Cleap/Bridge/NEG4Atom.lean` (NEG4.5). The examples are NEG3's (`Cleap/Bridge/NEG3Complement.lean`).

* **T1.** NEG3's open specification and the result true everywhere: graph valid, not evidence
  valid, its display not `NegSound`.
* **T2.** A successful upgrade for `x ≤ 3` (B2).
* **T3.** A false residual: valid of both kinds, no witness (N4).
* **T4.** `probeRun` registered for soundness and `negRun` for coverage of one specification: the
  strong claim refused, naming both runs; both rows from `negRun`: offered (N5).
* **T5.** The same claim kind registered from two conflicting imports: refused, naming both.
* **B3.** The exact decision of an atom.
* **B4.** `atom!(1 ≤ x) &> (let y : N := free; y)` with `x` public, at `x = 0`: absence, by the
  rule, with an unbounded generator in the body; nothing enumerated.
* **B5 (N9).** On the open predicate, an empty run covers the positive rules and refutes nothing.
* **T6.** The successor query: `(2, 4)` excluded; absence at `2` refused, since `(2, 3)` is a result.
* **T7.** Signed atoms: `-x + 1 ≤ 0` translated to `x ≥ 1` with meaning kept; `x + 1 ≤ 0` refused
  by name.
-/

open KicsLean (Valuation ID)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Graph (PosCovers)
open KicsLean.Complement
open Cleap.Bridge.NEG3Complement
open Cleap.Bridge.NEG4Absence
open Cleap.Bridge.NEG4Atom
open Cleap.Bridge.Graph (iface numGraph canonAt canonAt_root)
open Cleap.Source (Val Total)
open Cleap.Tests (N)
open Cleap.Std.N

set_option guard_msgs.diff false

namespace Cleap.Bridge.NEG4Tests

/-! ## T1: graph valid, not evidence valid, not `NegSound` (N1, N2) -/

/-- The result true everywhere, at unit. -/
def top : KicsLean.Graph.Result Unit := ⟨(), 0, fun _ => True, Option.none⟩

/-- T1: it is graph valid for the negative request of the open specification (¬False holds). -/
theorem t1_valid : Valid openSpec false top := ⟨rfl, trivial, fun _ _ _ h => h⟩

/-- T1: it is not evidence valid: its `sat` would have to give the declared evidence, `False`. -/
theorem t1_not_evValid : ¬ EvValid openSpec false top := fun h => h.2.2 (vAt 0) trivial trivial

/-- T1: a display of direct refutations with that one answer, no diagnostics, no remainder. -/
def t1 : RefutationDisplay openSpec false where
  answers := [top]
  valid res h := by rw [List.mem_singleton] at h; subst h; exact t1_valid
  diagnostics := []
  diag_gapped _ h := nomatch h
  remainder := []
  rem_marked _ h := nomatch h

/-- **T1.** Its run is not negatively sound, and the specification is not refutation complete, so
the upgrade (B2) is not available. -/
theorem t1_not_negSound : ¬ NegSound t1.run ∧ ¬ RefComplete openSpec :=
  ⟨fun h => h top (Or.inl (List.mem_singleton_self _)) rfl (vAt 0) trivial trivial,
   open_predicate.2.2.1⟩

/-- T1, what the display does certify: the graph guarantee (NEG3's `Display.resultsSound`). -/
example : KicsLean.Graph.ResultsSound openSpec.dom (openSpec.query false) t1.run.results :=
  t1.resultsSound

/-! ## T2: the upgrade for `x ≤ 3` (B2) -/

/-- The residual `x ≥ 4`, a direct refutation of `x ≤ 3`. -/
def ge4 : KicsLean.Graph.Result Unit := atomRes [0] (.ge 4)

theorem t2_valid : Valid le3 false ge4 :=
  ⟨rfl, trivial, fun σ _ (hs : 4 ≤ xAt [0] σ) (hg : xAt [0] σ ≤ 3) =>
    absurd (Nat.le_trans hs hg) (by decide)⟩

/-- A display of the one direct refutation. -/
def t2 : RefutationDisplay le3 false where
  answers := [ge4]
  valid res h := by rw [List.mem_singleton] at h; subst h; exact t2_valid
  diagnostics := []
  diag_gapped _ h := nomatch h
  remainder := []
  rem_marked _ h := nomatch h

/-- **T2.** Under refutation completeness, the answer is evidence valid, the display is an evidence
display, and its run is negatively sound (B1 after B2). -/
theorem t2_upgrade :
    EvValid le3 false ge4 ∧ NegSound (t2.upgrade (atom_refComplete _ _ _)).run :=
  ⟨t2_valid.evValid_of_refComplete (atom_refComplete _ _ _),
   EvDisplay.negSound _⟩

/-- T2, the evidence the upgrade found is the checked complement's: `x ≥ 4`. -/
example : (t2.upgrade (atom_refComplete _ _ _)).answers = [atomRes [0] (.ge 4)] := rfl

/-! ## T3: a false residual (N4) -/

/-- The residual whose condition is false. -/
def bot : KicsLean.Graph.Result Unit := ⟨(), 0, fun _ => False, Option.none⟩

/-- An evidence display of the false residual. -/
def t3 : EvDisplay le3 false where
  answers := [bot]
  valid res h := by
    rw [List.mem_singleton] at h; subst h
    exact evValid_of_unsat rfl trivial fun _ h => h
  diagnostics := []
  diag_gapped _ h := nomatch h
  remainder := []
  rem_marked _ h := nomatch h

/-- **T3.** Valid of both kinds; no witness; and its display answers nowhere, so it can't be
witnessed. -/
theorem t3_false :
    Valid le3 false bot ∧ EvValid le3 false bot ∧ (Witness le3 bot → False) ∧
      (∀ ρ, ¬ t3.run.rel () ρ) ∧ (t3.Witnessed → False) :=
  have hnr : ∀ ρ, ¬ t3.run.rel () ρ := fun ρ h => by
    obtain ⟨res, hm, -, ⟨_, _, _, hs⟩⟩ := t3.toDisplay.rel_answers h
    rw [List.mem_singleton.mp hm] at hs
    exact hs
  ⟨(evValid_of_unsat rfl trivial fun _ h => h).valid, evValid_of_unsat rfl trivial fun _ h => h,
   Witness.not_of_unsat fun _ h => h, hnr,
   fun w => hnr _ (w.rel (List.mem_singleton_self _))⟩

/-- T3, by contrast: an evidence display whose answer is `x ≥ 4` carries a witness. -/
def t3w : (t2.upgrade (atom_refComplete _ _ _)).Witnessed := fun res h =>
  have h' : res = ge4 := List.mem_singleton.mp h
  ⟨vAt 4, trivial, by subst h'; show 4 ≤ xAt [0] (vAt 4); rw [xAt_vAt]; exact Nat.le_refl 4⟩

/-! ## T4: run identity (N5) -/

/-- `x ≤ 3` again, for registrations from two runs. -/
def mixed : Spec Unit := atomSpec (fun _ => True) [0] (.le 3)

@[logic_neg_claim negSound mixed]
theorem mixed_negSound : NegSound (probeRun (fun _ => True) [0] (.le 3) 10) := probeRun_sound _ _ _ _

@[logic_neg_claim coversRules mixed]
theorem mixed_coversRules : NegCoversRules (negRun (fun _ => True) [0] (.le 3)) := negRun_covers _ _ _

@[logic_neg_claim refComplete mixed]
theorem mixed_refComplete : RefComplete mixed := atom_refComplete _ _ _

/--
info: negative claims of Cleap.Bridge.NEG4Tests.mixed:
  negSound (R⁻ → E⁻): registered Cleap.Bridge.NEG4Tests.mixed_negSound
    run: probeRun (fun x => True) [0] (Lin.le 3) 10
  coversRules (E⁻ → R⁻): registered Cleap.Bridge.NEG4Tests.mixed_coversRules
    run: negRun (fun x => True) [0] (Lin.le 3)
  refComplete (¬G → E⁻): registered Cleap.Bridge.NEG4Tests.mixed_refComplete
  complement (all three, one run): not registered
  refutesAll (¬G → R⁻): refused: negSound and coversRules are about two runs
    negSound run: probeRun (fun x => True) [0] (Lin.le 3) 10
    coversRules run: negRun (fun x => True) [0] (Lin.le 3)
-/
#guard_msgs in #logic_neg_claims mixed

-- T4, a second registration of one claim is refused, naming the first.
/--
error: logic: the claim negSound of `Cleap.Bridge.NEG4Tests.mixed` is already registered by `Cleap.Bridge.NEG4Tests.mixed_negSound`; `Cleap.Bridge.NEG4Tests.mixed_negSound'` is refused (N5 of doc/TASK-NEG4.md)
-/
#guard_msgs in
@[logic_neg_claim negSound mixed]
theorem mixed_negSound' : NegSound (negRun (fun _ => True) [0] (.le 3)) := negRun_sound _ _ _

/-- `x ≤ 3` once more, with both run-specific rows from `negRun`. -/
def single : Spec Unit := atomSpec (fun _ => True) [0] (.le 3)

@[logic_neg_claim negSound single]
theorem single_negSound : NegSound (negRun (fun _ => True) [0] (.le 3)) := negRun_sound _ _ _

@[logic_neg_claim coversRules single]
theorem single_coversRules : NegCoversRules (negRun (fun _ => True) [0] (.le 3)) := negRun_covers _ _ _

@[logic_neg_claim refComplete single]
theorem single_refComplete : RefComplete single := atom_refComplete _ _ _

/--
info: negative claims of Cleap.Bridge.NEG4Tests.single:
  negSound (R⁻ → E⁻): registered Cleap.Bridge.NEG4Tests.single_negSound
    run: negRun (fun x => True) [0] (Lin.le 3)
  coversRules (E⁻ → R⁻): registered Cleap.Bridge.NEG4Tests.single_coversRules
    run: negRun (fun x => True) [0] (Lin.le 3)
  refComplete (¬G → E⁻): registered Cleap.Bridge.NEG4Tests.single_refComplete
  complement (all three, one run): not registered
  refutesAll (¬G → R⁻): offered by KicsLean.Complement.refutesAll_of, for the one run of negSound and coversRules
    run: negRun (fun x => True) [0] (Lin.le 3)
-/
#guard_msgs in #logic_neg_claims single

/-- T4, why the refusal matters: the strong claim holds for the covering run, and the soundness row
was about another run, which doesn't meet it (`probeRun_not_covers`, NEG3). -/
example : RefutesAll (negRun (fun _ => True) [0] (.le 3)) ∧
    ¬ NegCoversRules (probeRun (fun _ => True) [0] (.le 0) 3) :=
  ⟨refutesAll_of (negRun_covers _ _ _) (atom_refComplete _ _ _), probeRun_not_covers⟩

/-! ## T5: conflicting imports (N5) -/

-- **T5.** `Cleap.Bridge.NEG4ConflictA` and `Cleap.Bridge.NEG4ConflictB` both register `negSound` of
-- `low`; this module imports both.
/--
error: logic: the claim negSound of `Cleap.Bridge.NEG3Complement.low` is registered 2 times, by `Cleap.Bridge.NEG4ConflictA.low_negSound_checked` (module `Cleap.Bridge.NEG4ConflictA`), `Cleap.Bridge.NEG4ConflictB.low_negSound_probe` (module `Cleap.Bridge.NEG4ConflictB`); registrations from conflicting imports are refused (N5 of doc/TASK-NEG4.md)
-/
#guard_msgs in #logic_neg_claims low

-- T5, and a third registration is refused for the same reason.
/--
error: logic: the claim negSound of `Cleap.Bridge.NEG3Complement.low` is registered 2 times, by `Cleap.Bridge.NEG4ConflictA.low_negSound_checked` (module `Cleap.Bridge.NEG4ConflictA`), `Cleap.Bridge.NEG4ConflictB.low_negSound_probe` (module `Cleap.Bridge.NEG4ConflictB`); registrations from conflicting imports are refused (N5 of doc/TASK-NEG4.md)
-/
#guard_msgs in
@[logic_neg_claim negSound low]
theorem low_negSound_third : NegSound (Run.empty low false) := negSound_empty

/-! ## B3: an exact decision (N6) -/

theorem posRun_sound (A : Valuation → Prop) (p : List Nat) (a : Lin) : PosSound (posRun A p a) := by
  rintro _ rfl - σ - hs
  exact hs

/-- **B3** for every atom: the checked pair of runs is an exact decision. -/
theorem atom_exactDecision (A : Valuation → Prop) (p : List Nat) (a : Lin) :
    ExactDecision (posRun A p a) (negRun A p a) :=
  ⟨atom_exactSplit A p a, posRun_sound A p a, negRun_sound A p a⟩

/-- B3 at `x = 5` for `x ≤ 3`: the negative answer, and the graph's negation. -/
example : (negRun (fun _ => True) [0] (.le 3)).rel () (vAt 5) ∧ ¬ le3.graph (vAt 5) () :=
  match (atom_exactDecision (fun _ => True) [0] (.le 3)).signed () trivial (vAt 5) (public_true _ _) with
  | .inl ⟨_, hg⟩ => absurd (show xAt [0] (vAt 5) ≤ 3 from hg) (by rw [xAt_vAt]; decide)
  | .inr h => h

/-- The renamed NEG3 theorem: a decision is its premise. -/
example : le3.graph (vAt 5) () ∨ (negRun (fun _ => True) [0] (.le 3)).rel () (vAt 5) :=
  le3_complement.graph_or_answer_of_decidable () trivial (vAt 5) (public_true _ _)
    (inferInstanceAs (Decidable (Lin.holds (.le 3) (xAt [0] (vAt 5)))))

/-! ## B4: absence by the guard rule (N7, N8) -/

/-- The query: a guard `1 ≤ x` on the public input, in front of a generator with no bound. -/
@[logic] def guarded : N := let x : N := free; atom!(1 ≤ x) &> (let y : N := free; y)

/--
info: #logic_graph Cleap.Bridge.NEG4Tests.guarded: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.NEG4Tests.guarded`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.NEG4Tests.guarded.opened`, `Cleap.Bridge.NEG4Tests.guarded.pubsTyped`)
Cleap.Bridge.NEG4Tests.guarded.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a local binding or a private unknown before the result); the claims stay over the source term
added: [Cleap.Bridge.NEG4Tests.guarded.pubs,
 Cleap.Bridge.NEG4Tests.guarded.sel,
 Cleap.Bridge.NEG4Tests.guarded.body,
 Cleap.Bridge.NEG4Tests.guarded.opened,
 Cleap.Bridge.NEG4Tests.guarded.graph,
 Cleap.Bridge.NEG4Tests.guarded.pubsTyped,
 Cleap.Bridge.NEG4Tests.guarded.pubsNodup,
 Cleap.Bridge.NEG4Tests.guarded.pub,
 Cleap.Bridge.NEG4Tests.guarded.pubTyped]
-/
#guard_msgs in
#logic_graph guarded public x

/-- The open body is the guard, in front of `let y := free; y`. -/
example : guarded.body = .guard (.atom .le [(-1, .here)] 1) (.let_ .free (.var .here)) := rfl

/-- **B4, for every body**: at the input `0` the check of `1 ≤ x` passes, whatever follows the
guard. -/
theorem b4_check (e : Cleap.Source.Tm [.nat] .nat) :
    absCheck (.cons (Val.ofNat 0) .nil) (.guard (.atom .le [(-1, .here)] 1) e) = true := rfl

/-- **B4.** At `x = 0`, `guarded` has no result: no observed value of the user's graph. The proof
is the rule's inversion; the generator in the body is never run. -/
theorem b4 (v : Val .nat) : ¬ numGraph guarded.body 0 v := absent_numGraph (b4_check _) v

/-- B4, through the absence request: at the valuation whose public root is `0`, the run of the
rule answers, and the answer establishes absence on the source graph. -/
theorem b4_request :
    (absRun (fun _ => True) guarded.body [0]).rel () (canonAt [0] 0) ∧
      Absent (srcSpec (fun _ => True) guarded.body [0]) (canonAt [0] 0) :=
  have hc : absCheck (envAt [0] (canonAt [0] 0)) guarded.body = true := by
    show absCheck (.cons (Cleap.Bridge.PVal.gval (canonAt [0] 0 (.prog [0]))) .nil) guarded.body = true
    rw [canonAt_root, Cleap.Bridge.Graph.gval_numeral]; rfl
  ⟨absRun_answers (public_true _ _) hc, absent_of_check (public_true _ _) hc⟩

/-- B4, the rule is no more than its premise: at `x = 1` the check fails, and `(1, 0)` is a result. -/
theorem b4_one : absCheck (.cons (Val.ofNat 1) .nil) guarded.body = false ∧
    numGraph guarded.body 1 (Val.ofNat 0) :=
  ⟨rfl, Cleap.Source.Total.ofNat 0,
    .guard (.atom (s := -1) rfl rfl) (.let_ (u := Val.ofNat 0) .free (.var (Cleap.Source.Le.refl _)))⟩

/-! ## B5: an empty search refutes nothing (N9) -/

/-- The open predicate's absence specification, with no absence rule. -/
def openNoResult : Spec Unit :=
  openSpec.noResult (fun _ => False) (fun _ _ _ h => h) (fun _ h => h.elim)

/-- **B5 (N9).** On the open predicate: the empty positive run covers the declared positive rules
(there are none) and is empty; the graph is refuted everywhere; yet no negatively sound run, of the
predicate or of its absence request, answers anywhere. The empty search is no negative evidence. -/
theorem b5 :
    PosCovers openSpec.dom (openSpec.query true) (Run.empty openSpec true).results () ∧
      (∀ ρ, ¬ (Run.empty openSpec true).rel () ρ) ∧ (∀ ρ, Absent openSpec ρ) ∧
      (∀ r : Run openSpec false, NegSound r → ∀ ρ, ¬ r.rel () ρ) ∧
      (∀ r : Run openNoResult false, NegSound r → ∀ ρ, ¬ r.rel () ρ) :=
  ⟨fun _ _ h => h.elim, fun ρ => Run.rel_empty () ρ, fun _ _ _ h => h,
   fun _ hs _ => hs.no_answer_of_noRules fun _ _ h => h,
   fun _ hs _ => hs.no_answer_of_noRules fun _ _ h => h⟩

/-! ## T6: the successor query (N7) -/

/-- **T6.** `(2, 4)` is excluded (NEG3's `t3`); absence at `2` is refused: the rule's check fails on
`succFree`'s body (its head is a `let`), and no negatively sound answer of any absence request of
`sf` exists at `2`, since `(2, 3)` is a result. -/
theorem t6 :
    NegSound Cleap.Bridge.NEG3Complement.t3 ∧
      Cleap.Bridge.NEG3Complement.t3.rel (Val.ofNat 4) at2 ∧
      absCheck (envAt [0] at2) Cleap.Bridge.G1Query.succFree.body = false ∧
      ∀ (negEv : Valuation → Prop) (hinv : sf.iface.Invariant negEv)
        (hexcl : ∀ ρ, negEv ρ → ¬ ∃ v, sf.obs v ∧ sf.graph ρ v)
        (r : Run (sf.noResult negEv hinv hexcl) false), NegSound r → ¬ r.rel () at2 :=
  ⟨t3_sound, t3_answer, rfl, fun _ _ _ _ hs h =>
    let ⟨v, hv, hg⟩ := t3_hiding_refused.2
    absent_of_answer hs h v hv hg⟩

/-! ## T7: signed atoms (N10) -/

/-- `-x + 1 ≤ 0` over the root `[0]`. -/
def negX : KicsLean.LinAtom := ⟨[(.prog [0], -1)], 1, .le⟩

/-- `x + 1 ≤ 0`: no natural number. -/
def xLeNeg1 : KicsLean.LinAtom := ⟨[(.prog [0], 1)], 1, .le⟩

/-- **T7.** `-x ≤ -1` translates to `x ≥ 1`, the bound of the runtime atom of `x ≥ 1`, with its
meaning kept; its checked complement is `x ≤ 0`. -/
theorem t7_negX : toLin (.prog [0]) negX = .ok (.ge 1) ∧
    ofLin (.prog [0]) (.ge 1) = some ⟨[(.prog [0], -1)], 1, .le⟩ ∧
    (Lin.ge 1).compl = [.le 0] ∧
    ∀ σ : Valuation, negX.truth σ = true ↔
      ∃ n, KicsLean.N.L.decode (σ (.prog [0])) = some n ∧ 1 ≤ n :=
  ⟨rfl, rfl, rfl, toLin_truth (b := .ge 1) rfl⟩

/-- **T7.** `x ≤ -1`: its naive translation `x ≤ -1` would leave the naturals. Until step A1 it was
refused by name; since A1 (L8) it translates to *false*, and the atom is false at every
valuation. -/
theorem t7_xLeNeg1 : toLin (.prog [0]) xLeNeg1 = .ok .ff ∧
    ∀ σ : Valuation, xLeNeg1.truth σ = false :=
  ⟨rfl, fun σ => Bool.eq_false_iff.mpr fun h =>
    let ⟨_, _, hf⟩ := (toLin_truth (x := .prog [0]) (b := .ff) rfl σ).mp h; hf⟩

/-- T7, the refusals, by name: another ID, a coefficient that sums to zero; and (since step A1,
L9) an equality at endpoint zero, translated to the singleton `0`. -/
example : toLin (.prog [0]) ⟨[(.prog [0], 1)], 0, .eq⟩ = .ok (.iv 0 0) ∧
    toLin (.prog [0]) ⟨[(.prog [1], 1)], 0, .le⟩ = .error (.otherId (.prog [1])) ∧
    toLin (.prog [0]) ⟨[(.prog [0], 1), (.prog [0], -1)], 0, .le⟩ = .error .constant ∧
    toLin (.prog [0]) ⟨[(.prog [0], 2), (.prog [0], 1)], -7, .le⟩ = .ok (.le 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Axioms (acceptance 1: no classical axiom in B1–B6; `propext` is not classical) -/

/-- info: 'Cleap.Bridge.NEG4Tests.t2_upgrade' depends on axioms: [propext] -/
#guard_msgs in #print axioms t2_upgrade
/-- info: 'Cleap.Bridge.NEG4Tests.atom_exactDecision' does not depend on any axioms -/
#guard_msgs in #print axioms atom_exactDecision
/-- info: 'Cleap.Bridge.NEG4Tests.b4' does not depend on any axioms -/
#guard_msgs in #print axioms b4
/-- info: 'Cleap.Bridge.NEG4Tests.b5' does not depend on any axioms -/
#guard_msgs in #print axioms b5
/-- info: 'Cleap.Bridge.NEG4Tests.t7_negX' depends on axioms: [propext] -/
#guard_msgs in #print axioms t7_negX

end Cleap.Bridge.NEG4Tests
