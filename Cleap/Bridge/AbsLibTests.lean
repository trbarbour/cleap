import Cleap.Bridge.AbsCases

/-!
# Cleap.Bridge.AbsLibTests: the tests of step A3 (T1–T7)

doc/TASK-A3.md. The library is `Cleap/Bridge/AbsCases.lean`; A2's tests, on the one certificate
language, are `Cleap/Bridge/AbsCasesTests.lean`, A1's are `Cleap/Bridge/AbsTests.lean` (unchanged).

In the source syntax an atom is `Σ c · v + k rel 0`. Under one private binding the context is `y`
(here), then the public input `x`; under two it is `z` (here, depth `0`), `y` (depth `1`), then `x`.
-/

open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms Cert Root AbsRuleA AdmA admCert?)
open Cleap.Bridge.NegTable (Table Status TableChecker)
open Cleap.Bridge.AbsCases

namespace Cleap.Bridge.AbsLibTests

/-- Under one private binding: `y`, then the input `x`. -/
abbrev Γy : Ctx := [.nat, .nat]

/-- Under two private bindings: `z`, `y`, then the input `x`. -/
abbrev Γyz : Ctx := [.nat, .nat, .nat]

/-- An unbounded generator. -/
def gen {Γ : Ctx} : Tm Γ .nat := .free

/-- The input `x = 0`. -/
abbrev ρ0 : Env [.nat] := .cons (Val.ofNat 0) .nil

/-- What a reply says at this input, from a table checker's answer alone: as `NegTable.replyAt`
with no direct refutation supplied (certified where the checker returns a tree; "no rule applies"
where it is exact; else "no certificate found"). The query of T1 has two private unknowns, which the
generated negative request doesn't open yet (REPORT-M1, F6), so the status is computed here. -/
def statusAt {L : Cleap.Bridge.NegTable.RuleLib} (ck : TableChecker L) (tbl : Table L.Root)
    {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Status L.Cert L.Root :=
  match ck.check tbl ρ e v with
  | some c => .certified c .notAsked
  | none => if ck.exactAt tbl ρ e v then .noRule else .noCertificate ⟨ck.name, ck.gaps tbl ρ e v⟩

/-- Every root of the extended library, enabled. -/
def allRoots : Table RootX :=
  ⟨[.guardAtom, .guardProjAtom, .guardProj, .fail, .choice, .guardJoint, .guardBody, .letFree,
    .letCases, .caseZero, .caseSucc, .pairFst, .pairSnd, .freeN, .parity], by decide⟩

/-! ## T1: three atoms, every two satisfiable (K6, K7) -/

/-- `1 ≤ y`, written `-y + 1 ≤ 0`. -/
def oneLeY : Tm Γyz .bit := .atom .le [(-1, .there .here)] 1
/-- `1 ≤ z`. -/
def oneLeZ : Tm Γyz .bit := .atom .le [(-1, .here)] 1
/-- `y + z ≤ 1`. -/
def sumLe1 : Tm Γyz .bit := .atom .le [(1, .there .here), (1, .here)] (-1)

def body1 : Tm Γyz .nat := .guard oneLeY (.guard oneLeZ (.guard sumLe1 gen))

/-- `let y := free; let z := free; 1 ≤ y &> 1 ≤ z &> y + z ≤ 1 &> gen`. -/
def t1 : Tm [.nat] .nat := .let_ .free (.let_ .free body1)

set_option maxRecDepth 1024 in
/-- **T1, the evidence**: the multipliers `[1, 1, 1]` check (`(1 - y) + (1 - z) + (y + z - 1) = 1`);
the proposer of single atoms and pairs finds nothing; Fourier–Motzkin elimination proposes them.
Every two of the atoms are satisfiable: `(y, z) = (1, 1)`, `(1, 0)`, `(0, 1)`. -/
theorem t1_evidence :
    refutes ρ0 (leadAtoms body1) [1, 1, 1] = true ∧
    findRefutN pairProposer 2 ρ0 (leadAtoms body1) = none ∧
    findRefutN fmProposer 2 ρ0 (leadAtoms body1) = some [1, 1, 1] ∧
    (Atom.holds? (.cons (Val.ofNat 1) (.cons (Val.ofNat 1) ρ0)) ⟨.le, [(-1, .there .here)], 1⟩ &&
      Atom.holds? (.cons (Val.ofNat 1) (.cons (Val.ofNat 1) ρ0)) ⟨.le, [(-1, .here)], 1⟩) = true ∧
    (Atom.holds? (.cons (Val.ofNat 0) (.cons (Val.ofNat 1) ρ0)) ⟨.le, [(-1, .there .here)], 1⟩ &&
      Atom.holds? (.cons (Val.ofNat 0) (.cons (Val.ofNat 1) ρ0))
        ⟨.le, [(1, .there .here), (1, .here)], -1⟩) = true ∧
    (Atom.holds? (.cons (Val.ofNat 1) (.cons (Val.ofNat 0) ρ0)) ⟨.le, [(-1, .here)], 1⟩ &&
      Atom.holds? (.cons (Val.ofNat 1) (.cons (Val.ofNat 0) ρ0))
        ⟨.le, [(1, .there .here), (1, .here)], -1⟩) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **T1, the searches**: with the proposer of pairs, nothing; with Fourier–Motzkin, `free2`; with
the multipliers supplied, `free2`. The supplied certificate is admissible because it checks (K5),
not because a search found it. -/
theorem t1_search :
    absCertP? pairProposer ρ0 t1 = none ∧
    absCertP? fmProposer ρ0 t1 = some (.freeN 2 [1, 1, 1]) ∧
    absCertP? (supplied [1, 1, 1]) ρ0 t1 = some (.freeN 2 [1, 1, 1]) ∧
    checkX (.freeN 2 [1, 1, 1]) ρ0 t1 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **T1, the reply**: "no certificate found" with the proposer of pairs and nothing supplied;
"certified" with the certificate supplied, and with Fourier–Motzkin. -/
theorem t1_reply :
    statusAt (ckX pairProposer) allRoots ρ0 t1 (Val.ofNat 0) =
      .noCertificate ⟨"rsX (extended library by enabled root)",
        some [.choice, .guardBody, .letCases, .caseZero, .caseSucc, .pairFst, .pairSnd, .freeN, .parity]⟩ ∧
    statusAt (ckX pairProposer [.freeN 2 [1, 1, 1]]) allRoots ρ0 t1 (Val.ofNat 0) =
      .certified (.freeN 2 [1, 1, 1]) .notAsked ∧
    statusAt (ckX fmProposer) allRoots ρ0 t1 (Val.ofNat 0) = .certified (.freeN 2 [1, 1, 1]) .notAsked :=
  ⟨rfl, rfl, rfl⟩

/-- The certified absence, from the supplied certificate. -/
theorem t1_excl : Excl ρ0 t1 := (checkX_sound (c := .freeN 2 [1, 1, 1]) rfl).excl

/--
info: "unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)\nsearches of the table not exact at this input: choice, guardBody, letCases, caseZero, caseSucc, pairFst, pairSnd, freeN, parity (checker: rsX (extended library by enabled root)); not finding a certificate does not mean the input has a result"
-/
#guard_msgs in
#eval Status.render libX allRoots.names (statusAt (ckX pairProposer) allRoots ρ0 t1 (Val.ofNat 0))
/--
info: "certified: no result at this input, by the rule freeN (tree free2(multipliers [1, 1, 1]); witnessed at the canonical valuation of the input)"
-/
#guard_msgs in
#eval Status.render libX allRoots.names
  (statusAt (ckX pairProposer [.freeN 2 [1, 1, 1]]) allRoots ρ0 t1 (Val.ofNat 0))

/-! ## T2: divisibility (K8) -/

/-- `2 · y = 2 · z + 1`, written `2y - 2z - 1 = 0`. -/
def odd : Atom Γyz := ⟨.eq, [(2, .there .here), (-2, .here)], -1⟩

def t2 : Tm [.nat] .nat := .let_ .free (.let_ .free (.guard odd.tm gen))

/-- **T2, no linear certificate exists in the checked form.** With one atom the combination is
`l · (2y - 2z - 1)`: `A = (-2l, 2l)` (depth `0` is `z`), `K = -l`. Both coefficients non-negative
force `l = 0`, and then `K = 0`, not positive. The reason is not the search: the equation has
rational solutions (`y = 1/2`, `z = 0`), and the checked form refutes only stores with no
non-negative rational solution (Farkas). -/
theorem t2_no_linear (ls : List Int) : refutes ρ0 [odd] ls = false := by
  match ls with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [l] =>
    by_cases hl : l = 0
    · subst hl; rfl
    · simp only [refutes, refutesN, combineN, ite_eq_right hl]
      show (allBelow (fun j => decide (0 ≤ l * (splitN 2 ρ0 odd.ts).row j + 0)) 2 &&
        decide (0 < l * (0 + -1) + 0)) = false
      cases h : decide (0 < l * (0 + -1) + 0) with
      | false => exact Bool.and_false _
      | true =>
        have hK : 0 < -l := by
          have := of_decide_eq_true h
          rwa [Int.add_zero, Int.zero_add, Int.mul_neg, Int.mul_one] at this
        show (decide (0 ≤ l * 2 + 0) && (decide (0 ≤ l * (-2) + 0) && true) && true) = false
        cases h2 : decide (0 ≤ l * 2 + 0) with
        | false => rfl
        | true =>
          have := of_decide_eq_true h2
          omega

/-- **T2, certified by divisibility**: `2` divides both coefficients and not `-1`. The search finds
it after the linear proposer finds nothing. -/
theorem t2_parity :
    parityOk 2 ρ0 [odd] 0 2 = true ∧ absCertX? ρ0 t2 = some (.parity 2 0 2) ∧ Excl ρ0 t2 :=
  ⟨rfl, rfl, absCertX?_excl (c := .parity 2 0 2) rfl⟩

/-! ## T3: not absent -/

/-- `y + z ≤ 2`. -/
def sumLe2 : Tm Γyz .bit := .atom .le [(1, .there .here), (1, .here)] (-2)

def t3 : Tm [.nat] .nat := .let_ .free (.let_ .free (.guard oneLeY (.guard oneLeZ (.guard sumLe2 gen))))

/-- **T3.** `(y, z) = (1, 1)` satisfies the atoms, so `0` is a result; no certificate checks, of any
rule, and the search finds none. -/
theorem t3_not_absent :
    Derives ρ0 t3 (Val.ofNat 0) ∧ (∀ c, checkX c ρ0 t3 = false) ∧ absCertX? ρ0 t3 = none ∧
      absCertP? fmProposer ρ0 t3 = none := by
  have hd : Derives ρ0 t3 (Val.ofNat 0) :=
    .let_ (u := Val.ofNat 1) .free (.let_ (u := Val.ofNat 1) .free
      (.guard (.atom rfl rfl) (.guard (.atom rfl rfl) (.guard (.atom rfl rfl) .free))))
  refine ⟨hd, fun c => ?_, rfl, rfl⟩
  cases h : checkX c ρ0 t3 with
  | false => rfl
  | true => exact absurd hd ((checkX_sound h).excl _ (Total.ofNat 0))

/-! ## T4: a zero multiplier on an atom that doesn't decode (K4) -/

/-- At `x = ⊥`: `x + y ≤ 0` (its outer operand doesn't decode), `1 ≤ y`, `y ≤ 0`. -/
def t4atoms : List (Atom Γyz) :=
  [⟨.le, [(1, .there (.there .here)), (1, .there .here)], 0⟩, ⟨.le, [(-1, .there .here)], 1⟩,
    ⟨.le, [(1, .there .here)], 0⟩]

def t4body : Tm Γyz .nat :=
  .guard (t4atoms.getD 0 ⟨.le, [], 0⟩).tm (.guard (t4atoms.getD 1 ⟨.le, [], 0⟩).tm
    (.guard (t4atoms.getD 2 ⟨.le, [], 0⟩).tm gen))

/-- **T4, pinned: accepted.** `[0, 1, 1]` refutes the last two atoms and leaves the first out; the
rule's soundness needs only that every leading atom holds where a total value is derived, so a
subset of them suffices, and the operand that doesn't decode is never read by the check. The
program is unchanged: its first guard is still demanded (and fails at `x = ⊥`). A non-zero multiplier
on that atom is refused: its operand would have to decode. -/
theorem t4_zero_multiplier :
    refutes (.cons .bot .nil) t4atoms [0, 1, 1] = true ∧
    refutes (.cons .bot .nil) t4atoms [1, 1, 1] = false ∧
    checkX (.freeN 2 [0, 1, 1]) (.cons .bot .nil) (.let_ .free (.let_ .free t4body)) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## T5: signs (K4) -/

/-- **T5.** One unknown `y`: `-y - 1 ≤ 0` (true everywhere) with multiplier `-1`: refused, a `≤` atom
takes non-negative multipliers only. `-y - 1 = 0` (`y = -1`, no natural solution) with `-1`:
accepted (`A = 1`, `K = 1`); with `1` refused (`A = -1`). -/
theorem t5_signs :
    refutesN (Γ := [.nat]) 1 ρ0 [⟨.le, [(-1, .here)], -1⟩] [-1] = false ∧
    refutesN (Γ := [.nat]) 1 ρ0 [⟨.eq, [(-1, .here)], -1⟩] [-1] = true ∧
    refutesN (Γ := [.nat]) 1 ρ0 [⟨.eq, [(-1, .here)], -1⟩] [1] = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## T6: a match under a contradictory outer guard (K10) -/

/-- `let y := free; x + 1 ≤ 0 &> match y with | 0 => gen | n + 1 => gen`: the guard doesn't read
`y` and is false at every input. -/
def t6 : Tm [.nat] .nat :=
  .let_ .free (.guard (.atom .le [(1, .there .here)] 1) (.caseNat (.var .here) gen gen))

/-- `let y := free; y ≤ 1 &> 2 ≤ y &> match y with …`: a contradiction on `y` itself. -/
def t6' : Tm [.nat] .nat :=
  .let_ .free (.guard (.atom .le [(1, .here)] (-1)) (.guard (.atom .le [(-1, .here)] 2)
    (.caseNat (.var .here) gen gen)))

/-- **T6.** A body with a match has a **uniform** certificate when its outer guard is contradictory:
one subtree for every value of `y`, no case split. No theorem says that a match forces a split. -/
theorem t6_uniform (ρ : Env [.nat]) :
    absCertX? ρ0 t6 = some (.letFree .guardJoint) ∧
    absCertX? ρ t6' = some (.letFree .guardJoint) := ⟨rfl, rfl⟩

/-! ## T7: R2's and A1's certificates through the embedding (K2, B1) -/

/-- The certificates of R2's tests (`R2Tests`: T1-T3) and of A1's (`AbsTests`: C1-C5). -/
def oldCerts : List Cert :=
  [.pairFst .fail, .pairSnd .fail, .pairSnd (.pairFst (.pairFst .fail)), .pairFst .guardAtom,
    .letFree .guardJoint, .choice (.letFree .guardJoint) .fail, .caseZero .fail,
    .caseSucc (.letFree .guardJoint), .guardProjAtom, .guardAtom, .guardJoint, .guardBody .fail]

/-- **T7, printed explanations, roots and labels unchanged.** -/
theorem t7_text :
    oldCerts.map (·.toX.text) = oldCerts.map Cert.text ∧
    oldCerts.map (·.toX.root) = oldCerts.map (·.root.toX) ∧
    oldCerts.map (fun c => libX.label (libX.root c.toX)) = oldCerts.map (fun c => c.root.label) :=
  ⟨rfl, rfl, rfl⟩

/--
info: ["pairFst(fail)", "pairSnd(fail)", "pairSnd(pairFst(pairFst(fail)))", "pairFst(guardAtom)", "letFree(guardJoint)",
  "choice(letFree(guardJoint), fail)", "caseZero(fail)", "caseSucc(letFree(guardJoint))", "guardProjAtom", "guardAtom",
  "guardJoint", "guardBody(fail)"]
-/
#guard_msgs in
#eval oldCerts.map (·.toX.text)

/-- R2's pair of two failures. -/
abbrev ff : Tm [] (.pair .nat .nat) := .pair .failed .failed
abbrev ff2 : Tm [] (.pair (.pair .nat .nat) (.pair .nat .nat)) := .pair ff ff
abbrev ff3 : Tm [] (.pair (.pair (.pair .nat .nat) (.pair .nat .nat))
    (.pair (.pair .nat .nat) (.pair .nat .nat))) := .pair ff2 ff2

/-- **T7, admissibility kept**: R2's trees at R2's terms check in the extended library. -/
theorem t7_adm :
    checkX (Cert.pairFst .fail).toX .nil ff = true ∧ checkX (Cert.pairSnd .fail).toX .nil ff = true ∧
    checkX (Cert.pairSnd (.pairFst (.pairFst .fail))).toX .nil ff3 = true :=
  ⟨rfl, rfl, rfl⟩

/-- **K3, a changed declaration of evidence, not a stronger checker**: the extended library admits
`letFree(guardBody(fail))` for `let y := free; y ≤ 3 &> failed`, which R2's library doesn't (its
`letFree` admits only the bounds procedure's subtree). The certificate is valid in both relations. -/
theorem k3_wider :
    checkX (.letFree (.guardBody .fail)) ρ0
      (.let_ .free (.guard (.atom .le [(1, .here)] (-3)) .failed) : Tm [.nat] .nat) = true ∧
    ¬ AdmA (.letFree (.guardBody .fail)) ρ0
      (.let_ .free (.guard (.atom .le [(1, .here)] (-3)) .failed) : Tm [.nat] .nat) ∧
    AbsRuleA (.letFree (.guardBody .fail)) ρ0
      (.let_ .free (.guard (.atom .le [(1, .here)] (-3)) .failed) : Tm [.nat] .nat) :=
  ⟨rfl, (fun h => by cases h), .letFree fun _ => .guardBody .fail⟩

/-- **B5 in use**: a third unknown, one test (K9's statement, out of scope beyond it). `x ≤ y`,
`y ≤ z`, `z + 1 ≤ x` over three private unknowns `x, y, z` (depths 2, 1, 0): every two atoms are
satisfiable, so pairs find nothing; Fourier–Motzkin proposes `[1, 1, 1]`. -/
def free3body : Tm (natCtx 3 []) .nat :=
  .guard (.atom .le [(1, .there (.there .here)), (-1, .there .here)] 0)
    (.guard (.atom .le [(1, .there .here), (-1, .here)] 0)
      (.guard (.atom .le [(1, .here), (-1, .there (.there .here))] 1) gen))

set_option maxRecDepth 1024 in
theorem free3 :
    absCertX? (.nil : Env []) (lets 3 free3body) = none ∧
    absCertP? fmProposer (.nil : Env []) (lets 3 free3body) = some (.freeN 3 [1, 1, 1]) := ⟨rfl, rfl⟩

/-! ## Axioms (acceptance 2: no classical axiom) -/

/-- info: 'Cleap.Bridge.AbsCases.checkX_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms checkX_sound
/-- info: 'Cleap.Bridge.AbsCases.refutesN_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms refutesN_sound
/-- info: 'Cleap.Bridge.AbsCases.parityOk_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms parityOk_sound
/-- info: 'Cleap.Bridge.AbsCases.absRuleA_iff_toX' does not depend on any axioms -/
#guard_msgs in #print axioms absRuleA_iff_toX
/-- info: 'Cleap.Bridge.AbsRules.AdmA.toX' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.AbsRules.AdmA.toX
/-- info: 'Cleap.Bridge.AbsCases.findRefutN_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findRefutN_exact
/-- info: 'Cleap.Bridge.AbsCases.invariantX' does not depend on any axioms -/
#guard_msgs in #print axioms invariantX

end Cleap.Bridge.AbsLibTests
