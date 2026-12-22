import Cleap.Bridge.M2Client
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.A4Tests: the tests of step A4 (U1–U6, B1–B3)

doc/TASK-A4.md. The search directed by the enabled roots and its exactness are in
`Cleap/Bridge/AbsCases.lean` (`findAtX`, `rsX`, `ckX`; `compatA` retired in step A5), the table checker built from a
search by root in `Cleap/Bridge/NegTable.lean` (`RootSearch`, `TableChecker.ofRootSearch`,
`AbsenceSearch`), the composition with the value rules in `Cleap/Bridge/ValRule.lean` (`libXV`,
`rsXV`, `libXVChecker`), and `#logic_neg_table` on the extended library in
`Cleap/Bridge/NegTableGen.lean`.

* **U1.** Two failed fields, each root alone, no hints: certified both times (A3's checker returned
  nothing with only the right root enabled).
* **U2.** Through the public command, both requests: `between` at `(3, 1)` (absence with no witness
  supplied); a parity contradiction over two private unknowns; a case split on a private unknown;
  the three-row contradiction with its certificate supplied (`hints`).
* **U3.** A table with a value rule and an absence rule where only the value rule applies: `any`
  isn't certified (T4).
* **U4.** T7's pair: an outer conjunction (`guardJoint` at the top) and the same atoms under a
  private binding (`letFree(guardJoint)`); a top-level root doesn't reach under the binding.
* **U5.** The three-row system without a certificate: "no certificate found", exactness not claimed.
* **U6.** T5's comparison: the earlier clients' tests (R1, R2, R3, M1, M2) pass with outcomes and
  trees unchanged; the differences are listed in `doc/reports/REPORT-A4.md`.
* **Registration, rollback** for the command with `hints`.

In the source syntax an atom is `Σ c · v + k rel 0`.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.AbsRules (Excl leadAtoms)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)

namespace Cleap.Bridge.A4Tests

/-- What a reply says at an input, from a table checker's answer alone (as `NegTable.replyAt` with
no direct refutation supplied). -/
def statusAt {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root) {Γ : Ctx} {a : Ty}
    (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Status L.Cert L.Root :=
  match ck.check tbl ρ e v with
  | some c => .certified c .notAsked
  | none => if ck.exactAt tbl ρ e v then .noRule else .noCertificate ⟨ck.name, ck.gaps tbl ρ e v⟩

/-! ## U1: two failed fields, each root alone, no hints -/

/-- `(failed, failed)`. -/
def ff : Tm [] (.pair .nat .nat) := .pair .failed .failed

def tblFst : Table RootX := ⟨[.pairFst], by decide⟩
def tblSnd : Table RootX := ⟨[.pairSnd], by decide⟩

/-- **U1**: with only the left root, `pairFst(fail)`; with only the right root, `pairSnd(fail)`;
no hint either time. -/
theorem u1 :
    (ckX pairProposer).check tblFst .nil ff (.pair .bot .bot) = some (.pairFst .fail) ∧
    (ckX pairProposer).check tblSnd .nil ff (.pair .bot .bot) = some (.pairSnd .fail) ∧
    (ckX pairProposer).absent tblSnd .nil ff = some (.pairSnd .fail) := by
  decide +kernel

/-- **B1 at U1**: the table is respected by construction; any root whose search succeeds makes the
check succeed. -/
example : ((ckX pairProposer).check tblSnd .nil ff (.pair .bot .bot)).isSome = true :=
  TableChecker.ofRootSearch_isSome (rsX pairProposer) (r := .pairSnd) (.head _) (by decide +kernel)

/-! ## U4: an outer conjunction against the same atoms under a private binding (T7) -/

/-- Under one public input `x`: `1 ≤ x &> x ≤ 0 &> x` (the outer conjunction). -/
def outer : Tm [.nat] .nat :=
  .guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) (.var .here))

/-- `let y := free; 1 ≤ y &> y ≤ 0 &> y` (the same atoms, universally quantified). -/
def under : Tm [.nat] .nat :=
  .let_ .free (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) (.var .here)))

/-- `let y := free; 1 ≤ y &> y ≤ 1 &> y`: satisfiable at `y = 1`, no exclusion. -/
def under1 : Tm [.nat] .nat :=
  .let_ .free (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] (-1)) (.var .here)))

def tblJoint : Table RootX := ⟨[.guardJoint], by decide⟩
def tblLet : Table RootX := ⟨[.letFree], by decide⟩

/-- **U4** (T7: two rules). At `x = 0` the outer conjunction is refuted at the top (`guardJoint`,
some leading atom false); at `x = 1` its second atom is false. Under the binding the top-level root
finds nothing (no leading atom at the top: "no rule applies", exactly), and `letFree(guardJoint)`
excludes every witness (the bounds procedure); `1 ≤ y ∧ y ≤ 1` isn't excluded, exactly. -/
theorem u4 :
    statusAt (ckX pairProposer) tblJoint (.cons (Val.ofNat 0) .nil) outer (Val.ofNat 0) =
      .certified .guardJoint .notAsked ∧
    statusAt (ckX pairProposer) tblJoint (.cons (Val.ofNat 1) .nil) outer (Val.ofNat 1) =
      .certified .guardJoint .notAsked ∧
    statusAt (ckX pairProposer) tblJoint (.cons (Val.ofNat 0) .nil) under (Val.ofNat 0) = .noRule ∧
    statusAt (ckX pairProposer) tblLet (.cons (Val.ofNat 0) .nil) under (Val.ofNat 0) =
      .certified (.letFree .guardJoint) .notAsked ∧
    statusAt (ckX pairProposer) tblLet (.cons (Val.ofNat 0) .nil) under1 (Val.ofNat 1) = .noRule := by
  decide +kernel

/-! ## U2, U3, U5: through the public command -/

open Cleap.Bridge.M2Client

/-- **U2, `between` at `(3, 1)`, no witness supplied**: the absence request is certified by
`letFree(guardJoint)`, and the value request at 2 by the same tree. -/
def at31 : AnyRequest between.negQuery.body := Request.any (between.input 3 1)
def at31v2 : Request between.negQuery.body := Request.value (between.input 3 1) (.ofNat 2)

theorem u2_between :
    (between.replyAny at31 full).outcome.status = .absent (.inl (.letFree .guardJoint)) ∧
    (between.reply at31v2 full).outcome.status = .certified (.inl (.letFree .guardJoint)) .notAsked := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.replyAny at31 full

/-- **U3** (T4): at `(1, 3)` the value 4 is excluded by the value guard, and the absence request
isn't certified absent: no rule of scope *no result* applies, and from step R4 on the reply carries
the witness generated from the selection law (1, labelled generated). -/
def at13 : AnyRequest between.negQuery.body := Request.any (between.input 1 3)
def at13v4 : Request between.negQuery.body := Request.value (between.input 1 3) (.ofNat 4)

theorem u3 :
    (between.reply at13v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (between.replyAny at13 full).outcome.status = .hasResult (.ofNat 1) .generated := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **T4, generally**: the command's absence search never returns a certificate about one value: from
the value library, only one whose own scope is *no result* (steps M7.2, M8.1), which excludes every value. -/
example {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {c : libXV.Cert}
    (h : libXVChecker.absent tbl ρ e = some c) :
    (∃ c₁, c = .inl c₁) ∨ ∃ c₂ : Cleap.Bridge.ValRule.ValCert, c = .inr c₂ ∧ c₂.scope = .noResult :=
  Cleap.Bridge.ValRule.libXVChecker_absent_inl h

/-- **U2, parity**: a public `x`, two private unknowns, `2 * y = 2 * z + 1`. No linear combination
refutes it over the rationals; divisibility does. -/
@[logic] def par2 : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y = 2 * z + 1) &> x

#guard_msgs (drop info) in
#logic_graph par2 public x
#guard_msgs (drop info) in
#logic_neg_table par2 rules [guardAtom, letFree, freeN, parity, valueGuard]

def fullP : RunReport par2.ctx par2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def p3 : AnyRequest par2.negQuery.body := Request.any (.ofNat 3)
def p3v3 : Request par2.negQuery.body := Request.value (.ofNat 3) (.ofNat 3)

theorem u2_parity :
    (par2.replyAny p3 fullP).outcome.status = .absent (.inl (.parity 2 0 2)) ∧
    (par2.reply p3v3 fullP).outcome.status = .certified (.inl (.parity 2 0 2)) .notAsked := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/--
info: certified: no result at this input, by the rule parity (tree parity2(atom 0, divisor 2); every total output excluded)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show par2.replyAny p3 fullP

/-- **U2, a case split**: a public `x`, a private `y`; at zero the guard `1 ≤ x`, at a successor a
failure. At `x = 0` neither branch has a result; no certificate valid at every `y` exists, so the
exclusion is by cases. At `x = 1` the result is 1. -/
@[logic] def cs : N := let x : N := free; let y : N := free;
  match y with | .zero => atom!(1 ≤ x) &> x | .succ w => atom!(w ≤ x) &> failed

#guard_msgs (drop info) in
#logic_graph cs public x
#guard_msgs (drop info) in
#logic_neg_table cs rules [guardAtom, letFree, letCases, valueGuard]

def fullC : RunReport cs.ctx cs.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def c0 : AnyRequest cs.negQuery.body := Request.any (.ofNat 0)
def c1 : AnyRequest cs.negQuery.body := Request.any (.ofNat 1)

/-- **U2, the case split through the command**. At 1 there is a result and nothing is certified;
`letCases` isn't a root where the search is exact, so the reply is "no certificate found", not "no
rule applies" (T8). -/
theorem u2_cases :
    (cs.replyAny c0 fullC).outcome.status =
      .absent (.inl (.letCases (.caseZero (.guardAtom)) (.caseSucc (.guardBody .fail)))) ∧
    (cs.replyAny c1 fullC).outcome.status = .noCertificate ⟨"libXVChecker", some [.inl .letCases]⟩ := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/--
info: certified: no result at this input, by the rule letCases (tree letCases(zero: caseZero(guardAtom), succ: caseSucc(guardBody(fail))); every total output excluded); uses library rules not enabled at the root: caseZero, caseSucc, guardBody, fail (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show cs.replyAny c0 fullC

/-- **U2, U5: three atoms, every two satisfiable** (A3's T1, now behind the command): `1 ≤ y`,
`1 ≤ z`, `y + z ≤ 1`. -/
@[logic] def three : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x
@[logic] def threeH : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x

#guard_msgs (drop info) in
#logic_graph three public x
#guard_msgs (drop info) in
#logic_neg_table three rules [guardAtom, letFree, freeN, valueGuard]
#guard_msgs (drop info) in
#logic_graph threeH public x
#guard_msgs (drop info) in
#logic_neg_table threeH rules [guardAtom, letFree, freeN, valueGuard] hints ([.freeN 2 [1, 1, 1]])

def fullT : RunReport three.ctx three.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def fullTH : RunReport threeH.ctx threeH.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def t0 : AnyRequest three.negQuery.body := Request.any (.ofNat 0)
def th0 : AnyRequest threeH.negQuery.body := Request.any (.ofNat 0)

/-- **U5**: without the certificate, "no certificate found": `freeN` isn't an exact root, so
"no rule applies" isn't claimed. **U2**: with the certificate supplied, certified. -/
theorem u5_u2_three :
    (three.replyAny t0 fullT).outcome.status = .noCertificate ⟨"libXVChecker", some [.inl .freeN]⟩ ∧
    (threeH.replyAny th0 fullTH).outcome.status = .absent (.inl (.freeN 2 [1, 1, 1])) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: no result: guard 3 fails at y = 1 and z = 1 and above, and the other guards allow nothing smaller; the rule guardsClash, which certifies this, is not in the table
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show three.replyAny t0 fullT

/--
info: certified: no result at this input, by the rule freeN (tree free2(multipliers [1, 1, 1]); every total output excluded)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show threeH.replyAny th0 fullTH

/-! ## T10: support two (B3)

Two atoms over two unknowns whose refutation needs multipliers other than `1`: `2·y + 1 ≤ z` and
`2·z ≤ 3·y` (so `4·y + 2 ≤ 2·z ≤ 3·y`). The multipliers `[2, 1]` refute; the theorem says the pair
proposer finds a refutation, and it does. -/

abbrev Γyz : Ctx := [.nat, .nat, .nat]
abbrev ρ1 : Env [.nat] := .cons (Val.ofNat 0) .nil

/-- `2·y - z + 1 ≤ 0`. -/
def twoA : Tm Γyz .bit := .atom .le [(2, .there .here), (-1, .here)] 1
/-- `-3·y + 2·z ≤ 0`. -/
def twoB : Tm Γyz .bit := .atom .le [(-3, .there .here), (2, .here)] 0
def bodyTwo : Tm Γyz .nat := .guard twoA (.guard twoB .free)

theorem t10_two :
    refutesN 2 ρ1 (leadAtoms bodyTwo) [2, 1] = true ∧
    (findRefutN pairProposer 2 ρ1 (leadAtoms bodyTwo)).isSome ∧
    findRefutN pairProposer 2 ρ1 (leadAtoms bodyTwo) = some [2, 1] :=
  ⟨rfl, findRefutN_support2 (ls := [2, 1]) rfl (by decide), rfl⟩

/-- The same two atoms behind the command: `any` is certified by `freeN` without a hint. -/
@[logic] def twoRows : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y + 1 ≤ z) &> atom!(2 * z ≤ 3 * y) &> x

#guard_msgs (drop info) in
#logic_graph twoRows public x
#guard_msgs (drop info) in
#logic_neg_table twoRows rules [guardAtom, freeN, valueGuard]

def fullTR : RunReport twoRows.ctx twoRows.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def tr0 : AnyRequest twoRows.negQuery.body := Request.any (.ofNat 0)

/--
info: certified: no result at this input, by the rule freeN (tree free2(multipliers [2, 1]); every total output excluded)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show twoRows.replyAny tr0 fullTR

/-! ## Registration and rollback for the command with supplied certificates -/

@[logic] def regH : N := let x : N := free; let y : N := free; atom!(y ≤ x) &> y

#guard_msgs (drop info) in
#logic_graph regH public x

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regH rules [letFree] hints ([.letFree .guardJoint])

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.AbsCases.findAtX_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findAtX_exact
/-- info: 'Cleap.Bridge.NegTable.TableChecker.ofRootSearch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableChecker.ofRootSearch
/-- info: 'Cleap.Bridge.AbsCases.findRefutN_support2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findRefutN_support2

end Cleap.Bridge.A4Tests
