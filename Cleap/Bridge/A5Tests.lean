import Cleap.Bridge.A4Tests

/-!
# Cleap.Bridge.A5Tests: the tests of step A5 (T1–T6)

doc/TASK-A5.md. The exactness of each root's search at an input is `AbsCases.exactAtX` (with the
support-two witness `pairTwo` for `freeN`); a checker reports the enabled searches inexact at an
input through `TableChecker.gaps`/`absGaps` (laws `gaps_spec`, `absGaps_spec`), and a status carries
them with the checker's name (`NegTable.Gaps`).

* **T2** (Z2). Three necessary rows: the reply names `freeN` as inexact here. Two rows: no such line.
* **A5.4** (Z5, H2, T5). The private-result mismatch, minimised; the typed reason; the graph's verdict.
* **T6** (Z6). The leading-atom summary on and off: the replies are equal, as data.
* **T3** (Z3). A table with a root removed answers a weaker question: it is never reported as
  absence. A hint is a candidate, checked like any other.

In the source syntax an atom is `Σ c · v + k rel 0`.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)

namespace Cleap.Bridge.A5Tests

/-! ## A5.1: the published inventory (Z1)

The checked-in copy of the inventory: `#logic_rule_inventory` checks the rows against the
constructors of `CertX` and `ValCert`, then prints the table; this `#guard_msgs` compares it. -/

/--
info: #logic_rule_inventory: 23 rules over 15 constructors of CertX and 7 of ValCert, each constructor covered
| Rule | Applies | Printed tree | Demand | Change of evidence | Exactness | Answers |
| --- | --- | --- | --- | --- | --- | --- |
| guardAtom | anywhere | guardAtom | `atom &> e`, the atom false at the environment (an outer operand that doesn't decode counts as false) | leaf: a false guard atom, so `atom &> e` has no output | exact at every input | no result |
| guardProjAtom | anywhere | guardProjAtom | `(let y := x.1; atom) &> e`, the atom false at the first field of `x` | leaf: a false atom on a first field, so the guarded term has no output | exact at every input | no result |
| guardProj | anywhere | guardProj | a guard whose condition is a chain of `let`-bound projections then an atom, false at the chain's environment | leaf: a false atom after the projection chain, so the guarded term has no output | exact at every input | no result |
| fail | anywhere | fail | `failed` | leaf: `failed` has no output | exact at every input | no result |
| choice | anywhere | choice(l, r) | `e₁ ? e₂`, both subtrees accepted | no output of either branch gives no output of the choice | never claimed: an empty result is "no certificate found" | no result |
| guardJoint | top level | guardJoint | some atom of the leading guard chain is false at the environment (`anyFalse`) | leaf: one false atom of the chain, so the chain fails | exact at every input | no result |
| guardJoint | under `letFree` (bounds only) | letFree(…guardJoint…) | the leading atoms on the bound unknown have an empty set of values (`jointEmptyB`); atoms that don't read the unknown decided first | leaf at every value of the bound unknown: no value passes the chain | exact at every input | no result |
| guardBody | anywhere | guardBody(c) | `g &> e`, the subtree accepted for `e` | no output of the body gives no output behind the guard (`g` still demanded where the program runs) | never claimed: an empty result is "no certificate found" | no result |
| letFree | anywhere | letFree(c) | `let y := free; body`, `c` valid at every value of `y` (`checkAll` on a number, `checkIndep` on another type) | no output at every value of the unknown gives no output of the binding | exact at every input | no result |
| letCases | anywhere | letCases(zero: cz, succ: cs) | `let y := free; body` on a number, `cz` at `y = 0` and `cs` at every successor (`checkSucc`) | no output at zero and at every successor gives no output of the binding | never claimed: an empty result is "no certificate found" | no result |
| caseZero | anywhere | caseZero(c) | a match on a number variable whose value at the environment is zero, `c` for the zero branch | no output of the zero branch gives no output of the match | never claimed: an empty result is "no certificate found" | no result |
| caseSucc | anywhere | caseSucc(c) | a match on a number variable whose value at the environment is a successor, `c` for the successor branch | no output of the successor branch gives no output of the match | never claimed: an empty result is "no certificate found" | no result |
| pairFst | anywhere | pairFst(c) | `(e₁, e₂)`, `c` for `e₁` | no output of the first component gives no total output of the pair | never claimed: an empty result is "no certificate found" | no result |
| pairSnd | anywhere | pairSnd(c) | `(e₁, e₂)`, `c` for `e₂` | no output of the second component gives no total output of the pair | never claimed: an empty result is "no certificate found" | no result |
| freeN | anywhere | free{n}(multipliers ls) | `n` private number unknowns, the leading atoms refuted by `ls` (`refutesN`: `≤` with non-negative, `=` with any multiplier; combined coefficients `≥ 0`, constant `> 0`) | a contradictory combination of the leading atoms: no values of the unknowns pass the guard chain | exact where every peeled body has at most two leading atoms (support two: rows, not unknowns) | no result |
| parity | anywhere | parity{n}(atom i, divisor d) | `n` private number unknowns, the `i`-th leading atom an equality whose coefficients `d` divides and whose constant it doesn't | an equality with no integer solution: no values of the unknowns pass the guard chain | never claimed: an empty result is "no certificate found" | no result |
| valueGuard | the output, for one requested value | valueGuard | the requested value is excluded by a guard on the output (`valGuard`) | leaf: the guard on the output rejects this value; other values may be results | exact at every input | this value |
| outsideImage | the output, for one requested value | outsideImage | `let y := free; guards; R` where the image reader finds that no value of `y` gives the requested value (`pre?`: a successor at zero, or a constant or public variable other than the value) | leaf: the value is outside the image of the result, so it is not an output | exact at every input | this value |
| fibreCover | the output, for one requested value | fibreCover(guard, …) | `let a := free; let b := free; guards; R` where R is a sum that reads each of a and b once, beside public numbers and a constant, and at most two pieces of the line of preimages, each failing one guard throughout, cover it (`coverOk`) | leaf: every pair of numbers with that sum fails a guard, so the value is not an output | exact at every input | this value |
| valueClash | the output, for one requested value | valueClash(guard, numbers) | two or more private numbers first, then guards, then a sum that reads exactly one of them: the value fixes it, and raising the others from zero reaches a guard that nothing can raise (`LeastPoint.clashAt?`) | leaf: with that number every choice of the others fails a guard, so the value is not an output | exact at every input | this value |
| guardsClash | the guards together | guardsClash(guard, numbers) | private numbers first, then guards: raising from zero only what the guards that push up at most one unknown force up reaches a guard that nothing can raise (`LeastPoint.clash?`, in a fixed number of steps) | leaf: every solution has at least the numbers reached, where that guard fails for good, so there is no output | exact at every input | no result |
| guardsClash | the guards together | guardsClash(cycle of n differences) | private numbers first, then guards: those that are differences (`x + k ≤ y`, `k ≤ y`, `x ≤ k`) contain a closed walk of positive weight, which a search of as many rounds as there are vertices finds wherever they have no solution (`Diff.cycle?`) | leaf: round the cycle a private number, or zero, is at least itself and more, so there is no output | exact at every input | no result |
| alternatives | the output, for one requested value | alternatives(certificate, …) | a term with choices: each of its alternatives (`Alts.lines`: the choices decided along a path, a shared choice once) is a guarded result without choices, and one of the other value rules applies to it; for *no result*, `guardsClash` to each | one certificate for each alternative, in order: no alternative gives the value, so it is not an output; where each is a clash of the guards, there is no output | exact at every input | this value, or no result |

A disabled root beneath an enabled one (A4Tests, u2_cases): the query cs is `let x := free; let y := free; match y with | zero => atom!(1 ≤ x) &> x | succ w => atom!(w ≤ x) &> failed` and its table enables guardAtom, letFree, letCases and valueGuard. At x = 0 the absence request is certified by letCases(zero: caseZero(guardAtom), succ: caseSucc(guardBody(fail))). Its root letCases is enabled; caseZero, caseSucc, guardBody and fail are not, and appear below it. A table selects the root of the certificate; subproofs come from the fixed library, and the reply names the library rules used below the root that the table does not enable.
-/
#guard_msgs in
#logic_rule_inventory

/-! ## T1: a scratch constructor without a row (Z1)

The same coverage check on a scratch certificate type: with a row for each constructor it passes;
with a constructor left without a row (`extra`, the injected failure), it fails, naming it; a row
naming something that isn't a constructor fails too. The check is the one `#logic_rule_inventory`
runs. -/

/-- A scratch certificate type: two rules, and an injected third. -/
inductive ScratchCert where
  | leafA
  | leafB
  | extra

/--
info: #logic_rule_inventory: every constructor of `Cleap.Bridge.A5Tests.ScratchCert` has a row (3)
-/
#guard_msgs in
#logic_rule_inventory_check ScratchCert [ScratchCert.leafA, ScratchCert.leafB, ScratchCert.extra]

/--
error: #logic_rule_inventory: constructor(s) of `Cleap.Bridge.A5Tests.ScratchCert` without an inventory row: [Cleap.Bridge.A5Tests.ScratchCert.extra]
-/
#guard_msgs in
#logic_rule_inventory_check ScratchCert [ScratchCert.leafA, ScratchCert.leafB]

/--
error: #logic_rule_inventory: inventory row(s) naming no constructor of `Cleap.Bridge.A5Tests.ScratchCert`: [Cleap.Bridge.AbsCases.CertX.fail]
-/
#guard_msgs in
#logic_rule_inventory_check ScratchCert [ScratchCert.leafA, ScratchCert.leafB, ScratchCert.extra,
  Cleap.Bridge.AbsCases.CertX.fail]

/-! ## T2: three necessary rows, and two (Z2) -/

/-- Three atoms, every two satisfiable: `1 ≤ y`, `1 ≤ z`, `y + z ≤ 1`. A refutation needs all three
rows, so the support-two bound says nothing here. -/
@[logic] def threeRows : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x

/-- Two atoms, satisfiable: `1 ≤ y`, `y ≤ z`. Within support two, the search is exact. -/
@[logic] def twoSat : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(y ≤ z) &> x

#guard_msgs (drop info) in
#logic_graph threeRows public x
#guard_msgs (drop info) in
#logic_neg_table threeRows rules [guardAtom, letFree, freeN, valueGuard]
#guard_msgs (drop info) in
#logic_graph twoSat public x
#guard_msgs (drop info) in
#logic_neg_table twoSat rules [guardAtom, letFree, freeN, valueGuard]

def runThree : RunReport threeRows.ctx threeRows.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runTwo : RunReport twoSat.ctx twoSat.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def any3 : AnyRequest threeRows.negQuery.body := Request.any (.ofNat 0)
def any2 : AnyRequest twoSat.negQuery.body := Request.any (.ofNat 0)

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
reason: no result: guard 3 fails at y = 1 and z = 1 and above, and the other guards allow nothing smaller; the rule guardsClash, which certifies this, is not in the table
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show threeRows.replyAny any3 runThree

/--
info: has a result: 0, with y = 1 and z = 1 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show twoSat.replyAny any2 runTwo

/-- **T2, as data**: with three necessary rows the absence reply is "no certificate found" and names
`freeN` (the only enabled search inexact here) with the checker; with two rows that have
a solution the reply is the witness at the least numbers (step M7.2; before it, "no rule applies"). -/
theorem t2 :
    (threeRows.replyAny any3 runThree).outcome.status =
      .noCertificate ⟨"libXVChecker", some [.inl .freeN]⟩ ∧
    (twoSat.replyAny any2 runTwo).outcome.status =
      .hasResult (.ofNat 0) (.generated (.leastNumbers [1, 1])) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **T2, the decision behind it**: `freeN`'s search is exact at `twoSat`'s body (every peeled body
has at most two leading atoms) and not at `threeRows`'s. -/
theorem t2_exactAt :
    exactAtX true .freeN threeRows.negQuery.body = false ∧
    exactAtX true .freeN twoSat.negQuery.body = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## T3: a root removed, and a hint (Z3) -/

/-- Two rows, refuted by `[2, 1]` (A4's T10): certified by `freeN` under the full table. -/
@[logic] def cutFull : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y + 1 ≤ z) &> atom!(2 * z ≤ 3 * y) &> x
/-- The same body, with `freeN` removed from the table. -/
@[logic] def cutLess : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y + 1 ≤ z) &> atom!(2 * z ≤ 3 * y) &> x
/-- Three rows with a wrong hint (`[1, 0, 0]` does not refute): checked, not accepted. -/
@[logic] def badHint : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x

#guard_msgs (drop info) in
#logic_graph cutFull public x
#guard_msgs (drop info) in
#logic_neg_table cutFull rules [guardAtom, freeN, valueGuard]
#guard_msgs (drop info) in
#logic_graph cutLess public x
#guard_msgs (drop info) in
#logic_neg_table cutLess rules [guardAtom, valueGuard]
#guard_msgs (drop info) in
#logic_graph badHint public x
#guard_msgs (drop info) in
#logic_neg_table badHint rules [guardAtom, letFree, freeN, valueGuard] hints ([.freeN 2 [1, 0, 0]])

def runFull : RunReport cutFull.ctx cutFull.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runLess : RunReport cutLess.ctx cutLess.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runBad : RunReport badHint.ctx badHint.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def anyF : AnyRequest cutFull.negQuery.body := Request.any (.ofNat 0)
def anyL : AnyRequest cutLess.negQuery.body := Request.any (.ofNat 0)
def anyB : AnyRequest badHint.negQuery.body := Request.any (.ofNat 0)

/-- **T3**: the full table certifies absence; with `freeN` removed the question is weaker (only the
remaining roots count as evidence) and the reply is "no rule of the table applies", never a
certified absence, under either table. A wrong hint is checked and refused: "no certificate found",
`freeN` named as inexact here. -/
theorem t3 :
    (cutFull.replyAny anyF runFull).outcome.status = .absent (.inl (.freeN 2 [2, 1])) ∧
    (cutLess.replyAny anyL runLess).outcome.status = .noRule ∧
    (badHint.replyAny anyB runBad).outcome.status =
      .noCertificate ⟨"libXVChecker with supplied certificates", some [.inl .freeN]⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: still climbing after 200 steps towards numbers that satisfy the guards
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show cutLess.replyAny anyL runLess

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: freeN (checker: libXVChecker with supplied certificates); not finding a certificate does not mean the input has a result
reason: no result: guard 3 fails at y = 1 and z = 1 and above, and the other guards allow nothing smaller; the rule guardsClash, which certifies this, is not in the table
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show badHint.replyAny anyB runBad

/-! ## A5.4: the private-result mismatch, minimised (Z5, H2, T5)

The minimal case: one case split on the private `y`, returning the public input (`pubR`) or the
private scrutinee (`privR`, `privS`). The lifter reads the scrutinee inside its branch as the
constructor (`privR.L` passes `fun _ => N.L.zero`, `privS.L` passes `n.succ`), `source%` as the
variable; so a prediction from the source term differs from the program. Both are right against the
graph: refining the case preserves its meaning (`Cleap.Source.refineCase_iff`). The shape has a typed
name (`Cleap.Source.PairingLimit.scrutineeInBranch`, found by `Cleap.Source.findLimit`). Step A5
refused it; step A6 predicts it from the refined term. -/

section Z5

open Cleap.Source (Derives Total Le Val Var refineCase refineCase_iff findLimit PairingLimit CaseBranch)

/-- Returns the public input in both branches: paired. -/
@[logic] def pubR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ w => atom!(w ≤ x) &> x
/-- Returns the private scrutinee in the zero branch. -/
@[logic] def privR : N := let x : N := free; let y : N := free;
  match y with | .zero => y | .succ w => atom!(w ≤ x) &> x
/-- Returns the private scrutinee in the successor branch. -/
@[logic] def privS : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ w => atom!(w ≤ x) &> y
/-- The successor branch's binder shadows the scrutinee's name: the branch reads the predecessor,
not the scrutinee. -/
@[logic] def shadowR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ y => atom!(y ≤ x) &> x

#guard_msgs (drop info) in
#logic_graph pubR public x
#guard_msgs (drop info) in
#logic_graph shadowR public x

-- Refused by step A5 with the typed reason below; served since step A6 (`Cleap/Bridge/A6Tests.lean`).
#guard_msgs (drop info) in
#logic_graph privR public x
#guard_msgs (drop info) in
#logic_graph privS public x

/-- **T5, the typed reason**, on the constructor: `privR`'s zero branch and `privS`'s successor
branch read the scrutinee of the case at `[1, 1]` (under the two `let`s); `pubR` and `shadowR` don't. -/
theorem t5_limit :
    findLimit (source% privR) [] = some (.scrutineeInBranch [1, 1] .zero) ∧
    findLimit (source% privS) [] = some (.scrutineeInBranch [1, 1] .succ) ∧
    findLimit (source% pubR) [] = none ∧
    findLimit (source% shadowR) [] = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The successor branch: `atom!(w ≤ x) &> x`, `w` innermost, `y`, then the public `x`. -/
def succBr : Tm [.nat, .nat, .nat] .nat :=
  .guard (.atom .le [(1, .here), (-1, .there (.there .here))] 0) (.var (.there (.there .here)))
def bodyPriv : Tm [.nat] .nat := .let_ .free (.caseNat (.var .here) (.var .here) succBr)
def bodyPub : Tm [.nat] .nat := .let_ .free (.caseNat (.var .here) (.var (.there .here)) succBr)

theorem succBr_iff {n : Nat} {u w : Val .nat} {v : Val .nat} (hv : Total v) :
    Derives (.cons w (.cons u (.cons (Val.ofNat n) .nil))) succBr v →  v = Val.ofNat n := by
  intro h
  rcases Derives.guard_iff.mp h with h | ⟨_, hx⟩
  · exact absurd h hv.ne_bot
  · exact Total.le_eq hv (Derives.var_iff.mp hx)

theorem succBr_zero (n : Nat) (u : Val .nat) :
    Derives (.cons .nzero (.cons u (.cons (Val.ofNat n) .nil))) succBr (Val.ofNat n) := by
  refine Derives.guard_iff.mpr (.inr ⟨Derives.atom_one_iff.mpr ⟨-(n : Int), ?_, ?_⟩,
    Derives.var_iff.mpr (Le.refl _)⟩)
  · simp only [Cleap.Source.linVal, Cleap.Source.Env.get, Cleap.Source.Val.num?, Cleap.Source.Checked.num_ofNat]
    congr 1; omega
  · show decide (-(n : Int) + 0 ≤ 0) = true
    exact decide_eq_true (by omega)

/-- **H2, the graph's verdict for `privR`**, at the source level: at a total public input `n`, the
total results are `0` and `n`. For the lifted program `privR.L`: `A6Tests.h3_sound`, `h3_covers`. -/
theorem h2_priv (n : Nat) {v : Val .nat} (hv : Total v) :
    Derives (.cons (Val.ofNat n) .nil) bodyPriv v ↔ v = .nzero ∨ v = Val.ofNat n := by
  constructor
  · intro h
    obtain ⟨u, _, hc⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp hc with h | ⟨hs, hz⟩ | ⟨w, _, hf⟩
    · exact absurd h hv.ne_bot
    · have hu : Val.nzero = u := Total.le_eq .nzero (Derives.var_iff.mp hs)
      exact .inl (Total.le_eq hv (hu ▸ Derives.var_iff.mp hz))
    · exact .inr (succBr_iff hv hf)
  · rintro (rfl | rfl)
    · exact Derives.let_iff.mpr ⟨.nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
        (.inr (.inl ⟨Derives.var_iff.mpr (Le.refl _), Derives.var_iff.mpr (Le.refl _)⟩))⟩
    · exact Derives.let_iff.mpr ⟨.succ .nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
        (.inr (.inr ⟨.nzero, Derives.var_iff.mpr (Le.refl _), succBr_zero n _⟩))⟩

/-- **H2 for `pubR`**: at a total public input `n`, the only total result is `n`. -/
theorem h2_pub (n : Nat) {v : Val .nat} (hv : Total v) :
    Derives (.cons (Val.ofNat n) .nil) bodyPub v ↔ v = Val.ofNat n := by
  constructor
  · intro h
    obtain ⟨u, _, hc⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp hc with h | ⟨_, hz⟩ | ⟨w, _, hf⟩
    · exact absurd h hv.ne_bot
    · exact Total.le_eq hv (Derives.var_iff.mp hz)
    · exact succBr_iff hv hf
  · rintro rfl
    exact Derives.let_iff.mpr ⟨.nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
      (.inr (.inl ⟨Derives.var_iff.mpr (Le.refl _), Derives.var_iff.mpr (Le.refl _)⟩))⟩
/-- The bodies are the source terms of the declarations, under the public `let`. -/
theorem src_bodies : source% privR = .let_ .free bodyPriv ∧ source% pubR = .let_ .free bodyPub :=
  ⟨rfl, rfl⟩

/-- **T5, both routes for `privR`**: the source reading (`var y` in the branch) and the lifter's (the
case refined in its branches, `refineCase`) derive the same values at every environment. -/
theorem t5_routes {ρ : Cleap.Source.Env [.nat, .nat]} {v : Val .nat} :
    Derives ρ (.caseNat (.var .here) (.var .here) succBr) v ↔
      Derives ρ (refineCase .here (.var .here) succBr) v :=
  refineCase_iff _ _ _

end Z5

/-! ## T4: R3's compatibility tests on the extended library, compared as data (Z4)

R3's tests that used the older library (`libAV`, `libAVChecker`, `libA`) run on the extended library
(`libXV`, `libXVChecker`, `libX`) in `Cleap/Bridge/R3Tests.lean`. Before the older library was
removed, each new reply was compared as data with the old one (the old certificates through
`Cert.toX`; the commit before the removal, recorded in doc/reports/REPORT-A5.md). The old replies
stay here as data: the old certificate, translated, equals the new reply. -/

section T4

open Cleap.Bridge.AbsRules (Root Cert AdmA)

/-- R3's T5: the text of the old reply, over the old certificates, is the new one's: the printed
explanation, the root's label and the library rules used are kept by the translation. -/
theorem t4_render :
    Status.render libX [Root.pairFst.toX]
        (.certified (Cert.pairFst .fail).toX
          (.inexact [(Cert.pairFst .fail).toX, (Cert.pairFst .guardJoint).toX])) =
      Status.render libX [RootX.pairFst]
        (.certified (CertX.pairFst .fail) (.inexact [CertX.pairFst .fail, CertX.pairFst .guardJoint])) :=
  rfl

/-- The pair of two failures (R3's T7). -/
abbrev ff : Tm [] (.pair .nat .nat) := .pair .failed .failed

/-- R3's T7, only the right component's rule enabled. -/
def tblSndX : Table libXV.Root := ⟨[.inl .pairSnd], by decide⟩

/-- R3's T7, the disabled-root test: the old reply was `.inl (Cert.pairSnd .fail)`; the new reply is
its translation. -/
theorem t4_disabled :
    libXVChecker.check tblSndX .nil ff (.pair .bot .bot) = some (.inl (Cert.pairSnd .fail).toX) := by
  decide +kernel

/-! ### H1: a translated certificate checks to the same verdict

An accepted old certificate translates to an accepted new one (`AdmA.toX`, H1). The test: on R3's
pair of failures, the old search at each root of step A1's library accepts a certificate, and its
translation checks. Not claimed: the converse (the extended library accepts more), nor exactness
transferred anywhere but at the leaves (`checkX_leaf_iff`). -/

/-- **H1**, restated: an accepted old certificate is accepted after translation. -/
theorem h1 {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AdmA c ρ e) :
    checkX c.toX ρ e = true :=
  AdmA.toX h

/-- **H1, on data**: the old search's certificate at `pairFst` and `pairSnd` on R3's pair of
failures, translated, checks (`true`); at `guardAtom` the old search finds nothing. -/
theorem h1_data :
    (Cleap.Bridge.AbsRules.rootCert? .pairFst (Γ := []) .nil ff).map (fun c => checkX c.toX .nil ff) =
      some true ∧
    (Cleap.Bridge.AbsRules.rootCert? .pairSnd (Γ := []) .nil ff).map (fun c => checkX c.toX .nil ff) =
      some true ∧
    Cleap.Bridge.AbsRules.rootCert? .guardAtom (Γ := []) .nil ff = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end T4

/-! ## T6: the leading-atom summary on and off (Z6)

`rsX … share` takes the subproofs of its candidates from `proposeS` (one summary of the leading
atoms per proposal call) when `share`, from `propose` otherwise; `checkX` replays every candidate
without the summary. `findAtXS_eq` proves the two searches equal; here the replies of the two
checkers are compared as data, listing included, on inputs where the summary is read: chains of
guards all true, with a false atom late, under a choice, a pair and a binding with a case split. -/

section T6

open Cleap.Source (Rel Var)

/-- The checker with the summary (the command's default) and without it. -/
def ckOn : TableChecker libXV := .ofRootSearch (rsXV pairProposer [] pairTwo true)
def ckOff : TableChecker libXV := .ofRootSearch (rsXV pairProposer [] pairTwo false)

/-- Every root of the extended library and the value rules. -/
def tblAllV : Table libXV.Root :=
  ⟨RootX.all.map .inl ++ Cleap.Bridge.ValRule.ValRoot.all.map .inr, by decide⟩
/-- The roots whose candidates take subproofs from the proposal. -/
def tblSub : Table libXV.Root :=
  ⟨[.inl .guardBody, .inl .choice, .inl .pairFst, .inl .pairSnd, .inl .letCases, .inl .caseSucc], by decide⟩

/-- A chain of guards `x + k ≤ 0` on the one variable, then `tail`. -/
def chainT (ks : List Int) (tail : Tm [.nat] .nat) : Tm [.nat] .nat :=
  ks.foldr (fun k e => .guard (.atom .le [(1, .here)] k) e) tail

/-- `x = 3`. -/
def ρ3 : Env [.nat] := .cons (.ofNat 3) .nil

/-- All true, then failure. -/
def c1 : Tm [.nat] .nat := chainT [-9, -8, -7, -6, -5, -4, -3] .failed
/-- A false atom (`3 - 2 ≤ 0`) at the end of the chain. -/
def c2 : Tm [.nat] .nat := chainT [-9, -8, -7, -6, -5, -4, -2] (.var .here)
/-- All true, then the variable: no certificate. -/
def c3 : Tm [.nat] .nat := chainT [-9, -8, -7, -6, -5, -4, -3] (.var .here)
/-- A choice of two chains. -/
def c4 : Tm [.nat] .nat := .choice c1 c2
/-- A pair of chains. -/
def c5 : Tm [.nat] (.pair .nat .nat) := .pair c3 c2
/-- A private unknown split by cases, a chain in each branch. -/
def c6 : Tm [.nat] .nat :=
  .let_ .free (.caseNat (.var .here)
    (.guard (.atom .le [(1, .there .here)] (-3)) .failed)
    (.guard (.atom .le [(1, .there (.there .here))] (-9)) (.guard (.atom .le [(1, .here)] 0) .failed)))

/-- The reply of a checker: the status with the listing asked, at the value `0` and at bottom. -/
def replyOf {a : Ty} (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [.nat] a) (v : Val a) :
    Status libXV.Cert libXV.Root × Status libXV.Cert libXV.Root × Option libXV.Cert :=
  (ruleStatusAt ck tbl ρ3 e v false true, ruleStatusAt ck tbl ρ3 e .bot false true, ck.absent tbl ρ3 e)

/-- **T6**: the replies with the summary on and off are equal, as data, on every input and table. -/
theorem t6 :
    replyOf ckOn tblAllV c1 (.ofNat 0) = replyOf ckOff tblAllV c1 (.ofNat 0) ∧
    replyOf ckOn tblAllV c2 (.ofNat 0) = replyOf ckOff tblAllV c2 (.ofNat 0) ∧
    replyOf ckOn tblAllV c3 (.ofNat 0) = replyOf ckOff tblAllV c3 (.ofNat 0) ∧
    replyOf ckOn tblAllV c4 (.ofNat 0) = replyOf ckOff tblAllV c4 (.ofNat 0) ∧
    replyOf ckOn tblAllV c5 (.pair (.ofNat 0) (.ofNat 0)) = replyOf ckOff tblAllV c5 (.pair (.ofNat 0) (.ofNat 0)) ∧
    replyOf ckOn tblAllV c6 (.ofNat 0) = replyOf ckOff tblAllV c6 (.ofNat 0) ∧
    replyOf ckOn tblSub c1 (.ofNat 0) = replyOf ckOff tblSub c1 (.ofNat 0) ∧
    replyOf ckOn tblSub c2 (.ofNat 0) = replyOf ckOff tblSub c2 (.ofNat 0) ∧
    replyOf ckOn tblSub c4 (.ofNat 0) = replyOf ckOff tblSub c4 (.ofNat 0) ∧
    replyOf ckOn tblSub c5 (.pair (.ofNat 0) (.ofNat 0)) = replyOf ckOff tblSub c5 (.pair (.ofNat 0) (.ofNat 0)) ∧
    replyOf ckOn tblSub c6 (.ofNat 0) = replyOf ckOff tblSub c6 (.ofNat 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The inputs are not vacuous: under the subproof roots, the summarised search certifies `c1` by
the body rule over the chain, `c4` by choice, and `c5` by its second field. -/
theorem t6_found :
    ckOn.absent tblSub ρ3 c1 = some (.inl (.guardBody (.guardBody (.guardBody (.guardBody
      (.guardBody (.guardBody (.guardBody .fail)))))))) ∧
    (ckOn.absent tblSub ρ3 c4).isSome = true ∧
    (ckOn.absent tblSub ρ3 c5).map libXV.root = some (.inl .pairSnd) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The proposals themselves, summarised and not, on the inputs (`proposeS_eq` in general). -/
theorem t6_propose :
    proposeS pairProposer ρ3 none c2 = propose pairProposer ρ3 c2 ∧
    proposeS pairProposer ρ3 none c4 = propose pairProposer ρ3 c4 ∧
    proposeS pairProposer ρ3 none c6 = propose pairProposer ρ3 c6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end T6

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.AbsCases.findAtX_exactAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms findAtX_exactAt
/--
info: 'Cleap.Bridge.NegTable.TableChecker.ofRootSearch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms TableChecker.ofRootSearch
/--
info: 'Cleap.Bridge.NegTable.gaps_iff' depends on axioms: [propext]
-/
#guard_msgs in #print axioms gaps_iff
/--
info: 'Cleap.Bridge.AbsCases.rowsX_spec' depends on axioms: [propext]
-/
#guard_msgs in #print axioms rowsX_spec
/--
info: 'Cleap.Bridge.AbsCases.exactRootX_iff' does not depend on any axioms
-/
#guard_msgs in #print axioms exactRootX_iff
/--
info: 'Cleap.Bridge.A5Tests.h1' depends on axioms: [propext]
-/
#guard_msgs in #print axioms h1
/--
info: 'Cleap.Source.refineCase_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Source.refineCase_iff
/--
info: 'Cleap.Bridge.A5Tests.h2_priv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms h2_priv
/--
info: 'Cleap.Bridge.A5Tests.h2_pub' does not depend on any axioms
-/
#guard_msgs in #print axioms h2_pub

/--
info: 'Cleap.Bridge.AbsCases.proposeS_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms proposeS_eq

/--
info: 'Cleap.Bridge.AbsCases.findAtXS_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms findAtXS_eq

/--
info: 'Cleap.Bridge.A5Tests.t6' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t6

end Cleap.Bridge.A5Tests
