import Cleap.Bridge.AbsEmbed
import Cleap.Bridge.AbsExact

/-!
# Cleap.Bridge.AbsCases: one extended library of absence rules (steps A2, A3, A4)

doc/TASK-A2.md (P1–P9, J1–J5); doc/TASK-A3.md (K1–K11, B1–B5); doc/TASK-A4.md (T1–T12, B1–B3);
doc/reports/REPORT-A2.md, doc/reports/REPORT-A3.md, doc/reports/REPORT-A4.md; doc/DESIGN.md D43.

Step A2 added the rules whose certificate depends on the value of a private unknown (the case
split), projections read through bindings, choice under a binding, and a checked linear refutation
for two unknowns. It stated them over a transitional certificate that embedded A1's (`base`) and
restated A1's structural rules beside it. Step A3 makes this **one certificate language**:

* **A3.1, one library, one recursion** (K1). `CertX` has one constructor per rule, A1's and A2's
  together, and `AbsRuleX` one structural recursion over the trees; the exclusion of every rule is
  proved once (`AbsRuleX.excl`, B2), with invariance under public agreement (`invariantX`). The
  exclusion lemma of each structural rule is A1's (`choice_excl`, `guardBody_excl`, …), used here and
  not restated. A1's two leaves of NEG4 (`guardAtom`, `guardProjAtom`) stay leaves, so the old leaf
  conversions keep their names; `guardProj` is their generalisation (A2.2).
* **Admissibility is defined by a checker** (K5). `checkX c ρ e` checks a given certificate at `ρ`;
  a universal premise (every value of an unknown, every successor, every environment) is checked by
  a procedure (`jointEmptyB`, `refutesN`, `parityOk`) and never by enumeration. `checkX_sound` is
  the only theorem a search relies on: the search (`absCertP?`) proposes a tree and returns it only
  if `checkX` accepts it, so any procedure may propose (K7), and a tree found by hand is as
  admissible as one found by the search.
* **A3.2, embeddings** (K2, B1). Step R2's certificates (`Cert`, `AbsRuleA`, `AdmA`) stay as the
  source of a translation (its rule library `libA` was retired in step A5). `Cert.toX` embeds them:
  roots (`Root.toX`), scope and printed text are kept, the meaning is kept in both directions (`absRuleA_iff_toX`), and an admissible old certificate is
  admissible (`AdmA.toX`). The converse fails, by design (K3): the extended library declares more
  trees admissible (a wider `Adm`, listed in the report).
* **A3.3, the linear checker's limits** (K4–K7). Multipliers on `≤` are non-negative, on `=` of either
  sign; a zero multiplier leaves its atom out of the refutation (its operands need not decode) and
  leaves the program unchanged: the atom's guard is still demanded where the program runs. The
  proposer of pairs is exact for refutations supported on one atom (`findRefutN_exact`, B3), and
  claims nothing beyond: outside that fragment an empty result is "no certificate found". A second
  proposer, Fourier–Motzkin elimination (`fmProposer`), is untrusted like the first.
* **A3.4, divisibility** (K8). `parity`: an equality whose coefficients on the unknowns have a common
  divisor that doesn't divide the constant (`parityOk_sound`, B4). Linear combination isn't
  stretched to cover it.
* **A3.5, the vector form** (K9). `freeN n ls`: `n` private number unknowns in an explicit order
  (`lets`, the innermost unknown at depth `0`), the atoms in the order of the leading guard chain, one
  coefficient row per atom, checked in one pass (`refutesN`, `refutesN_sound`, B5). A2's two-unknown
  check is its instance (`refutes := refutesN 2`, `AbsRuleX.free2`).
* **A2.5** The bounds of a private binding with an atom that doesn't read the unknown, decided at the
  environment before the meet (`srcLinB`, P9); refusal (`constant`, a foreign runtime ID) stays apart
  from falsity (an outer operand that doesn't decode).

**The parts** (step I14.2). This module was one file of 3449 lines; the namespace is still this one.
`AbsLinear` (rows, refutations, divisibility), `AbsCert` (certificates, exclusions), `AbsCheck` (the checker),
then side by side `AbsCheckSound` (its soundness), under `AbsEmbed` (R2's certificates), and
`AbsPropose` (proposers, the search), under `AbsPairs` (support two) and `AbsDirected` (the directed
search), which `AbsExact` joins (exactness at an input, the inventory's rows).

The extended library as a `RuleLib` is `libX`. Step A4 gives it a search directed by the table:

* **A4.1, A4.2, root-directed and value-free** (T1, T2). `findAtX P hints r ρ e` looks for a
  certificate whose root is `r` (the hints first, then the candidates for `r`), and returns it only
  where `checkX` accepts it; subproofs come from the fixed library, so a root the table disables may
  appear below the top (and the printed tree names it). `rsX P hints : RootSearch libX` uses it both
  for the value-facing check and for the value-free absence search, and `ckX` is
  `TableChecker.ofRootSearch (rsX P hints)`: the enabled roots tried in table order, never a first
  tree filtered by its root. Exactness is per root and per input (`findAtX_exact`, T8): the
  nullary roots and `letFree` (whose subtree procedures are complete for their fragment) are exact;
  `guardBody`, `choice`, `letCases`, `caseZero`, `caseSucc`, `pairFst`, `pairSnd`, `freeN` and
  `parity` are not, so an empty result with one of them enabled is "no certificate found".
* **A4.5, support two** (T10, B3). `findRefutN_support2`: if some multiplier list with at most two
  non-zero entries satisfies `refutesN`, the pair proposer finds a refutation, for any number of
  unknowns. Constructive (`ratioMax`, `two_rows`). Three rows (A3's T1) and divisibility stay outside.
* **T9** `compatA` adapted a checker of R2's library to this one; retired with that library in step A5
  (a supplied checker is stated over this library).

## The rule inventory (A4.6, T12; generated since step A5)

The inventory of the library behind `#logic_neg_table` is data since step A5 (Z1): `rowsX` here
(one or more rows per root, a total function of the root; `guardJoint` has two, top level and
bounds under `letFree`), the value rules' `ValRule.rowsVal`, together `ValRule.inventoryXV`. Each
row's exactness is the root's `exactKindX`, the decision the search reads (`rowsX_spec`).
`#logic_rule_inventory` checks the rows against the constructors of `CertX` and `ValCert` and prints
the table; the checked-in copy is the `#guard_msgs` in `Cleap/Bridge/A5Tests.lean`.
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal le_fstVal atomFalse atomFalse_spec
  atomFalse_of envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert Root AbsRuleA AdmA split
  split_none split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl
  guardBody_excl letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead?
  jointEmpty bounds)
open Cleap.Bridge.NegTable (RuleLib TableChecker Table RootSearch)

namespace Cleap.Bridge.AbsCases

/-! ## The search of `AbsPropose` is sound -/

/-- **The search is sound**: the relation holds at the certificate it returns. -/
theorem absCertX?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : AbsRuleX c ρ e :=
  checkX_sound (absCertP?_check h)

theorem absCertX?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : Excl ρ e :=
  (absCertX?_sound h).excl

/-! ## A6.5: one leading-atom summary for the root requests of a listing (Z9)

At a term that starts with a guard on an atom, three roots depend on the chain of leading atoms:
the false head (`guardAtom`), a false leading atom (`guardJoint`), and the body, whose own chain is
the rest (`guardBody`). `listAtX` computes the first false atom once, when it is first read, and
answers each from it: a root that the summary excludes has no candidate, so nothing is replayed for
it. Every candidate that is proposed is still checked by `checkX`, which reads no summary. The
summary belongs to one term and environment, as `AbsRules.firstFalse_agree` allows; below a binder,
at a field or in a branch, a new one is computed. -/

/-- **The candidates for a root, given the summary of the chain** (Z9). -/
def candsAtL {Γ : Ctx} {a : Ty} (P : Proposer) (ff : Thunk (Option Nat)) (r : RootX) (ρ : Env Γ)
    (e : Tm Γ a) : List CertX :=
  match r, e with
  | .guardAtom, .guard (.atom ..) _ => if ff.get == some 0 then [.guardAtom] else []
  | .guardJoint, .guard (.atom ..) _ => if ff.get.isSome then [.guardJoint] else []
  | .guardBody, .guard (.atom ..) e' =>
    -- The summary of the rest: the chain's, one shorter; unknown below a false head.
    let s : Option (Option Nat) := match ff.get with
      | some 0 => none
      | some (j + 1) => some (some j)
      | none => some none
    match proposeS P ρ s e' with
    | some c => if checkX c ρ e' then [.guardBody c] else []
    | none => []
  | r, e => candsAtW (proposeWith true P) P r ρ e

/-- **The root requests of one listing** (Z9): one summary, each candidate checked from scratch. -/
def listAtX {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (ρ : Env Γ)
    (e : Tm Γ a) : NegTable.Requests libX a :=
  if share then
    let ff : Thunk (Option Nat) := .mk fun _ => AbsRules.firstFalse ρ (leadAtoms e)
    ⟨fun r _ => (hints ++ candsAtL P ff r ρ e).find? fun c => c.root == r && checkX c ρ e⟩
  else ⟨fun r _ => findAtXS false P hints r ρ e⟩

/-- A candidate the checker refuses changes no search. -/
theorem find?_append_refused {α : Type} {p : α → Bool} {xs : List α} {c : α} (h : p c = false) :
    (xs ++ [c]).find? p = (xs ++ []).find? p := by
  rw [List.find?_append, List.find?_append]
  simp only [List.find?_cons, h, List.find?_nil]

/-- **Z9: a listing with one summary returns what the separate root requests return.** -/
theorem listAtX_eq {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (ρ : Env Γ)
    (e : Tm Γ a) (r : RootX) (v : Val a) :
    (listAtX share P hints ρ e).find r v = findAtXS share P hints r ρ e := by
  cases share with
  | false => rfl
  | true =>
    show (hints ++ candsAtL P _ r ρ e).find? _ = (hints ++ candsAtW (proposeWith true P) P r ρ e).find? _
    cases e with
    | guard g e' =>
      cases g with
      | atom rel ts k =>
        have hh : ∀ b, Atom.holds? ρ ⟨rel, ts, k⟩ = b →
            checkX .guardAtom ρ (.guard (.atom rel ts k) e') = !b := fun b hb => by
          show atomFalse ρ rel ts k = _
          rw [AbsRules.atomFalse_eq, hb]
        cases r with
        | guardAtom =>
          show (hints ++ if AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) == some 0
            then [CertX.guardAtom] else []).find? _ = (hints ++ [CertX.guardAtom]).find? _
          rw [firstFalse_guard]
          cases hb : Atom.holds? ρ ⟨rel, ts, k⟩ with
          | false => rfl
          | true =>
            have : ((if true = true then (AbsRules.firstFalse ρ (leadAtoms e')).map (· + 1) else some 0)
                == some 0) = false := by
              cases AbsRules.firstFalse ρ (leadAtoms e') <;> rfl
            rw [this]
            refine (find?_append_refused ?_).symm
            rw [hh true hb]; rfl
        | guardJoint =>
          show (hints ++ if (AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e'))).isSome
            then [CertX.guardJoint] else []).find? _ = (hints ++ [CertX.guardJoint]).find? _
          rw [← anyFalse_eq_firstFalse]
          cases hb : anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) with
          | true => rfl
          | false =>
            refine (find?_append_refused ?_).symm
            show (_ && anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e'))) = false
            rw [hb, Bool.and_false]
        | guardBody =>
          have hs : ∀ s, SummaryOk ρ e' s → (match proposeS P ρ s e' with
              | some c => if checkX c ρ e' then [CertX.guardBody c] else []
              | none => []) = candsAtW (proposeWith true P) P .guardBody ρ (.guard (.atom rel ts k) e') := by
            intro s hs
            show _ = (match proposeWith true P ρ e' with
              | some c => if checkX c ρ e' then some c else none
              | none => none).toList.map CertX.guardBody
            rw [proposeWith_eq, proposeS_eq e' ρ s hs]
            cases propose P ρ e' with
            | none => rfl
            | some c => cases hc : checkX c ρ e' <;> simp [hc]
          congr 2
          refine hs _ ?_
          show SummaryOk ρ e' (match AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) with
            | some 0 => none | some (j + 1) => some (some j) | none => some none)
          rw [firstFalse_guard]
          cases Atom.holds? ρ ⟨rel, ts, k⟩ with
          | false => exact .none
          | true =>
            intro ff h
            cases hf : AbsRules.firstFalse ρ (leadAtoms e') <;> rw [hf] at h <;> cases h <;> rfl
        | _ => rfl
      | _ => cases r <;> rfl
    | _ => cases r <;> rfl

/-- A support-two witness, if supplied, read as the hypothesis of `findAtX_exactAt`. -/
theorem SupportTwo.ofOption {P : Proposer} : (two : Option (PLift (SupportTwo P))) →
    two.isSome = true → SupportTwo P
  | some w, _ => w.down

/-- The witness for the proposer of pairs (support-two lemma `findRefutN_support2`). -/
def pairTwo : Option (PLift (SupportTwo pairProposer)) := some ⟨pairProposer_two⟩

/-- **The search by root of the extended library** (T1, T2, T3): the absence search is `findAtX`;
the value-facing search is the same search, since admissibility doesn't read the value (T3: derived
from the absence search). -/
def rsX (P : Proposer) (hints : List CertX := []) (two : Option (PLift (SupportTwo P)) := none)
    (share : Bool := true) : RootSearch libX where
  name := if two.isSome then "rsX (extended library by enabled root; freeN exact within two leading atoms)"
    else "rsX (extended library by enabled root)"
  find r ρ e _ := findAtXS share P hints r ρ e
  find_sound h := findAtX_sound ((findAtXS_eq ..).symm.trans h)
  findExact r _ e _ := exactAtX two.isSome r e
  find_exact hx h c hc hadm := by
    have := findAtX_exactAt (SupportTwo.ofOption two) hx ((findAtXS_eq ..).symm.trans h) c hc
    have h' : checkX c _ _ = true := hadm
    rw [this] at h'; cases h'
  abs r ρ e := findAtXS share P hints r ρ e
  abs_sound h :=
    have h := (findAtXS_eq ..).symm.trans h
    ⟨(findAtX_sound h).1, rfl, fun _ => (findAtX_sound h).2⟩
  requests ρ e := listAtX share P hints ρ e
  requests_eq ρ e r v := listAtX_eq share P hints ρ e r v
  absExact r _ e := exactAtX two.isSome r e
  abs_exact hx h c hc _ hall := by
    have := findAtX_exactAt (SupportTwo.ofOption two) hx ((findAtXS_eq ..).symm.trans h) c hc
    have h' : checkX c _ _ = true := hall .bot
    rw [this] at h'; cases h'

/-- **The checker of the extended library for a table** (T1, T8): directed by the enabled roots in
table order; supplied certificates first at each root; exact where every enabled root's search is
(`exactAtX`: without a support-two witness, `freeN` is never exact). -/
def ckX (P : Proposer) (hints : List CertX := []) : TableChecker libX :=
  .ofRootSearch (rsX P hints)

/-! ## NEG4's leaves (Z4: exactness transfers only at the leaves)

Step A1's library and its checkers were retired in step A5 (with the adapter `compatA` of step A4's
T9); the translation `Cert.toX` and `AdmA.toX` (H1) stay. -/

/-- **NEG4's two leaves are checked exactly**: a leaf rule holds iff its certificate checks. -/
theorem checkX_leaf_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (n : AbsName) :
    checkX n.leaf.toX ρ e = true ↔ AbsRuleN n ρ e := by
  refine ⟨fun h => absRuleN_iff_absRuleX.mpr (checkX_sound h), fun h => ?_⟩
  have hx := absRuleN_iff_absRuleX.mp h
  cases n with
  | guardAtom =>
    cases hx with
    | guardAtom hf => exact atomFalse_of hf
  | guardProjAtom =>
    cases hx with
    | guardProjAtom hf => exact atomFalse_of hf

end Cleap.Bridge.AbsCases
