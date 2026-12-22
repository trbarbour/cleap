import Cleap.Bridge.AbsDirected
import Cleap.Bridge.AbsPairs

/-!
# Cleap.Bridge.AbsExact: exactness at an input, and the published inventory

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

Which root's search is exact at this input (A5.2), and the rows of the rule inventory (A5.1).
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

namespace Cleap.Bridge.AbsCases

/-! ## A5.2: exactness at this input (Z2)

`freeN` is exact at an input where every peeled body has at most two leading atoms: the support-two
lemma (T10 of A4) then makes a proposer complete for every refutation there, since a refutation has
one multiplier per row. The bound counts rows, not unknowns: with three necessary rows an empty
search says nothing about satisfiability. -/

/-- A proposer complete for refutations with at most two non-zero multipliers (A4's T10 property). -/
def SupportTwo (P : Proposer) : Prop :=
  ∀ (Γ : Ctx) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) (ls : List Int),
    refutesN n ρ cs ls = true → ls.countP (· != 0) ≤ 2 → (findRefutN P n ρ cs).isSome

/-- The pair proposer has the property (`findRefutN_support2`). -/
theorem pairProposer_two : SupportTwo pairProposer := fun _ _ _ _ _ h hs => findRefutN_support2 h hs

/-- Every body under the leading private number bindings has at most two leading atoms. -/
def rowsLeTwo {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Bool :=
  (List.range (chainLen e + 1)).all fun n => match peel n e with
    | some body => decide ((leadAtoms body).length ≤ 2)
    | none => true

theorem chainLen_lets {Γ : Ctx} {a : Ty} : ∀ (n : Nat) (body : Tm (natCtx n Γ) a),
    chainLen (lets n body) = n + chainLen body
  | 0, _ => (Nat.zero_add _).symm
  | n + 1, body => by
    show chainLen (lets n (.let_ .free body)) = _
    rw [chainLen_lets n]
    show n + (chainLen body + 1) = n + 1 + chainLen body
    omega

theorem le_chainLen_of_peel {Γ : Ctx} {a : Ty} {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a}
    (h : peel n e = some body) : n ≤ chainLen e := by
  rw [peel_spec h, chainLen_lets]; exact Nat.le_add_right _ _

/-- **The kind of exactness of a root's search** (Z1, Z2): one decision, read both by the search
(`exactAtX`) and by the published inventory (A5.1). -/
inductive ExactKind where
  /-- An empty result is exact at every input. -/
  | always
  /-- Exact where every peeled body has at most two leading atoms, given a proposer with
  `SupportTwo` (the bound counts rows, not unknowns). -/
  | withinTwoRows
  /-- Never claimed: an empty result is "no certificate found". -/
  | never
  deriving DecidableEq, Repr

/-- The kind of exactness of each root's search. -/
def exactKindX : RootX → ExactKind
  | .guardAtom | .guardProjAtom | .guardProj | .fail | .guardJoint | .letFree => .always
  | .freeN => .withinTwoRows
  | .choice | .guardBody | .letCases | .caseZero | .caseSucc | .pairFst | .pairSnd | .parity => .never

/-- A4's exact roots are the roots of kind `always`. -/
theorem exactRootX_iff (r : RootX) : exactRootX r = true ↔ exactKindX r = .always := by
  cases r <;> decide

/-- **Exactness of a root's search at this input** (Z2), from its kind. `two`: the proposer has
`SupportTwo`. -/
def exactAtX {Γ : Ctx} {a : Ty} (two : Bool) (r : RootX) (e : Tm Γ a) : Bool :=
  match exactKindX r with
  | .always => true
  | .withinTwoRows => two && rowsLeTwo e
  | .never => false

/-- The text of a kind of exactness, as the inventory prints it (A5.1). -/
def ExactKind.text : ExactKind → String
  | .always => "exact at every input"
  | .withinTwoRows => "exact where every peeled body has at most two leading atoms (support two: rows, not unknowns)"
  | .never => "never claimed: an empty result is \"no certificate found\""

/-! ## A5.1: the published inventory (Z1)

One row per rule, keyed by root: `rowsX` is a total function of the root (a new root without rows
does not compile) and every row's exactness is `(exactKindX r).text` (`rowX`), the decision the
search reads. `#logic_rule_inventory` checks the rows against the constructors of `CertX` and prints
the table; the checked-in copy is in `Cleap/Bridge/A5Tests.lean`. -/

open Cleap.Bridge.NegTable (RuleRow) in
/-- A row of the extended library, its exactness from the root. -/
def rowX (r : RootX) (ctor : Lean.Name) (applies printed demand evidence : String) : RuleRow RootX :=
  { root := r, ctor, applies, printed, demand, evidence, exact := (exactKindX r).text }

open Cleap.Bridge.NegTable (RuleRow) in
/-- **The rules of the extended library, by root** (Z1). `guardJoint` has two rules: at the top
level it reads atoms closed at the environment; under `letFree` it is the bounds procedure on the
bound unknown. -/
def rowsX : RootX → List (RuleRow RootX)
  | .guardAtom => [rowX .guardAtom ``CertX.guardAtom "anywhere" "guardAtom"
      "`atom &> e`, the atom false at the environment (an outer operand that doesn't decode counts as false)"
      "leaf: a false guard atom, so `atom &> e` has no output"]
  | .guardProjAtom => [rowX .guardProjAtom ``CertX.guardProjAtom "anywhere" "guardProjAtom"
      "`(let y := x.1; atom) &> e`, the atom false at the first field of `x`"
      "leaf: a false atom on a first field, so the guarded term has no output"]
  | .guardProj => [rowX .guardProj ``CertX.guardProj "anywhere" "guardProj"
      "a guard whose condition is a chain of `let`-bound projections then an atom, false at the chain's environment"
      "leaf: a false atom after the projection chain, so the guarded term has no output"]
  | .fail => [rowX .fail ``CertX.fail "anywhere" "fail"
      "`failed`"
      "leaf: `failed` has no output"]
  | .choice => [rowX .choice ``CertX.choice "anywhere" "choice(l, r)"
      "`e₁ ? e₂`, both subtrees accepted"
      "no output of either branch gives no output of the choice"]
  | .guardJoint => [
      rowX .guardJoint ``CertX.guardJoint "top level" "guardJoint"
        "some atom of the leading guard chain is false at the environment (`anyFalse`)"
        "leaf: one false atom of the chain, so the chain fails",
      rowX .guardJoint ``CertX.guardJoint "under `letFree` (bounds only)" "letFree(…guardJoint…)"
        "the leading atoms on the bound unknown have an empty set of values (`jointEmptyB`); atoms that don't read the unknown decided first"
        "leaf at every value of the bound unknown: no value passes the chain"]
  | .guardBody => [rowX .guardBody ``CertX.guardBody "anywhere" "guardBody(c)"
      "`g &> e`, the subtree accepted for `e`"
      "no output of the body gives no output behind the guard (`g` still demanded where the program runs)"]
  | .letFree => [rowX .letFree ``CertX.letFree "anywhere" "letFree(c)"
      "`let y := free; body`, `c` valid at every value of `y` (`checkAll` on a number, `checkIndep` on another type)"
      "no output at every value of the unknown gives no output of the binding"]
  | .letCases => [rowX .letCases ``CertX.letCases "anywhere" "letCases(zero: cz, succ: cs)"
      "`let y := free; body` on a number, `cz` at `y = 0` and `cs` at every successor (`checkSucc`)"
      "no output at zero and at every successor gives no output of the binding"]
  | .caseZero => [rowX .caseZero ``CertX.caseZero "anywhere" "caseZero(c)"
      "a match on a number variable whose value at the environment is zero, `c` for the zero branch"
      "no output of the zero branch gives no output of the match"]
  | .caseSucc => [rowX .caseSucc ``CertX.caseSucc "anywhere" "caseSucc(c)"
      "a match on a number variable whose value at the environment is a successor, `c` for the successor branch"
      "no output of the successor branch gives no output of the match"]
  | .pairFst => [rowX .pairFst ``CertX.pairFst "anywhere" "pairFst(c)"
      "`(e₁, e₂)`, `c` for `e₁`"
      "no output of the first component gives no total output of the pair"]
  | .pairSnd => [rowX .pairSnd ``CertX.pairSnd "anywhere" "pairSnd(c)"
      "`(e₁, e₂)`, `c` for `e₂`"
      "no output of the second component gives no total output of the pair"]
  | .freeN => [rowX .freeN ``CertX.freeN "anywhere" "free{n}(multipliers ls)"
      "`n` private number unknowns, the leading atoms refuted by `ls` (`refutesN`: `≤` with non-negative, `=` with any multiplier; combined coefficients `≥ 0`, constant `> 0`)"
      "a contradictory combination of the leading atoms: no values of the unknowns pass the guard chain"]
  | .parity => [rowX .parity ``CertX.parity "anywhere" "parity{n}(atom i, divisor d)"
      "`n` private number unknowns, the `i`-th leading atom an equality whose coefficients `d` divides and whose constant it doesn't"
      "an equality with no integer solution: no values of the unknowns pass the guard chain"]

/-- Every row's root is its key, and its exactness is the root's (Z1, Z2: one decision). -/
theorem rowsX_spec (r : RootX) : ∀ x ∈ rowsX r, x.root = r ∧ x.exact = (exactKindX r).text := by
  cases r <;> intro x hx <;> simp only [rowsX, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    first | (subst hx; exact ⟨rfl, rfl⟩) | (rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩)

/-- **Exactness at this input** (Z2, extends `findAtX_exact`): at a root whose search is exact here,
an empty result means that no certificate with that root checks. -/
theorem findAtX_exactAt {Γ : Ctx} {a : Ty} {P : Proposer} {two : Bool} (htwo : two = true → SupportTwo P)
    {hints : List CertX} {r : RootX} {ρ : Env Γ} {e : Tm Γ a} (hx : exactAtX two r e = true)
    (h : findAtX P hints r ρ e = none) (c : CertX) (hc : c.root = r) : checkX c ρ e = false := by
  cases r with
  | freeN =>
    have h2 : two = true ∧ rowsLeTwo e = true := by
      simp only [exactAtX, exactKindX, Bool.and_eq_true] at hx; exact hx
    have hP := htwo h2.1
    cases c with
    | freeN n ls =>
      cases hcx : checkX (.freeN n ls) ρ e with
      | false => rfl
      | true =>
        exfalso
        have hcx' := hcx
        rw [checkX_freeN] at hcx'
        cases hp : peel n e with
        | none => rw [hp] at hcx'; cases hcx'
        | some body =>
          rw [hp] at hcx'
          have hn := le_chainLen_of_peel hp
          have hrow : (leadAtoms body).length ≤ 2 := by
            have := List.all_eq_true.mp h2.2 n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
            rw [hp] at this; exact of_decide_eq_true this
          have hlen := refutesN_length hcx'
          have hcnt : ls.countP (· != 0) ≤ 2 :=
            Nat.le_trans (List.countP_le_length) (hlen ▸ hrow)
          obtain ⟨ls', hls'⟩ := Option.isSome_iff_exists.mp (hP _ _ _ _ _ hcx' hcnt)
          have hm : CertX.freeN n ls' ∈ candsAt P .freeN ρ e := by
            show CertX.freeN n ls' ∈ (List.range (chainLen e + 1)).reverse.filterMap fun n =>
              match peel n e with
              | some body => (findRefutN P n ρ (leadAtoms body)).map (.freeN n)
              | none => none
            refine List.mem_filterMap.mpr ⟨n, List.mem_reverse.mpr
              (List.mem_range.mpr (Nat.lt_succ_of_le hn)), ?_⟩
            rw [hp]; simp only [hls', Option.map_some]
          have hck : checkX (.freeN n ls') ρ e = true := by
            rw [checkX_freeN, hp]; exact findRefutN_spec hls'
          have hno := List.find?_eq_none.mp h (.freeN n ls') (List.mem_append_right _ hm)
          simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hno
          exact hno rfl hck
    | _ => cases hc
  | guardAtom => exact findAtX_exact rfl h c hc
  | guardProjAtom => exact findAtX_exact rfl h c hc
  | guardProj => exact findAtX_exact rfl h c hc
  | fail => exact findAtX_exact rfl h c hc
  | guardJoint => exact findAtX_exact rfl h c hc
  | letFree => exact findAtX_exact rfl h c hc
  | _ => cases hx

end Cleap.Bridge.AbsCases
