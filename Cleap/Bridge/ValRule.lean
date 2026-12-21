import Cleap.Bridge.NegTable
import Cleap.Bridge.AbsCases

/-!
# Cleap.Bridge.ValRule: value exclusion by inversion (steps R3.3, R4.3)

doc/TASK-R3.md R3.3, Q7, A3; Fable's ruling 1 on R3 (P2). The first rule of scope *this value*
(`Scope.valueExcluded`): at `let y := free; guard c₁; …; guard cₙ; y`, a requested total output
`v` is excluded when some atom `cᵢ` is false with `v` for `y`.

**The inverse relation (Q7).** Substituting the output for the private variable is licensed only by
a lemma about every preimage. Until step R4 that lemma was "the result is the variable" (`resVar?`).
Since step R4.3 (S5-S7; Fable's ruling 1 on R4) the image reader `img?` reads the result through
the guard chain in the grammar `R ::= variable | zero | succ R` against the requested value, and
`img?_sound` proves what it reads for every environment deriving a total value: a successor at
zero, or a constant other than the value, is outside the image; a successor at a successor peels
one (U3's shift law); a variable holds the value. `pre?` reads it under the private binder: the
binder's preimage is a point, a public variable says nothing or puts the value outside. A constant
equal to the value says nothing (R3's T3: for `let y := free; guard (y = 0); 1` the value 1 is a
result, though the guard fails with 1 for `y`).

Restricted to one private binder at the top; anything else is refused by name in
`#logic_neg_table` (`readsImage`) when the table enables a value root.

* `valGuard`, `valGuard_excl` (R3's A3, R4's A2): the preimage is a point where a guard fails.
* `outImage`, `outImage_excl` (R4's A2): the value is outside the image (S6: a second reason, a
  second certificate).
* `libVal`, `valRootChecker`: the rules as a library with roots `valueGuard`, `outsideImage` (scope
  *this value*) and its checker by root (no absence certificate: the scope is not *no result*).
* `libAV`, `libAVChecker`: step A1's library beside it (`RuleLib.sum`), the library of
  `#logic_neg_table`; its checker is `TableChecker.ofRoots`, so search, listing and absence search
  cohere (Q8) and list one tree per root (Q9).
-/

namespace Cleap.Bridge.ValRule

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.NEG4Absence (AbsRule atomFalse atomFalse_spec)
open Cleap.Bridge.NegTable (RuleLib RootChecker TableChecker Scope libA libRootChecker)

/-- Whether some atom of the guard chain is false in `σ`. -/
def chainFalse {Δ : Ctx} {τ : Ty} (σ : Env Δ) : Tm Δ τ → Bool
  | .guard (.atom rel ts k) e => atomFalse σ rel ts k || chainFalse σ e
  | .guard _ e => chainFalse σ e
  | _ => false

/-- A false atom in the guard chain excludes every total value. -/
theorem chainFalse_excl {Δ : Ctx} {τ : Ty} {σ : Env Δ} :
    ∀ {t : Tm Δ τ} {v : Val τ}, chainFalse σ t = true → Total v → ¬ Derives σ t v := by
  intro t
  induction t with
  | guard c e _ ih =>
    intro v h hv hd
    cases c with
    | atom rel ts k =>
      simp only [chainFalse, Bool.or_eq_true] at h
      rcases h with h | h
      · exact (AbsRule.guardAtom (e := e) (atomFalse_spec h)).excl hv hd
      · rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
        · exact nomatch hv
        · exact ih h hv he
    | _ =>
      rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
      · exact nomatch hv
      · exact ih h hv he
  | _ => intro v h; simp [chainFalse] at h

/-- What the image rule learns about the private binder `y : b` from a requested output. -/
inductive Pre (b : Ty) where
  | outside
  | point (u : Val b)
  | any
  deriving DecidableEq, Repr

/-- What a `Pre` says about the binder's value. -/
def Pre.Holds {b : Ty} : Pre b → Val b → Prop
  | .outside, _ => False
  | .point u, w => w = u
  | .any, _ => True

/-- What the image reader learns in any context: nothing is a preimage (`outside`), anything may
be (`any`), or the variable `x` holds the value `w` in every environment deriving the output. -/
inductive ImgRes (Δ : Ctx) where
  | outside
  | any
  | var {c : Ty} (x : Var Δ c) (w : Val c)

/-- What an `ImgRes` says about an environment. -/
def ImgRes.Holds {Δ : Ctx} (σ : Env Δ) : ImgRes Δ → Prop
  | .outside => False
  | .any => True
  | .var x w => w = σ.get x

/-- **The image reader** (S5, S7): the result read through its guards, in the grammar
`R ::= variable | zero | succ R`, against the requested value. A successor at zero is outside; a
constant other than the value is outside; a successor at a successor peels one; `none` where the
shape is not read. Structural on the term, so it reduces in the kernel. -/
def img? {Δ : Ctx} : {c : Ty} → Tm Δ c → Val c → Option (ImgRes Δ)
  | _, .guard _ e, v => img? e v
  | _, .var x, v => some (.var x v)
  | _, .nzero, v => some (if v = .nzero then .any else .outside)
  | _, .succ e, .succ v => img? e v
  | _, .succ _, .nzero => some .outside
  | _, _, _ => none

/-- **The image reader is sound**: at a total derived value, what it reads holds of the
environment (a derived value is below the variable's, and equal at a total value). -/
theorem img?_sound {Δ : Ctx} (σ : Env Δ) {c : Ty} (t : Tm Δ c) :
    ∀ {v : Val c} {r : ImgRes Δ}, img? t v = some r → Total v → Derives σ t v → r.Holds σ := by
  induction t with
  | guard _ e _ ih =>
    intro v r h hv hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
    · exact nomatch hv
    · exact ih σ h hv he
  | var x =>
    intro v r h hv hd
    cases h; exact hv.le_eq (Derives.var_iff.mp hd)
  | nzero =>
    intro v r h hv hd
    have : v = .nzero := hv.le_eq (Derives.nzero_iff.mp hd)
    subst this; cases h; trivial
  | succ e ih =>
    intro v r h hv hd
    rcases Derives.succ_iff.mp hd with rfl | ⟨v', rfl, he⟩
    · exact nomatch hv
    · exact ih σ h (Total.succ_iff.mp hv) he
  | _ => intro v r h; simp [img?] at h

/-- A variable of `b :: Γ` read at output `v`: the private binder gets the point `v`; a public
variable says nothing (`any`) where it holds `v`, and puts `v` outside otherwise. -/
def varPre {Γ : Ctx} {b c : Ty} (ρ : Env Γ) : Var (b :: Γ) c → Val c → Pre b
  | .here, v => .point v
  | .there x, v => if v = ρ.get x then .any else .outside

/-- The reader's result under the private binder `y : b`, with the public environment `ρ`. -/
def ImgRes.pre {Γ : Ctx} {b : Ty} (ρ : Env Γ) : ImgRes (b :: Γ) → Pre b
  | .outside => .outside
  | .any => .any
  | .var x w => varPre ρ x w

/-- **The image rule's reading** of the body `t` under `let y := free`, at the value `v`. -/
def pre? {Γ : Ctx} {b c : Ty} (ρ : Env Γ) (t : Tm (b :: Γ) c) (v : Val c) : Option (Pre b) :=
  (img? t v).map (ImgRes.pre ρ)

/-- **A2's core**: every preimage `u` of a total requested value satisfies what `pre?` reads. -/
theorem pre?_sound {Γ : Ctx} {b c : Ty} {ρ : Env Γ} {u : Val b} (t : Tm (b :: Γ) c) {v : Val c}
    {p : Pre b} (h : pre? ρ t v = some p) (hv : Total v) (hd : Derives (Env.cons u ρ) t v) :
    p.Holds u := by
  unfold pre? at h
  cases hr : img? t v with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases h
    have hh := img?_sound (Env.cons u ρ) t hr hv hd
    cases r with
    | outside => exact hh
    | any => trivial
    | var x w =>
      cases x with
      | here => exact (hh : w = u).symm
      | there x =>
        have hw : w = ρ.get x := hh
        simp [ImgRes.pre, varPre, hw, Pre.Holds]

/-- The shape the image reader reads, whatever the value: a result in the grammar
`R ::= y | public variable | zero | succ R` behind guards. -/
def resShape {Δ : Ctx} {c : Ty} : Tm Δ c → Bool
  | .guard _ e => resShape e
  | .var _ => true
  | .nzero => true
  | .succ e => resShape e
  | _ => false

/-- Whether the value rules read the body at all: `let y := free; guards; R` with `R` in the
grammar (`#logic_neg_table` refuses value roots by name otherwise). -/
def readsImage {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .let_ .free t => resShape t
  | _ => false

/-- **The value guard** (Q7; generalised in step R4, S5/S6): `let y := free; guards; R`, where
the image reader fixes the preimage `y := u` of the requested value (`pre?` gives `point u`) and an
atom of the guards is false at `y := u`. For `R = y` this is step R3's rule. -/
def valGuard {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ .free t, v =>
    match pre? ρ t v with
    | some (.point u) => chainFalse (.cons u ρ) t
    | _ => false
  | _, _ => false

/-- **A3 of step R3, A2 of step R4**: the value guard excludes its (total) value. -/
theorem valGuard_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : valGuard ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold valGuard at h
  split at h
  · rename_i b t
    obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
    split at h
    · rename_i u hp
      have hwu : w = u := pre?_sound t hp hv hw
      subst hwu
      exact chainFalse_excl h hv hw
    · cases h
  · cases h

/-- **Outside the image** (step R4, S5-S7): `let y := free; guards; R` where the image reader
finds that no value of `y` gives the requested value (`pre?` gives `outside`): a successor at
zero, or a constant or public variable other than the value. -/
def outImage {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ .free t, v => pre? ρ t v == some .outside
  | _, _ => false

/-- **A2 of step R4**: a value outside the image is excluded (when total). -/
theorem outImage_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : outImage ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold outImage at h
  split at h
  · rename_i b t
    obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
    have hp : pre? ρ t v = some .outside := beq_iff_eq.mp h
    exact pre?_sound t hp hv hw
  · cases h

/-- The one root of the value library. -/
inductive ValRoot where
  | valueGuard
  | outsideImage
  deriving DecidableEq, Repr

/-- The one certificate of the value library (the decision `valGuard` is its whole proof). -/
inductive ValCert where
  | valueGuard
  | outsideImage
  deriving DecidableEq, Repr

/-- A certificate's root (one each). -/
def ValCert.root : ValCert → ValRoot
  | .valueGuard => .valueGuard
  | .outsideImage => .outsideImage

/-- A root's name. -/
def ValRoot.label : ValRoot → String
  | .valueGuard => "valueGuard"
  | .outsideImage => "outsideImage"

/-- A certificate's decision. -/
def ValCert.decide {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : ValCert → Bool
  | .valueGuard => valGuard ρ e v
  | .outsideImage => outImage ρ e v

theorem ValCert.excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    ∀ {c : ValCert}, c.decide ρ e v = true → Total v → ¬ Derives ρ e v
  | .valueGuard, h, hv => valGuard_excl h hv
  | .outsideImage, h, hv => outImage_excl h hv

/-- **The value library** (scope *this value*). -/
def libVal : RuleLib where
  Root := ValRoot
  Cert := ValCert
  root := ValCert.root
  roots c := [c.root]
  label := ValRoot.label
  text c := c.root.label
  scope _ := .valueExcluded
  Adm c ρ e v := c.decide ρ e v = true
  excl h hv := ValCert.excl h hv
  noResult hs _ := nomatch hs

/-- The certificate of a root. -/
def ValRoot.cert : ValRoot → ValCert
  | .valueGuard => .valueGuard
  | .outsideImage => .outsideImage

theorem ValRoot.cert_root : ∀ r : ValRoot, r.cert.root = r
  | .valueGuard => rfl
  | .outsideImage => rfl

theorem ValCert.root_cert : ∀ c : ValCert, c.root.cert = c
  | .valueGuard => rfl
  | .outsideImage => rfl

/-- Its checker by root: the root's decision; no absence certificate. -/
def valRootChecker : RootChecker libVal where
  find r ρ e v := if r.cert.decide ρ e v then some r.cert else none
  find_sound {_ _ r ρ e v c} h := by
    by_cases hg : r.cert.decide ρ e v = true
    · simp only [hg, if_true, Option.some.injEq] at h
      subst h; exact ⟨ValRoot.cert_root r, hg⟩
    · simp only [hg, Bool.false_eq_true, if_false, reduceCtorEq] at h
  find_complete {_ _ ρ e v c} h := by
    show (if c.root.cert.decide ρ e v then some c.root.cert else none).isSome = true
    have h' : c.decide ρ e v = true := h
    rw [ValCert.root_cert]
    simp only [h', if_true, Option.isSome_some]
  abs _ _ _ := none
  abs_sound h := nomatch h
  abs_complete hs := nomatch hs

/-- **The library of `#logic_neg_table`** (step R3): step A1's absence rules beside the value guard. -/
abbrev libAV : RuleLib := libA.sum libVal

instance : DecidableEq libAV.Cert :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsRules.Cert ⊕ ValCert))
instance : DecidableEq libAV.Root :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsRules.Root ⊕ ValRoot))
instance : Repr libAV.Cert := inferInstanceAs (Repr (Cleap.Bridge.AbsRules.Cert ⊕ ValCert))

/-- **Its checker** (Q8, Q9): root by root, both libraries' checkers. -/
def libAVChecker : TableChecker libAV :=
  TableChecker.ofRoots (libRootChecker.sum valRootChecker)

open Cleap.Bridge.NegTable (NegQuery Table) in
open Cleap.Bridge.NEG4Absence (AbsName AbsRuleN) in
/-- **C5 of step R2, over the sum library**: for a table of NEG4's leaf roots (from step A1's library),
the table's evidence is R1's (`∃ n, n ∈ table ∧ AbsRuleN n …`). -/
theorem tableEv_inlLeaves {Γ : Cleap.Source.Ctx} {a : Ty} (q : NegQuery Γ a) (ns : List AbsName) (tbl : Table libAV.Root)
    (htbl : tbl.names = ns.map (Sum.inl ∘ AbsName.toRoot)) (ρ : KicsLean.Valuation) (v : Val a) :
    q.tableEv libAV tbl ρ v ↔ ∃ n, n ∈ ns ∧ AbsRuleN n (q.env 0 ρ) q.body := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [htbl] at hc
    obtain ⟨n, hn, hr⟩ := List.mem_map.mp hc
    cases c with
    | inl c =>
      have hr' : AbsName.toRoot n = Cleap.Bridge.AbsRules.Cert.root c := Sum.inl.inj hr
      have hcl := Cleap.Bridge.AbsRules.eq_leaf_of_root hr'.symm
      subst hcl
      exact ⟨n, hn, Cleap.Bridge.AbsRules.absRuleN_iff_admA.mpr h⟩
    | inr c => cases hr
  · rintro ⟨n, hn, h⟩
    refine ⟨.inl n.leaf, ?_, Cleap.Bridge.AbsRules.absRuleN_iff_admA.mp h⟩
    show Sum.inl (Cleap.Bridge.AbsRules.Cert.root n.leaf) ∈ tbl.names
    rw [htbl, Cleap.Bridge.AbsRules.leaf_root]
    exact List.mem_map_of_mem (f := Sum.inl ∘ AbsName.toRoot) hn

/-! ## A4.3, A4.4: the value rules composed with the extended absence library (step A4, T3, T5)

`libXV` is the library of `#logic_neg_table` from step A4 on: the extended absence library (`libX`,
step A3) beside the value guard. Its checker is the sum of two searches by root: the extended
library's, directed by the enabled roots and value-free (`AbsCases.rsX`), and the value guard's,
exact (`valRootChecker`). The absence request reads only the first summand's absence search, so a
success about one value never answers a request about existence (T4). `libAV` and `libAVChecker`
stay as the compatibility library of step R3. -/

open Cleap.Bridge.AbsCases (libX rsX pairProposer Proposer) in
/-- **The library of `#logic_neg_table`** (step A4): the extended absence rules beside the value
guard. -/
abbrev libXV : RuleLib := libX.sum libVal

instance : DecidableEq libXV.Cert :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsCases.CertX ⊕ ValCert))
instance : DecidableEq libXV.Root :=
  inferInstanceAs (DecidableEq (Cleap.Bridge.AbsCases.RootX ⊕ ValRoot))
instance : Repr libXV.Cert := inferInstanceAs (Repr (Cleap.Bridge.AbsCases.CertX ⊕ ValCert))

/-- The value library has no scheme of scope *no result*. -/
theorem libVal_scope (r : libVal.Root) : libVal.scope r ≠ .noResult := fun h => nomatch h

/-! ## A5.1: the published inventory of `libXV` (Z1) -/

/-- Every root of the value library. -/
def ValRoot.all : List ValRoot := [.valueGuard, .outsideImage]

theorem ValRoot.mem_all (r : ValRoot) : r ∈ ValRoot.all := by cases r <;> decide

open Cleap.Bridge.NegTable (RuleRow) in
/-- A row of the value library: exact at every input (`valRootChecker` decides each root). -/
def rowV (r : ValRoot) (ctor : Lean.Name) (demand evidence : String) : RuleRow ValRoot :=
  { root := r, ctor, applies := "the output, for one requested value", printed := r.label, demand,
    evidence, exact := Cleap.Bridge.AbsCases.ExactKind.always.text }

open Cleap.Bridge.NegTable (RuleRow) in
/-- **The value rules, by root** (Z1). -/
def rowsVal : ValRoot → List (RuleRow ValRoot)
  | .valueGuard => [rowV .valueGuard ``ValCert.valueGuard
      "the requested value is excluded by a guard on the output (`valGuard`)"
      "leaf: the guard on the output rejects this value; other values may be results"]
  | .outsideImage => [rowV .outsideImage ``ValCert.outsideImage
      "`let y := free; guards; R` where the image reader finds that no value of `y` gives the requested value (`pre?`: a successor at zero, or a constant or public variable other than the value)"
      "leaf: the value is outside the image of the result, so it is not an output"]

open Cleap.Bridge.NegTable (RuleRow) in
open Cleap.Bridge.AbsCases (RootX rowsX) in
/-- **The inventory of the library behind `#logic_neg_table`** (Z1): the extended library's rows in
the order of its roots, then the value rules'. -/
def inventoryXV : List (RuleRow libXV.Root) :=
  RootX.all.flatMap (fun r => (rowsX r).map (RuleRow.map Sum.inl)) ++
    ValRoot.all.flatMap (fun r => (rowsVal r).map (RuleRow.map Sum.inr))

/-- The worked case of a disabled root beneath an enabled one (Z1), checked by `A4Tests.u2_cases`. -/
def inventoryWorkedCase : String :=
  "A disabled root beneath an enabled one (A4Tests, u2_cases): the query cs is `let x := free; " ++
  "let y := free; match y with | zero => atom!(1 ≤ x) &> x | succ w => atom!(w ≤ x) &> failed` " ++
  "and its table enables guardAtom, letFree, letCases and valueGuard. At x = 0 the absence " ++
  "request is certified by letCases(zero: caseZero(guardAtom), succ: caseSucc(guardBody(fail))). " ++
  "Its root letCases is enabled; caseZero, caseSucc, guardBody and fail are not, and appear below " ++
  "it. A table selects the root of the certificate; subproofs come from the fixed library, and the " ++
  "reply names the library rules used below the root that the table does not enable."

open Cleap.Bridge.NegTable (RootSearch) in
/-- **The search by root of `libXV`** (T3): the extended library's search, then the value guard's,
as the second summand. -/
def rsXV (P : Cleap.Bridge.AbsCases.Proposer) (hints : List Cleap.Bridge.AbsCases.CertX := [])
    (two : Option (PLift (Cleap.Bridge.AbsCases.SupportTwo P)) := none) :
    RootSearch libXV :=
  (Cleap.Bridge.AbsCases.rsX P hints two).sum valRootChecker.toSearch

/-- **The checker of `#logic_neg_table`** (step A4, T5): the sum's search by root, with the proposer
of pairs; exact at an input where every enabled root's search is (the value guard always; the
extended library at `exactAtX`: since step A5, `freeN` where every peeled body has at most two
leading atoms, by the support-two lemma). -/
def libXVChecker : TableChecker libXV :=
  { TableChecker.ofRootSearch (rsXV Cleap.Bridge.AbsCases.pairProposer [] Cleap.Bridge.AbsCases.pairTwo) with
    name := "libXVChecker" }

/-- **T4: no hiding.** The absence search of the command's checker never returns a certificate of
the value library: a success about one value never answers a request about existence. -/
theorem libXVChecker_absent_inl {Γ : Cleap.Source.Ctx} {a : Ty}
    {tbl : Cleap.Bridge.NegTable.Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {c : libXV.Cert}
    (h : libXVChecker.absent tbl ρ e = some c) : ∃ c₁, c = .inl c₁ := by
  have hs := (libXVChecker.absent_sound h).2.1
  cases c with
  | inl c₁ => exact ⟨c₁, rfl⟩
  | inr c₂ => exact absurd hs (libVal_scope (libVal.root c₂))

/-- **T3, the specialisation**: on a root of the extended library, the command's value-facing search
is its absence search: the value is not read. -/
theorem rsXV_find_inl {Γ : Cleap.Source.Ctx} {a : Ty} (P : Cleap.Bridge.AbsCases.Proposer)
    (r : Cleap.Bridge.AbsCases.RootX) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (rsXV P).find (.inl r) ρ e v = (rsXV P).abs (.inl r) ρ e := rfl

open Cleap.Bridge.NegTable (NegQuery Table) in
open Cleap.Bridge.NEG4Absence (AbsName AbsRuleN) in
/-- **C5 of step R2, over the command's library from step A4**: for a table of NEG4's leaf roots,
the table's evidence is R1's (`∃ n, n ∈ table ∧ AbsRuleN n …`). -/
theorem tableEv_inlLeavesX {Γ : Cleap.Source.Ctx} {a : Ty} (q : NegQuery Γ a) (ns : List AbsName)
    (tbl : Table libXV.Root)
    (htbl : tbl.names = ns.map (fun n => Sum.inl (AbsName.toRoot n).toX)) (ρ : KicsLean.Valuation)
    (v : Val a) :
    q.tableEv libXV tbl ρ v ↔ ∃ n, n ∈ ns ∧ AbsRuleN n (q.env 0 ρ) q.body := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [htbl] at hc
    obtain ⟨n, hn, hr⟩ := List.mem_map.mp hc
    cases c with
    | inl c =>
      have hr' : (AbsName.toRoot n).toX = Cleap.Bridge.AbsCases.CertX.root c := Sum.inl.inj hr
      have hcl : c = n.leaf.toX := by cases n <;> cases c <;> cases hr' <;> rfl
      subst hcl
      exact ⟨n, hn, (Cleap.Bridge.AbsCases.checkX_leaf_iff n).mp h⟩
    | inr c => cases hr
  · rintro ⟨n, hn, h⟩
    refine ⟨.inl n.leaf.toX, ?_, (Cleap.Bridge.AbsCases.checkX_leaf_iff n).mpr h⟩
    show Sum.inl (Cleap.Bridge.AbsCases.CertX.root n.leaf.toX) ∈ tbl.names
    rw [htbl]
    have : Cleap.Bridge.AbsCases.CertX.root n.leaf.toX = (AbsName.toRoot n).toX := by cases n <;> rfl
    rw [this]
    exact List.mem_map_of_mem (f := fun n => Sum.inl (AbsName.toRoot n).toX) hn

end Cleap.Bridge.ValRule
