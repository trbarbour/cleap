import Cleap.Bridge.NegTable
import Cleap.Bridge.AbsCases

/-!
# Cleap.Bridge.ValRule: value exclusion by inversion (step R3.3)

doc/TASK-R3.md R3.3, Q7, A3; Fable's ruling 1 on R3 (P2). The first rule of scope *this value*
(`Scope.valueExcluded`): at `let y := free; guard c₁; …; guard cₙ; y`, a requested total output
`v` is excluded when some atom `cᵢ` is false with `v` for `y`.

**The inverse relation (Q7).** Substituting the output for the private variable is licensed only by
a lemma that the result **is** that variable: `resVar?` reads the result through the guard chain,
and `le_of_resVar` proves that any derived value is below the variable's value; at a total output
the two are equal (`Total.le_eq`), so every compatible environment binds `y` to `v`. A result that
is not a variable (`return 1`) gets no rule (T3): for `let y := free; guard (y = 0); 1` the value 1
is a result, though the guard fails with 1 for `y`.

Restricted to one private binder at the top whose result is the variable itself (`.var .here`);
nested binders and results that are not variables are open (the report).

* `valGuard`, `valGuard_excl` (A3): the decision and its exclusion theorem.
* `libVal`, `valRootChecker`: the rule as a library with one root `valueGuard` (scope *this value*)
  and its checker by root (no absence certificate: the scope is not *no result*).
* `libAV`, `libAVChecker`: step A1's library beside it (`RuleLib.sum`), the library of
  `#logic_neg_table`; its checker is `TableChecker.ofRoots`, so search, listing and absence search
  cohere (Q8) and list one tree per root (Q9).
-/

namespace Cleap.Bridge.ValRule

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Le)
open Cleap.Bridge.NEG4Absence (AbsRule atomFalse atomFalse_spec)
open Cleap.Bridge.NegTable (RuleLib RootChecker TableChecker Scope libA libRootChecker)

/-- The result variable of a term, read through its guards. -/
def resVar? {Δ : Ctx} {τ : Ty} : Tm Δ τ → Option (Var Δ τ)
  | .guard _ e => resVar? e
  | .var x => some x
  | _ => none

/-- Whether some atom of the guard chain is false in `σ`. -/
def chainFalse {Δ : Ctx} {τ : Ty} (σ : Env Δ) : Tm Δ τ → Bool
  | .guard (.atom rel ts k) e => atomFalse σ rel ts k || chainFalse σ e
  | .guard _ e => chainFalse σ e
  | _ => false

/-- Whether a variable is the innermost one. -/
def isHere {Δ : Ctx} {τ : Ty} : Var Δ τ → Bool
  | .here => true
  | .there _ => false

/-- **The inverse relation**: where the result is a variable, every derived value is below the
variable's value. -/
theorem le_of_resVar {Δ : Ctx} {τ : Ty} {σ : Env Δ} :
    ∀ {t : Tm Δ τ} {x : Var Δ τ} {v : Val τ}, resVar? t = some x → Derives σ t v → v ⊑ σ.get x := by
  intro t
  induction t with
  | guard c e _ ih =>
    intro x v hx hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
    · exact .bot
    · exact ih hx he
  | var y =>
    intro x v hx hd
    cases hx
    exact Derives.var_iff.mp hd
  | _ => intro x v hx; simp [resVar?] at hx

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

theorem get_isHere {Γ : Ctx} {b : Ty} {u : Val b} {ρ : Env Γ} :
    ∀ (x : Var (b :: Γ) b), isHere x = true → (Env.cons u ρ).get x = u
  | .here, _ => rfl
  | .there _, h => nomatch h

/-- **The value guard** (Q7): `let y := free; guards; y`, with an atom of the guards false at `y := v`. -/
def valGuard {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Val a → Bool
  | .let_ (a := b) .free t, v =>
    if h : b = a then
      match resVar? t with
      | some x => isHere (h ▸ x) && chainFalse (.cons (h ▸ v) ρ) t
      | none => false
    else false
  | _, _ => false

/-- **A3**: the value guard excludes its (total) value. -/
theorem valGuard_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : valGuard ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  intro hd
  unfold valGuard at h
  split at h
  · rename_i b t
    split at h
    · rename_i hb
      subst hb
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true] at h
        obtain ⟨u, -, hu⟩ := Derives.let_iff.mp hd
        have hle := le_of_resVar hx hu
        rw [get_isHere x h.1] at hle
        have := hv.le_eq hle
        subst this
        exact chainFalse_excl h.2 hv hu
      · cases h
    · cases h
  · cases h

/-- The one root of the value library. -/
inductive ValRoot where
  | valueGuard
  deriving DecidableEq, Repr

/-- The one certificate of the value library (the decision `valGuard` is its whole proof). -/
inductive ValCert where
  | valueGuard
  deriving DecidableEq, Repr

/-- **The value library** (scope *this value*). -/
def libVal : RuleLib where
  Root := ValRoot
  Cert := ValCert
  root _ := .valueGuard
  roots _ := [.valueGuard]
  label _ := "valueGuard"
  text _ := "valueGuard"
  scope _ := .valueExcluded
  Adm _ ρ e v := valGuard ρ e v = true
  excl h hv := valGuard_excl h hv
  noResult hs _ := nomatch hs

/-- Its checker by root: the decision; no absence certificate. -/
def valRootChecker : RootChecker libVal where
  find _ ρ e v := if valGuard ρ e v then some .valueGuard else none
  find_sound {_ _ _ ρ e v c} h := by
    by_cases hg : valGuard ρ e v = true
    · simp only [hg, if_true, Option.some.injEq] at h
      cases h; exact ⟨rfl, hg⟩
    · simp only [hg, Bool.false_eq_true, if_false, reduceCtorEq] at h
  find_complete {_ _ ρ e v c} h := by
    show (if valGuard ρ e v then some ValCert.valueGuard else none).isSome = true
    have h' : valGuard ρ e v = true := h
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

open Cleap.Bridge.NegTable (RootSearch) in
/-- **The search by root of `libXV`** (T3): the extended library's search, then the value guard's,
as the second summand. -/
def rsXV (P : Cleap.Bridge.AbsCases.Proposer) (hints : List Cleap.Bridge.AbsCases.CertX := []) :
    RootSearch libXV :=
  (Cleap.Bridge.AbsCases.rsX P hints).sum valRootChecker.toSearch

/-- **The checker of `#logic_neg_table`** (step A4, T5): the sum's search by root, with the proposer
of pairs; exact at an input where every enabled root's search is (the value guard always; the
extended library at `exactRootX`). -/
def libXVChecker : TableChecker libXV :=
  TableChecker.ofRootSearch (rsXV Cleap.Bridge.AbsCases.pairProposer)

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
