import Cleap.Bridge.AbsCases
import Cleap.Bridge.NEG4Atom

/-!
# Cleap.Bridge.AbsCasesTests: the tests of step A2 (T1–T8, J1–J5, printed forms)

doc/TASK-A2.md. The rules are in `Cleap/Bridge/AbsCases.lean`. T8 (A1's tests, unchanged) is
`Cleap/Bridge/AbsTests.lean`, which builds unchanged.

In the source syntax an atom is `Σ c · v + k rel 0`. Under one private binding the context is
`y` (here), then the public input `x`; under two it is `z` (here), `y`, then `x`.
-/

open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms Cert AbsRuleA absCert? srcLin jointEmpty_complete)
open Cleap.Bridge.AbsCases

namespace Cleap.Bridge.AbsCasesTests

/-- Under one private binding: `y`, then the input `x`. -/
abbrev Γy : Ctx := [.nat, .nat]

/-- Under two private bindings: `z`, `y`, then the input `x`. -/
abbrev Γyz : Ctx := [.nat, .nat, .nat]

/-- An unbounded generator. -/
def gen {Γ : Ctx} : Tm Γ .nat := .free

/-- `y ≤ 3`, written `y - 3 ≤ 0`. -/
def leY3 : Tm Γy .bit := .atom .le [(1, .here)] (-3)

/-! ## T1: a case split on the unknown, both branches failing (A2.1, J1, J2) -/

/-- `let y := free; match y with | 0 => failed | n + 1 => failed`. -/
def caseBody : Tm Γy .nat := .caseNat (.var .here) .failed .failed

def t1 : Tm [.nat] .nat := .let_ .free caseBody

/-- **T1**, the checker at **every** input: the case split, with `caseZero` at zero and `caseSucc`
at every successor. A1's checker finds nothing. -/
theorem t1_checker (ρ : Env [.nat]) :
    absCertX? ρ t1 = some (.letCases (.caseZero .fail) (.caseSucc .fail)) ∧
    absCert? ρ t1 = none :=
  ⟨rfl, rfl⟩

/-- **T1**, the exclusion at every input. -/
theorem t1_excl (ρ : Env [.nat]) : Excl ρ t1 := absCertX?_excl (t1_checker ρ).1

/-- At `y = ⊥` no rule applies to the match (neither branch is selected, and it has no leading
atom): every case of the relation is refuted by inversion. -/
theorem caseBody_bot (ρ : Env [.nat]) (c : CertX) : ¬ AbsRuleX c (.cons .bot ρ) caseBody := by
  intro h
  cases h with
  | guardJoint h => exact h (fun _ hm => nomatch hm)
  | caseZero hx => cases hx
  | caseSucc hx => cases hx
  | @freeN _ _ _ n _ _ ls hp hr =>
    cases n with
    | zero => cases hp; exact Bool.false_ne_true ((refutesN_nil (n := 0) (ρ := .cons .bot ρ) ls).symm.trans hr)
    | succ n => exact nomatch (peel_succ_none rfl n).symm.trans hp
  | @parity _ _ _ n _ _ _ _ hp hr =>
    cases n with
    | zero => cases hp; cases hr
    | succ n => exact nomatch (peel_succ_none rfl n).symm.trans hp

/-- **T1, no uniform certificate**: no single certificate holds for every value of `y`, in A1's
relation (`letFree`) or in the extended one. The value `⊥` already refutes every one; so the case
split is needed, and its proof covers `⊥` by monotonicity. -/
theorem t1_no_uniform (ρ : Env [.nat]) :
    (¬ ∃ c, ∀ u, AbsRuleX c (.cons u ρ) caseBody) ∧ (¬ ∃ c, AbsRuleA (.letFree c) ρ t1) :=
  ⟨fun ⟨c, h⟩ => caseBody_bot ρ c (h .bot),
    fun ⟨c, h⟩ => by
      cases h with
      | letFree h => exact caseBody_bot ρ c.toX (h .bot).toX⟩

/-- **J2 in use**: the uniform certificate of A1's C3 query becomes a case split with it twice. -/
theorem j2_example (ρ : Env [.nat]) :
    AbsRuleX (.letCases .guardJoint .guardJoint) ρ
      (.let_ .free (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) gen))) :=
  letCases_of_letFree (Cleap.Bridge.AbsRules.absCert?_sound (c := .letFree .guardJoint) rfl)

/-! ## T2: one branch succeeding -/

/-- `let y := free; match y with | 0 => failed | n + 1 => 0`. -/
def t2 : Tm [.nat] .nat := .let_ .free (.caseNat (.var .here) .failed .nzero)

/-- **T2.** Not absent: the checker finds nothing (no certificate found), and the result `0` is
exhibited (at `y = 1`), so no certificate of any rule exists. -/
theorem t2_not_absent (ρ : Env [.nat]) :
    absCertX? ρ t2 = none ∧ Derives ρ t2 (Val.ofNat 0) ∧ ¬ ∃ c, AbsRuleX c ρ t2 := by
  have hd : Derives ρ t2 (Val.ofNat 0) :=
    .let_ (u := .succ .nzero) .free
      (.caseSucc (u := .nzero) (.var (Cleap.Source.Le.refl _)) .nzero)
  exact ⟨rfl, hd, fun ⟨_, h⟩ => h.excl _ (Total.ofNat 0) hd⟩

/-! ## T3: two unknowns, a joint contradiction (A2.4, J5) -/

/-- `y < z`, written `y - z + 1 ≤ 0`. -/
def yLtZ : Tm Γyz .bit := .atom .le [(1, .there .here), (-1, .here)] 1

/-- `z ≤ y`, written `z - y ≤ 0`. -/
def zLeY : Tm Γyz .bit := .atom .le [(1, .here), (-1, .there .here)] 0

/-- `let y := free; let z := free; y < z &> z ≤ y &> gen`. -/
def t3 : Tm [.nat] .nat := .let_ .free (.let_ .free (.guard yLtZ (.guard zLeY gen)))

/-- **T3**, at every input: the refutation `1·(y - z + 1) + 1·(z - y) = 1 ≤ 0` is found and checked.
A1's checker (one unknown, intervals) finds nothing. -/
theorem t3_checker (ρ : Env [.nat]) :
    absCertX? ρ t3 = some (.freeN 2 [1, 1]) ∧ absCert? ρ t3 = none ∧ Excl ρ t3 :=
  ⟨rfl, rfl, absCertX?_excl (c := .freeN 2 [1, 1]) rfl⟩

/-- **T3, independent intervals find nothing**: each atom alone allows every value of `y` (choose
`z`), and every value `z ≥ 1` (choose `y`); so the interval of `y` is the whole domain, that of `z`
is `[1, ∞)`, and their meet is not empty. The contradiction is only in the joint store. -/
theorem t3_intervals (ρ : Env [.nat]) :
    (∀ n : Nat, (∃ m : Nat, Derives (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) yLtZ .one) ∧
      ∃ m : Nat, Derives (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) zLeY .one) ∧
    (∀ m : Nat, 1 ≤ m → (∃ n : Nat, Derives (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) yLtZ .one) ∧
      ∃ n : Nat, Derives (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) zLeY .one) := by
  have hnum := Cleap.Bridge.AbsRules.jointEmpty_complete.num_ofNat
  have hl : ∀ (n m : Nat) (c₁ c₂ : Int),
      linVal (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) [(c₁, .there .here), (c₂, .here)] =
        some (c₁ * n + (c₂ * m + 0)) := by
    intro n m c₁ c₂; simp only [linVal, Cleap.Source.Env.get, hnum]
  have hl' : ∀ (n m : Nat) (c₁ c₂ : Int),
      linVal (.cons (Val.ofNat m) (.cons (Val.ofNat n) ρ)) [(c₂, .here), (c₁, .there .here)] =
        some (c₂ * m + (c₁ * n + 0)) := by
    intro n m c₁ c₂; simp only [linVal, Cleap.Source.Env.get, hnum]
  refine ⟨fun n => ⟨⟨n + 1, ?_⟩, ⟨0, ?_⟩⟩, fun m hm => ⟨⟨m - 1, ?_⟩, ⟨m, ?_⟩⟩⟩
  · exact .atom (hl _ _ _ _) (by simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega)
  · exact .atom (hl' _ _ _ _) (by simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega)
  · exact .atom (hl _ _ _ _) (by simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega)
  · exact .atom (hl' _ _ _ _) (by simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega)

/-- `y ≤ z`, `z ≤ y`: satisfiable (`y = z`); no refutation is found, so no certificate (P7). -/
theorem t3_neighbour (ρ : Env [.nat]) :
    absCertX? ρ (.let_ .free (.let_ .free (.guard (.atom .le [(1, .there .here), (-1, .here)] 0)
      (.guard zLeY gen))) : Tm [.nat] .nat) = none :=
  rfl

/-- A refutation that uses the outer input: `y + z ≤ x` and `x + 1 ≤ y + z`, with multipliers
`1, 1`, certified at the inputs `0` and `4`. -/
theorem t3_outer :
    absCertX? (.cons (Val.ofNat 0) .nil) (.let_ .free (.let_ .free
      (.guard (.atom .le [(1, .there .here), (1, .here), (-1, .there (.there .here))] 0)
        (.guard (.atom .le [(-1, .there .here), (-1, .here), (1, .there (.there .here))] 1) gen)))
      : Tm [.nat] .nat) = some (.freeN 2 [1, 1]) ∧
    absCertX? (.cons (Val.ofNat 4) .nil) (.let_ .free (.let_ .free
      (.guard (.atom .le [(1, .there .here), (1, .here), (-1, .there (.there .here))] 0)
        (.guard (.atom .le [(-1, .there .here), (-1, .here), (1, .there (.there .here))] 1) gen)))
      : Tm [.nat] .nat) = some (.freeN 2 [1, 1]) :=
  ⟨rfl, rfl⟩

/-- A multiplier the relation doesn't allow is rejected by the check: `-1` on a `≤` atom. -/
theorem t3_bad_multiplier (ρ : Env [.nat]) :
    refutes ρ (leadAtoms (.guard yLtZ (.guard zLeY gen) : Tm Γyz .nat)) [-1, -1] = false ∧
    refutes ρ (leadAtoms (.guard yLtZ (.guard zLeY gen) : Tm Γyz .nat)) [1, 1] = true :=
  ⟨rfl, rfl⟩

/-! ## T4, T5: a satisfiable prefix (P7, P8) -/

/-- `let y := free; y ≤ 3 &> failed`. -/
def t4 : Tm [.nat] .nat := .let_ .free (.guard leY3 .failed)

/-- **T4.** Absent by the body's rule (a guard in front of `failed`), not by the atoms: the atoms'
meet is not empty, and `jointEmpty_complete`'s witness exists (P8), which is no evidence of a
result. -/
theorem t4_body (ρ : Env [.nat]) :
    absCertX? ρ t4 = some (.letFree (.guardBody .fail)) ∧
    (∃ n, ∀ c ∈ leadAtoms (.guard leY3 .failed : Tm Γy .nat), c.Holds (.cons (Val.ofNat n) ρ)) ∧
    Excl ρ t4 :=
  ⟨rfl, jointEmpty_complete (bs := [.le 3]) rfl rfl,
    absCertX?_excl (c := .letFree (.guardBody .fail)) rfl⟩

/-- `let y := free; y ≤ 3 &> y`. -/
def t5 : Tm [.nat] .nat := .let_ .free (.guard leY3 (.var .here))

/-- **T5.** A body the rules don't cover: *no certificate found* (P7); the checker never says *not
absent*. (Here a result exists: `0`.) -/
theorem t5_unknown (ρ : Env [.nat]) : absCertX? ρ t5 = none ∧ Derives ρ t5 .nzero :=
  ⟨rfl, .let_ (u := .nzero) .free (.guard (.atom rfl rfl) (.var .nzero))⟩

/-! ## T6, T7: bounds; refusal against falsity (A2.5, P9) -/

/-- An atom over `y` and the input `x`. -/
def atomY (rel : Rel) (ts : List (Int × Var Γy .nat)) (k : Int) : Atom Γy := ⟨rel, ts, k⟩

/-- **T6.** The four cases: an empty interval (`y ≥ 3`, `y ≤ 1`: certified absent), a singleton at
zero (`y = 0`: its complement has one piece), a positive singleton (`y = 2`: two pieces), and
`2 · y = 3` (*false*). -/
theorem t6 (ρ : Env [.nat]) :
    absCertX? ρ (.let_ .free (.guard (.atom .le [(-1, .here)] 3) (.guard (.atom .le [(1, .here)] (-1)) gen))
      : Tm [.nat] .nat) = some ((.letFree .guardJoint)) ∧
    Lin.meetAll [.ge 3, .le 1] = .iv 3 1 ∧
    srcLinB ρ (atomY .eq [(1, .here)] 0) = .ok (.iv 0 0) ∧ (Lin.iv 0 0).compl = [.ge 1] ∧
    srcLinB ρ (atomY .eq [(1, .here)] (-2)) = .ok (.iv 2 2) ∧ (Lin.iv 2 2).compl = [.le 1, .ge 3] ∧
    srcLinB ρ (atomY .eq [(2, .here)] (-3)) = .ok .ff :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **T7.** Coefficients of `y` that cancel (`y - y + 1 ≤ 0`): refused (`constant`), not *false*,
though no total `y` satisfies it; the read of `y` may fail, and that is not a bound. An outer
operand that doesn't decode (`y + x ≤ 0` at `x = ⊥`): *false*. At run time an operand over a
foreign ID is refused, also when its coefficients cancel (`x + w - w ≤ 0`). -/
theorem t7 :
    srcLinB (.cons (Val.ofNat 2) .nil) (atomY .le [(1, .here), (-1, .here)] 1) = .error .constant ∧
    srcLinB (.cons .bot .nil) (atomY .le [(1, .here), (1, .there .here)] 0) = .ok .ff ∧
    Cleap.Bridge.NEG4Atom.toLin (.prog [0]) ⟨[(.prog [0], 1), (.prog [1], 1), (.prog [1], -1)], 0, .le⟩ =
      .error (.otherId (.prog [1])) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [Cleap.Bridge.NEG4Atom.toLin, Cleap.Bridge.NEG4Atom.coeffSum]; rfl

/-- **P9, an atom independent of the unknown** (`x ≤ 2`, under `y`): decided at the input before the
meet, *false* at `x = 5` and *true* at `x = 1`, where A1's translation refuses it (`noRoot`). At
`x = 5` the private binding is certified absent; A1's checker finds nothing. -/
theorem t7_independent :
    srcLinB (.cons (Val.ofNat 5) .nil) (atomY .le [(1, .there .here)] (-2)) = .ok .ff ∧
    srcLinB (.cons (Val.ofNat 1) .nil) (atomY .le [(1, .there .here)] (-2)) = .ok (.ge 0) ∧
    srcLin (.cons (Val.ofNat 5) .nil) (atomY .le [(1, .there .here)] (-2)) = .error .noRoot ∧
    absCertX? (.cons (Val.ofNat 5) .nil)
      (.let_ (a := .nat) .free (.guard (.atom .le [(1, .there .here)] (-2)) gen) : Tm [.nat] .nat) =
      some (.letFree .guardJoint) ∧
    absCert? (.cons (Val.ofNat 5) .nil)
      (.let_ (a := .nat) .free (.guard (.atom .le [(1, .there .here)] (-2)) gen) : Tm [.nat] .nat) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## A2.2: projections through bindings (J3) -/

/-- One pair input `p`. -/
abbrev Γp : Ctx := [.pair .nat .nat]

/-- The input `p = (2, 7)`. -/
def ρp : Env Γp := .cons (.pair (Val.ofNat 2) (Val.ofNat 7)) .nil

/-- `let a := p.2; let b := p.1; a ≤ b`, written `a - b ≤ 0`: false at `(2, 7)`. -/
def projLe : Tm Γp .bit :=
  .let_ (.snd (.var .here)) (.let_ (.fst (.var (.there .here)))
    (.atom .le [(1, .there .here), (-1, .here)] 0))

/-- `let a := p.2; let b := p.1; b ≤ a`: true at `(2, 7)`. -/
def projGe : Tm Γp .bit :=
  .let_ (.snd (.var .here)) (.let_ (.fst (.var (.there .here)))
    (.atom .le [(-1, .there .here), (1, .here)] 0))

/-- `let c := p.1; c ≤ 5`: true at `(2, 7)`. -/
def projFst5 : Tm Γp .bit := .let_ (.fst (.var .here)) (.atom .le [(1, .here)] (-5))

/-- **A2.2.** Two projections through two bindings, the second reading a pair bound outside the
first: certified at the head; behind a satisfied guard, at depth (`guardBody`). The neighbour with
the true atom: no certificate, and the result exhibited. Neither NEG4's head rule nor A1's checker
sees the two-binding chain. -/
theorem proj_tests :
    absCertX? ρp (.guard projLe gen) = some .guardProj ∧
    absCert? ρp (.guard projLe gen) = none ∧
    absCertX? ρp (.guard projFst5 (.guard projLe gen)) = some (.guardBody .guardProj) ∧
    absCertX? ρp (.guard projGe .nzero) = none ∧
    Derives ρp (.guard projGe .nzero) .nzero := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  refine .guard (.let_ (u := Val.ofNat 7) (.snd (.var (.pair .bot (Cleap.Source.Le.refl _))))
    (.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Cleap.Source.Le.refl _) .bot))) (.atom rfl rfl))) .nzero

/-- **J3**, NEG4's rule as an instance, here at `(2, 7)` with `p.1 ≥ 3` (`-c + 3 ≤ 0`), false. -/
theorem j3_example :
    AbsRuleX .guardProj ρp (.guard (.let_ (.fst (.var .here)) (.atom .le [(-1, .here)] 3)) gen) :=
  guardProj_of_guardProjAtom (fun s hs => by cases hs; rfl)

/-! ## A2.3: choice (J4) -/

/-- **J4** under a private binding, by cases: `let y := free; (match y with | 0 => failed |
n + 1 => failed) ? (y ≤ 3 &> failed)`. The first alternative needs the split; the case split
distributes over the choice, one subtree per alternative on each side. -/
theorem choice_cases (ρ : Env [.nat]) :
    absCertX? ρ (.let_ .free (.choice caseBody (.guard leY3 .failed))) =
      some (.letCases (.choice (.caseZero .fail) (.guardBody .fail))
        (.choice (.caseSucc .fail) (.guardBody .fail))) :=
  rfl

/-- **J4** under a private binding, uniformly: a joint contradiction or failure, each alternative
with its own subtree for every value. A1's checker finds nothing (its bounds look only at a leading
guard chain). -/
theorem choice_uniform (ρ : Env [.nat]) :
    absCertX? ρ (.let_ .free (.choice (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) gen))
      .failed) : Tm [.nat] .nat) = some (.letFree (.choice .guardJoint .fail)) ∧
    absCert? ρ (.let_ .free (.choice (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) gen))
      .failed) : Tm [.nat] .nat) = none :=
  ⟨rfl, rfl⟩

/-- **J4** at the head, with a case split inside: `t1 ? failed`. -/
theorem choice_head (ρ : Env [.nat]) :
    absCertX? ρ (.choice t1 .failed) =
      some (.choice (.letCases (.caseZero .fail) (.caseSucc .fail)) .fail) :=
  rfl

/-! ## J1: invariance under public agreement -/

theorem j1_invariant (p : List Nat) :
    (Cleap.Bridge.Graph.iface p).Invariant
      (fun ρ => AbsRuleX (.letCases (.caseZero .fail) (.caseSucc .fail))
        (Cleap.Bridge.NEG4Absence.envAt p ρ) t1) :=
  letCases_invariant _ _ t1 p

/-! ## Printed forms (acceptance 2) -/

/--
info: ["fail", "choice(fail, guardJoint)", "guardBody(fail)", "guardProj", "letFree(guardJoint)",
  "letCases(zero: caseZero(fail), succ: caseSucc(fail))", "caseZero(fail)", "caseSucc(fail)", "pairFst(fail)",
  "pairSnd(fail)", "free2(multipliers [1, 1])", "letFree(letFree(guardJoint))"]
-/
#guard_msgs in
#eval [CertX.fail, .choice .fail .guardJoint, .guardBody .fail, .guardProj,
  .letFree .guardJoint, .letCases (.caseZero .fail) (.caseSucc .fail),
  .caseZero .fail, .caseSucc .fail, .pairFst .fail, .pairSnd .fail,
  .freeN 2 [1, 1], (Cert.letFree (.letFree .guardJoint)).toX].map CertX.text

/-! ## Axioms (acceptance 1: no classical axiom) -/

/-- info: 'Cleap.Bridge.AbsCases.AbsRuleX.excl' depends on axioms: [propext] -/
#guard_msgs in #print axioms AbsRuleX.excl
/-- info: 'Cleap.Bridge.AbsCases.absCertX?_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms absCertX?_sound
/-- info: 'Cleap.Bridge.AbsCases.letCases_excl' depends on axioms: [propext] -/
#guard_msgs in #print axioms letCases_excl
/-- info: 'Cleap.Bridge.AbsCases.refutes_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms refutes_sound
/-- info: 'Cleap.Bridge.AbsCases.guardProj_excl' depends on axioms: [propext] -/
#guard_msgs in #print axioms guardProj_excl
/-- info: 'Cleap.Bridge.AbsCases.letCases_of_letFree' does not depend on any axioms -/
#guard_msgs in #print axioms letCases_of_letFree
/-- info: 'Cleap.Bridge.AbsCases.jointEmptyB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms jointEmptyB_sound
/-- info: 'Cleap.Bridge.AbsCasesTests.t1_no_uniform' does not depend on any axioms -/
#guard_msgs in #print axioms t1_no_uniform
/-- info: 'Cleap.Bridge.AbsCasesTests.t3_checker' depends on axioms: [propext] -/
#guard_msgs in #print axioms t3_checker

end Cleap.Bridge.AbsCasesTests
