import Cleap.Bridge.GraphPair
import Cleap.Bridge.NEG4Absence

/-!
# Cleap.Bridge.NegReply: absence over an environment query, and the reply to a negative request (step G4.4, G4.5)

doc/TASK-G4.md M7, M9, C6, C7; Fable's ruling on G4 (4a, 4d).

* **Absence over an environment** (`absSpecE`, M7): NEG4's absence specification (`absSpec`) is
  stated for a number input read through `envAt`. Here the same construction over an environment
  query (`envQuery`, step G4.1): the source graph's specification (`srcSpecE`), its declared negative
  evidence the rule at the environment of the public assignment (`absNegE`), its run of the declared
  evidence (`absRunE`), sound and covering the rule. A passing checker (`absRule?`) at an input of
  the domain gives absence there (`absent_of_rule`), and the rule's name is returned with it.
* **The reply to a negative request** (`NegReply`, M9): three outcomes told apart by type. An
  *excluded* observation carries a direct refutation of the graph (NEG3's graph validity); a
  *certified* negative answer carries a named rule (`RuleSet`) and the proof of that rule
  (NEG4's evidence validity); an *unanswered* request carries why: no rule applies (with the proof),
  or no certificate was found (since step R1; the cut reason of step G4 moved beside the reply). An excluded observation is not a certified answer
  (`NegReply.no_certified`; the tests show one without the other).

Not about any query; `Cleap/Bridge/G4Query.lean` instantiates it at the public pair.
-/

namespace Cleap.Bridge.NegReply

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Total)
open Cleap.Bridge.Graph (EnvReads envQuery)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName absRule? absRule?_sound)

/-! ## Absence over an environment query (M7) -/

section Absence

variable {Γ : Ctx} {a : Ty} (A : Valuation → Prop) (X : Interface)
  (env : Nat → Valuation → Env Γ) (hX : EnvReads X env) (body : Tm Γ a)

/-- The specification of the source graph of an environment query: its rules complete on the total
values (NEG3's `Spec.ofComplete`). -/
def srcSpecE : Spec (Val a) :=
  Spec.ofComplete A (envQuery X env hX body) Total

/-- The rule at the environment of the public assignment: the declared negative evidence of
absence. -/
def absNegE (ρ : Valuation) : Prop :=
  AbsRule (env 0 ρ) body

omit A in
include hX in
theorem absNegE_invariant : X.Invariant (absNegE env body) :=
  fun σ τ hag h => show AbsRule (env 0 τ) body from hX 0 0 σ τ hag ▸ h

/-- The rule excludes every observation of the source graph at `ρ` (`AbsRule.excl`). -/
theorem absNegE_excl (ρ : Valuation) (h : absNegE env body ρ) :
    ¬ ∃ v, (srcSpecE A X env hX body).obs v ∧ (srcSpecE A X env hX body).graph ρ v :=
  fun ⟨_, hv, _, hd⟩ => h.excl hv hd

/-- **The absence specification** of an environment query: `Spec.noResult` of its source graph's
specification, whose only declared negative evidence is the rule. -/
def absSpecE : Spec Unit :=
  (srcSpecE A X env hX body).noResult (absNegE env body) (absNegE_invariant X env hX body)
    (absNegE_excl A X env hX body)

/-- **The absence request's run**: the rule itself, as the one residual. -/
def absRunE : Run (absSpecE A X env hX body) false :=
  Run.ofEvidence _ trivial

theorem absRunE_sound : NegSound (absRunE A X env hX body) :=
  negSound_ofEvidence _ _

theorem absRunE_covers : NegCoversRules (absRunE A X env hX body) :=
  coversRules_ofEvidence _ _

variable {A X env hX body} in
/-- **Absence from a named rule** (M7, C6): where the checker names a rule at the environment of a
public assignment, the absence request answers there, and every observation of the source graph
is excluded. -/
theorem absent_of_rule {ρ : Valuation} {n : AbsName} (hρ : Public A X ρ)
    (h : absRule? (env 0 ρ) body = some n) :
    (absRunE A X env hX body).rel () ρ ∧ Absent (srcSpecE A X env hX body) ρ := by
  have hr : (absRunE A X env hX body).rel () ρ :=
    absRunE_covers A X env hX body () trivial ρ hρ (absRule?_sound h)
  exact ⟨hr, absent_of_answer (absRunE_sound A X env hX body) hr⟩

end Absence

/-! ## The reply to a negative request (M9) -/

/-- **A named rule set** of a specification: rule names, what each rule establishes, and that each
establishes the declared negative evidence. A certified reply names a rule and proves *that* rule
(Codex review of PR 221). -/
structure RuleSet {γ : Type} (S : Spec γ) where
  /-- The rule names. -/
  R : Type
  /-- What the rule `r` establishes at `ρ` about `v`. -/
  holds : R → Valuation → γ → Prop
  /-- Each rule establishes the declared negative evidence. -/
  sound : ∀ r ρ v, holds r ρ v → S.negEv ρ v
  /-- **Each rule reads only the interface** (step R1, P2 of doc/TASK-R1.md): where the list of
  rules that apply is part of a reply, each rule is invariant, not only their disjunction. -/
  invariant : ∀ r v, S.iface.Invariant (holds r · v)

/-- **Why a negative request is unanswered** (since step R1, P7 of doc/TASK-R1.md), each reason
with what makes it true:

* `noRule`: no rule of the set holds here (a complete check of the table at this input, or a direct
  proof). Weaker than refutation completeness, and named differently.
* `noCertificate`: the checker returned nothing. It says nothing about the rules.

Step G4's `cut` reason is gone: in R1 an outcome comes from the checker at the input, never from the
search, so a cut is reported beside the outcome (`Cleap.Bridge.NegTable.Answer`), not as its
reason. It returns, with its membership in the run's report, with a negative search. -/
inductive Unanswered {γ : Type} {S : Spec γ} (rs : RuleSet S) (ρ : Valuation) (v : γ) : Type where
  | noRule (h : ∀ r, ¬ rs.holds r ρ v)
  | noCertificate

/-- **The reply to a negative request** about the observation `v` at the public assignment `ρ`
(M9), against the named rules `rs`. Three outcomes, told apart by type:

* `excluded`: a direct refutation of the graph (graph validity, NEG3). It says nothing about the
  declared rules.
* `certified`: a rule, with the proof of that rule (so of the declared negative evidence: evidence
  validity, NEG4).
* `unanswered`: no answer, and why (no rule holds, with the proof; or no certificate found).

The constructors carry their proofs, so a reply cannot claim more than it holds, and a certified
reply cannot name a rule that does not apply. -/
inductive NegReply {γ : Type} (S : Spec γ) (rs : RuleSet S) (ρ : Valuation) (v : γ) : Type where
  | excluded (hv : S.obs v) (h : ¬ S.graph ρ v)
  | certified (rule : rs.R) (hv : S.obs v) (h : rs.holds rule ρ v)
  | unanswered (why : Unanswered rs ρ v)

namespace NegReply

variable {γ : Type} {S : Spec γ} {rs : RuleSet S} {ρ : Valuation} {v : γ}

/-- The outcome of a reply, forgetting its proof: which of the three it is. -/
inductive Kind where
  | excluded
  | certified
  | unanswered
  deriving DecidableEq, Repr

/-- The kind of a reply. -/
def kind : NegReply S rs ρ v → Kind
  | .excluded _ _ => .excluded
  | .certified _ _ _ => .certified
  | .unanswered _ => .unanswered

/-- An answered reply, excluded or certified, refutes the graph; a certified one through its rule
(`negEv_excl`). The converse fails for an open rule set (C7): an excluded observation need not be
certified. -/
theorem refutes : (d : NegReply S rs ρ v) → d.kind ≠ .unanswered → ¬ S.graph ρ v
  | .excluded _ h, _ => h
  | .certified r hv h, _ => S.negEv_excl ρ v hv (rs.sound r ρ v h)
  | .unanswered _, h => absurd rfl h

/-- A certified reply is impossible where no declared rule holds. -/
theorem no_certified (hno : ¬ S.negEv ρ v) : ∀ (d : NegReply S rs ρ v), d.kind ≠ .certified
  | .excluded _ _, h => nomatch h
  | .certified r _ hn, _ => hno (rs.sound r ρ v hn)
  | .unanswered _, h => nomatch h

end NegReply

end Cleap.Bridge.NegReply
