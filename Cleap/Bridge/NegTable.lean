import Cleap.Bridge.NegReply

/-!
# Cleap.Bridge.NegTable: a declared rule table, and the reply computed from a request and one run (step R1)

doc/TASK-R1.md R1.1–R1.5; Fable's ruling 1 on R1 (`/mnt/project-files/r1/fable-ruling.md`, items
1–4). The generic layer of the negative request: nothing here is about one query. The command
`#logic_neg_table` (`Cleap/Bridge/NegTableGen.lean`) instantiates it at a query; the client
(`Cleap/Bridge/R1Client.lean`) asks for replies.

* **Named checker** (R1.1, P1): a checker with its *indexed* soundness (`AbsRuleN n ρ e` for the name
  `n` it returns), and an exactness flag with its proof (A4: completeness stated as exactness). The
  library's checker `absRule?` is exact (`libChecker`). A checker with its labels exchanged has no
  `sound` field (T1).
* **Declared table** (R1.2, P3): a duplicate-free list of rule names (`Table`). The specification's
  declared negative evidence is derived from it (`NegQuery.spec`: some rule of the table holds at
  the input); its named rules (`NegQuery.rules`, rule names `{n // n ∈ table}`) are each invariant
  (A2, P2, one uniform lemma `absRuleN_invariant`); its run is `Run.ofNegEv` (negatively sound and
  covering its rules, P4).
* **Request, run report, answer** (R1.3, P5–P10): a request names an input, an observation and,
  optionally, a direct refutation of the graph there. A run report names one round (`slice`, `sch`,
  `j`) of the query's program; its cuts are a function of it (`RunReport.cuts`). An answer has the
  report's cuts (equal to them by its type, T2) and an outcome: either a reply at a valuation of the
  domain whose input is the request's, with what explains it (`Explains`), or `unattainable`.
  `reply` computes it; `Answer.certified_rel`, `Answer.excluded_noRule`, `reply_cuts` are A3.
* **Two reasons** (R1.4, P7, P8): `noRule` only from an exact checker that returned nothing;
  `noCertificate` only from an inexact one. With an inexact checker a supplied direct refutation
  is not returned (recorded as a proposal in the report).
-/

namespace Cleap.Bridge.NegTable

open KicsLean (Valuation TypingCtx Program ISchedule)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open KicsLean.Graph (CutEvent)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.Graph (EnvReads envGraph envGraph_invariant Dom roundCuts)
open Cleap.Bridge.PairEnvKit (Real)
open Cleap.Bridge.PairEnv (Binds)
open Cleap.Bridge.NEG4Absence (AbsName AbsRuleN AbsRuleN.unique absRule? absRule?_soundN absRule?_exact)
open Cleap.Bridge.NegReply (RuleSet NegReply Unanswered)

/-! ## Totality, decided -/

/-- Whether a value has no `⊥` anywhere. -/
def isTotal : {a : Ty} → Val a → Bool
  | _, .bot => false
  | _, .zero => true
  | _, .one => true
  | _, .pair v w => isTotal v && isTotal w
  | _, .nzero => true
  | _, .succ v => isTotal v

theorem isTotal_iff : {a : Ty} → (v : Val a) → isTotal v = true ↔ Total v
  | _, .bot => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _, .zero => ⟨fun _ => .zero, fun _ => rfl⟩
  | _, .one => ⟨fun _ => .one, fun _ => rfl⟩
  | _, .pair v w => by
    simp only [isTotal, Bool.and_eq_true, isTotal_iff v, isTotal_iff w]
    exact ⟨fun ⟨h₁, h₂⟩ => .pair h₁ h₂, fun h => by cases h with | pair h₁ h₂ => exact ⟨h₁, h₂⟩⟩
  | _, .nzero => ⟨fun _ => .nzero, fun _ => rfl⟩
  | _, .succ v => by
    simp only [isTotal, isTotal_iff v]
    exact ⟨fun h => .succ h, fun h => by cases h with | succ h => exact h⟩

instance decTotal {a : Ty} (v : Val a) : Decidable (Total v) :=
  decidable_of_iff _ (isTotal_iff v)

/-! ## R1.1: a named checker (P1, A1, A4) -/

/-- The user-visible label of a rule name. -/
def ruleLabel : AbsName → String
  | .guardAtom => "guardAtom"
  | .guardProjAtom => "guardProjAtom"

/-- **A named checker** (P1): the name it returns is the name of the rule that applies, by an
indexed proof; and, where it says so, it is exact (A4: whatever it returns, every rule that applies
is the one it names, so "nothing" means "no rule applies"). -/
structure NamedChecker where
  /-- The checker: a rule name, or nothing. -/
  check : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Option AbsName
  /-- **A1**: the name returned is the name of a rule that applies. -/
  sound : ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName},
    check ρ e = some n → AbsRuleN n ρ e
  /-- Whether the checker is exact. -/
  exact : Bool
  /-- **A4**: an exact checker names every rule that applies. -/
  exact_spec : exact = true → ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName},
    AbsRuleN n ρ e → check ρ e = some n

/-- **The library's checker**, exact. -/
def libChecker : NamedChecker where
  check := absRule?
  sound := absRule?_soundN
  exact := true
  exact_spec _ := absRule?_exact

/-- **A library sample of a rule**: an environment and a term where the rule applies. One per name;
the command's diagnostic evaluates a supplied checker on them to name both labels (T1). -/
structure Sample where
  Γ : Ctx
  a : Ty
  ρ : Env Γ
  e : Tm Γ a

/-- The library's sample of each rule. -/
def sample : AbsName → Sample
  | .guardAtom => ⟨[.nat], .nat, .cons (Val.ofNat 0) .nil,
      .guard (.atom .le [(Int.negSucc 0, .here)] 1) (.var .here)⟩
  | .guardProjAtom => ⟨[.pair .nat .nat], .pair .nat .nat, .cons (.pair (Val.ofNat 0) (Val.ofNat 7)) .nil,
      .guard (.let_ (.fst (.var .here)) (.atom .le [(Int.negSucc 0, .here)] 1)) (.var .here)⟩

/-- Each sample is a sample of its rule, under its name. -/
theorem sample_rule : ∀ n, AbsRuleN n (sample n).ρ (sample n).e
  | .guardAtom => absRule?_soundN rfl
  | .guardProjAtom => absRule?_soundN rfl

/-- **T1, in the logic**: a checker that returns a name other than the rule's on a sample has no
indexed soundness (so no `NamedChecker`), whatever its unindexed conclusion. -/
theorem not_sound_of_sample {check : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Option AbsName}
    {n m : AbsName} (hnm : n ≠ m) (h : check (sample n).ρ (sample n).e = some m) :
    ¬ ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {k : AbsName},
      check ρ e = some k → AbsRuleN k ρ e :=
  fun hs => hnm (AbsRuleN.unique (sample_rule n) (hs h))

/-- **A declared rule table** (P3): rule names of the library, without duplicates. -/
structure Table where
  names : List AbsName
  nodup : names.Nodup

/-- The checker restricted to a table: a name of the table, or nothing. -/
def NamedChecker.onTable (c : NamedChecker) (tbl : Table) {Γ : Ctx} {a : Ty} (ρ : Env Γ)
    (e : Tm Γ a) : Option {n // n ∈ tbl.names} :=
  match c.check ρ e with
  | some n => if h : n ∈ tbl.names then some ⟨n, h⟩ else none
  | none => none

namespace NamedChecker

variable {c : NamedChecker} {tbl : Table} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- The restricted checker is sound by name. -/
theorem onTable_sound {r : {n // n ∈ tbl.names}} (h : c.onTable tbl ρ e = some r) :
    AbsRuleN r.1 ρ e := by
  unfold onTable at h
  split at h
  · rename_i n hc
    split at h
    · cases h; exact c.sound hc
    · cases h
  · cases h

/-- **No rule of the table applies** where an exact checker, restricted to the table, returns
nothing (A4, for a table). -/
theorem onTable_noRule (hx : c.exact = true) (h : c.onTable tbl ρ e = none) :
    ∀ r : {n // n ∈ tbl.names}, ¬ AbsRuleN r.1 ρ e := by
  intro r hr
  have hc := c.exact_spec hx hr
  unfold onTable at h
  rw [hc] at h
  simp only [dif_pos r.2] at h
  cases h

end NamedChecker

/-! ## R1.2: the query, its table, the specification derived from it (P2, P3, P4, A2) -/

/-- **A query with one public binder of type `t`, as the negative request reads it**: the typing
context of its program, the interface, the environment of its body (read only off the interface),
the body, and the canonical realisation of its binder (from `#logic_pair_source`). -/
structure NegQuery (t a : Ty) where
  S : TypingCtx
  X : Interface
  env : Nat → Valuation → Env [t]
  envReads : EnvReads X env
  body : Tm [t] a
  real : Real (Binds.nil.snoc (.free : Tm [] t))
  real_typed : real.Typed S
  real_nodup : real.roots.Nodup
  env_real : ∀ σ, env 0 σ = real.env σ

namespace NegQuery

variable {t a : Ty} (q : NegQuery t a)

/-- The domain: admissible, canonical on the interface. -/
abbrev dom : Valuation → Prop := Dom q.S q.X

/-- **A2**: each named rule at the environment of a public assignment reads only the interface (one
lemma, uniform in the name). -/
theorem absRuleN_invariant (n : AbsName) : q.X.Invariant (fun ρ => AbsRuleN n (q.env 0 ρ) q.body) :=
  fun σ τ hag h => by
    show AbsRuleN n (q.env 0 τ) q.body
    rw [← q.envReads 0 0 σ τ hag]; exact h

/-- **The declared negative evidence of a table** (P3): some rule of the table holds at the input. -/
def tableEv (tbl : Table) (ρ : Valuation) (_ : Val a) : Prop :=
  ∃ n, n ∈ tbl.names ∧ AbsRuleN n (q.env 0 ρ) q.body

/-- **The specification derived from the table** (P3): the query's graph, observations the total
values, declared negative evidence `tableEv`. No hand `Spec`. -/
def spec (tbl : Table) : Spec (Val a) where
  dom := q.dom
  iface := q.X
  graph := envGraph q.env q.body
  invariant := envGraph_invariant q.envReads q.body
  obs := Total
  negEv := q.tableEv tbl
  negEv_invariant _ σ τ hag := fun ⟨n, hn, h⟩ => ⟨n, hn, q.absRuleN_invariant n σ τ hag h⟩
  negEv_excl _ _ hv := fun ⟨_, _, h⟩ hg => h.excl hv hg.2

/-- **The named rules of the table** (P1, P2): a name of the table holds where its indexed rule
does; each is invariant (A2). -/
def rules (tbl : Table) : RuleSet (q.spec tbl) where
  R := {n // n ∈ tbl.names}
  holds r ρ _ := AbsRuleN r.1 (q.env 0 ρ) q.body
  sound r _ _ h := ⟨r.1, r.2, h⟩
  invariant r _ := q.absRuleN_invariant r.1

/-- **The run of the table** (P4): its declared evidence, at every observation. -/
def run (tbl : Table) : Run (q.spec tbl) false :=
  Run.ofNegEv (q.spec tbl)

theorem run_negSound (tbl : Table) : NegSound (q.run tbl) :=
  negSound_ofNegEv _

theorem run_coversRules (tbl : Table) : NegCoversRules (q.run tbl) :=
  coversRules_ofNegEv _

/-! ### The canonical valuation at an input (P9) -/

/-- **The canonical valuation** whose public binder is `u`. -/
def canon (u : Val t) : Valuation :=
  Valuation.ofRoots (q.real.asg (.cons u .nil) (Cleap.Bridge.PairEnvKit.base q.S))

/-- The canonical valuation is in the domain. -/
theorem canon_dom (u : Val t) : q.dom (q.canon u) :=
  ⟨Cleap.Bridge.PairEnvKit.ok_ofRoots
      (q.real.asg_typed q.real_typed _ (Cleap.Bridge.PairEnvKit.rootsTyped_base q.S)),
    Cleap.Bridge.Graph.canonOn_ofRoots _ _⟩

/-- At a total input, the canonical valuation reads the input back. -/
theorem canon_env {u : Val t} (hu : Total u) : q.env 0 (q.canon u) = .cons u .nil := by
  have hle : Env.Le (.cons u .nil) (q.real.env (q.canon u)) :=
    q.real.le_env q.real_nodup (.cons u .nil) ⟨trivial, Derives.free⟩
      (Cleap.Bridge.PairEnvKit.base q.S) _ fun _ _ => rfl
  rw [q.env_real]
  revert hle
  generalize q.real.env (q.canon u) = E
  match E with
  | .cons w .nil => intro hle; rw [hu.le_eq (hle t .here)]; rfl

end NegQuery

/-! ## R1.3: request, run report, answer (P5–P10, A3) -/

/-- **A negative request** about the query's body: an input, an observation (total, by its type),
and optionally a direct refutation of the graph at the input, proved independently of the rules. -/
structure Request {t a : Ty} (body : Tm [t] a) where
  input : Val t
  v : Val a
  obs : Total v
  direct : Option (PLift (¬ Derives (.cons input .nil) body v)) := none

/-- A request whose observation's totality is decided (`isTotal`), so a client writes values only. -/
def Request.make {t a : Ty} {body : Tm [t] a} (input : Val t) (v : Val a)
    (h : isTotal v = true := by rfl)
    (direct : Option (PLift (¬ Derives (.cons input .nil) body v)) := none) : Request body :=
  ⟨input, v, (isTotal_iff v).mp h, direct⟩

/-- **The report of one run** (P6): one round of the program `P` in the typing context `S`, named
by its slice, schedule and index. Its cuts are a function of it, not stored. -/
structure RunReport {α : Type} (S : TypingCtx) (P : Program α) where
  slice : Nat
  sch : ISchedule
  j : Nat

section Report

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
  {S : TypingCtx} {P : Program α}

variable (β) in
/-- **The cuts of the reported round**: the events of that round (`roundCuts`). -/
def RunReport.cuts (rep : RunReport S P) : List CutEvent :=
  roundCuts rep.j (KicsLean.roundI (β := β) S rep.slice rep.sch P rep.j)

/-- Every reported cut is an event of the reported round's stage (P6, T2). -/
theorem RunReport.cuts_stage (rep : RunReport S P) {e : CutEvent} (h : e ∈ rep.cuts β) :
    e.stage = rep.j :=
  (Cleap.Bridge.Graph.roundCuts_spec h).1

end Report

section Answer

variable {t a : Ty} (c : NamedChecker) (q : NegQuery t a) (tbl : Table) (req : Request q.body)

/-- **What explains a reply** (A3, P7, P8), by its outcome: a certified reply carries its proof;
an excluded one is returned only where no rule of the table applies (so it is never "certified");
"no rule applies" only from an exact checker; "no certificate found" only from an inexact checker
that returned nothing at the request's input. -/
def Explains (ρ : Valuation) : NegReply (q.spec tbl) (q.rules tbl) ρ req.v → Prop
  | .certified _ _ _ => True
  | .excluded _ _ => ∀ r, ¬ (q.rules tbl).holds r ρ req.v
  | .unanswered (.noRule _) => c.exact = true
  | .unanswered .noCertificate => c.exact = false ∧ c.onTable tbl (.cons req.input .nil) q.body = none

/-- **The outcome of a request** (P9): a reply at a valuation of the domain whose input is the
request's, with what explains it; or `unattainable`, where the input is not total, so no total
observation of the public binder is it and no rule is offered there. -/
inductive Outcome : Type where
  | at (ρ : Valuation) (hρ : q.dom ρ) (hin : q.env 0 ρ = .cons req.input .nil)
      (r : NegReply (q.spec tbl) (q.rules tbl) ρ req.v) (hr : Explains c q tbl req ρ r)
  | unattainable (h : ¬ Total req.input)

/-- **The answer to a request from one run** (P5, P6): the run's cuts, equal to the report's by
type, beside the outcome. -/
structure Answer {α : Type} (β : Type) [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} (rep : RunReport q.S P) where
  cuts : List CutEvent
  cuts_eq : cuts = rep.cuts β
  outcome : Outcome c q tbl req

variable {c q tbl req} in
/-- **Every cut of an answer is an event of the reported round** (P6, T2), for any answer, however
built: its cuts are the report's by its type. -/
theorem Answer.cuts_stage {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} {rep : RunReport q.S P}
    (ans : Answer c q tbl req β rep) {e : CutEvent} (h : e ∈ ans.cuts) : e.stage = rep.j :=
  rep.cuts_stage (ans.cuts_eq ▸ h)

/-- **The reply at a valuation whose input is the request's** (P7, P8): certified where the
checker names a rule of the table; else, for an exact checker, the direct refutation if supplied
(labelled `excluded`), or "no rule applies"; for an inexact checker, "no certificate found". -/
def replyAt (ρ : Valuation) (hin : q.env 0 ρ = .cons req.input .nil) :
    (r : NegReply (q.spec tbl) (q.rules tbl) ρ req.v) ×' Explains c q tbl req ρ r :=
  match h : c.onTable tbl (.cons req.input .nil) q.body with
  | some n => ⟨.certified n req.obs (show AbsRuleN n.1 (q.env 0 ρ) q.body by
      rw [hin]; exact NamedChecker.onTable_sound h), trivial⟩
  | none =>
    if hx : c.exact = true then
      have hno : ∀ r, ¬ (q.rules tbl).holds r ρ req.v := fun r hr =>
        NamedChecker.onTable_noRule hx h r (by
          have hr' : AbsRuleN r.1 (q.env 0 ρ) q.body := hr
          rw [hin] at hr'; exact hr')
      match req.direct with
      | some d => ⟨.excluded req.obs (fun hg => d.down (by
          have hd : Derives (q.env 0 ρ) q.body req.v := hg.2
          rw [hin] at hd; exact hd)), hno⟩
      | none => ⟨.unanswered (.noRule hno), hx⟩
    else ⟨.unanswered .noCertificate, Bool.eq_false_iff.mpr hx, h⟩

/-- **The reply** to a request from one run (P5): the report's cuts; the outcome at the canonical
valuation of a total input, else `unattainable`. The outcome does not depend on the round: in R1 it
comes from the checker at the input, and the round supplies only the cuts. -/
def reply {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} (rep : RunReport q.S P) : Answer c q tbl req β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome :=
    if hu : Total req.input then
      let p := replyAt c q tbl req (q.canon req.input) (q.canon_env hu)
      .at (q.canon req.input) (q.canon_dom req.input) (q.canon_env hu) p.1 p.2
    else .unattainable hu

end Answer

/-! ## A3: what an answer establishes -/

section A3

variable {t a : Ty} {c : NamedChecker} {q : NegQuery t a} {tbl : Table} {req : Request q.body}
  {ρ : Valuation}

/-- **A certified outcome answers** (A3, P9, P10): the run of the table relates the observation to
the valuation, and the result is witnessed there (a valuation of the domain satisfying it). -/
theorem certified_rel (hρ : q.dom ρ) {n : {n // n ∈ tbl.names}}
    (h : (q.rules tbl).holds n ρ req.v) :
    (q.run tbl).rel req.v ρ ∧
      Nonempty (Witness (q.spec tbl) ⟨req.v, 0, fun σ => (q.spec tbl).negEv σ req.v, Option.none⟩) :=
  have hn : (q.spec tbl).negEv ρ req.v := (q.rules tbl).sound n ρ req.v h
  ⟨q.run_coversRules tbl req.v req.obs ρ (KicsLean.NegProjection.public_of_mem _ hρ) hn,
    ⟨⟨ρ, hρ, hn⟩⟩⟩

/-- **An excluded reply is a refutation of the request's graph, and no declared rule holds** (A3,
P8): never a certified answer. -/
theorem excluded_noRule {hv} {hg} (hex : Explains c q tbl req ρ (.excluded hv hg)) :
    ¬ (q.spec tbl).graph ρ req.v ∧ ¬ (q.spec tbl).negEv ρ req.v :=
  ⟨hg, fun ⟨n, hn, h⟩ => hex ⟨n, hn⟩ h⟩

/-- **"No rule applies" is true**, and comes from an exact checker (A3, P7). -/
theorem noRule_true {h} (hex : Explains c q tbl req ρ (.unanswered (.noRule h))) :
    c.exact = true ∧ ¬ (q.spec tbl).negEv ρ req.v :=
  ⟨hex, fun ⟨n, hn, hr⟩ => h ⟨n, hn⟩ hr⟩

/-- **"No certificate found" is true of this checker at this input**, and comes from an inexact
checker (A3, P7). -/
theorem noCertificate_true (hex : Explains c q tbl req ρ (.unanswered .noCertificate)) :
    c.exact = false ∧ c.onTable tbl (.cons req.input .nil) q.body = none :=
  hex

end A3

section A3reply

variable {t a : Ty} (c : NamedChecker) (q : NegQuery t a) (tbl : Table) (req : Request q.body)
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
  {P : Program α}

/-- **A3, the cuts**: the reply's cuts are the reported round's, each at its stage (T2). -/
theorem reply_cuts (rep : RunReport q.S P) :
    (reply c q tbl req rep).cuts = rep.cuts β ∧ ∀ e ∈ (reply c q tbl req rep).cuts, e.stage = rep.j :=
  ⟨rfl, fun _ h => rep.cuts_stage h⟩

/-- **The outcome does not depend on the round** (R1): two reports, one outcome. -/
theorem reply_outcome_round (rep rep' : RunReport q.S P) :
    (reply c q tbl req rep).outcome = (reply c q tbl req rep').outcome :=
  rfl

/-- **Unattainable exactly at an input that is not total** (P9). -/
theorem reply_unattainable_iff (rep : RunReport q.S P) :
    (∃ h, (reply c q tbl req rep).outcome = .unattainable h) ↔ ¬ Total req.input := by
  unfold reply
  by_cases hu : Total req.input <;> simp [hu]

end A3reply

/-! ## The status of an outcome, and its rendering (a function of the outcome, not stored) -/

/-- What a user reads of an outcome, without its proofs. -/
inductive Status where
  | certified (rule : AbsName)
  | excluded
  | noRule
  | noCertificate
  | unattainable
  deriving DecidableEq, Repr

section Status

variable {t a : Ty} {c : NamedChecker} {q : NegQuery t a} {tbl : Table} {req : Request q.body}

/-- The status of an outcome. -/
def Outcome.status : Outcome c q tbl req → Status
  | .at _ _ _ (.certified n _ _) _ => .certified n.1
  | .at _ _ _ (.excluded _ _) _ => .excluded
  | .at _ _ _ (.unanswered (.noRule _)) _ => .noRule
  | .at _ _ _ (.unanswered .noCertificate) _ => .noCertificate
  | .unattainable _ => .unattainable

/-- The text of a status. -/
def Status.render : Status → String
  | .certified n => s!"certified: no result, by the rule {ruleLabel n} (witnessed at the canonical valuation of the input)"
  | .excluded => "excluded: a direct refutation of the graph, proved independently; no rule of the table applies, so it is not a certified answer"
  | .noRule => "unanswered: no rule of the table applies (the checker is exact for the table)"
  | .noCertificate => "unanswered: no certificate found (the checker returned nothing; it is not exact, so this says nothing about the rules)"
  | .unattainable => "unattainable: the input is not total, so no observation of the public binder is it; nothing is offered"

/-- The text of a cut event. -/
def renderCut (e : CutEvent) : String :=
  let cause := match e.cause with
    | .fuel => "fuel"
    | .budget => "budget"
  s!"{cause} cut at stage {e.stage}"

/-- **What a user reads of an answer**: the outcome, and beside it the round's cuts. -/
def Answer.render {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} {rep : RunReport q.S P} (ans : Answer c q tbl req β rep) : String :=
  let cuts := if ans.cuts.isEmpty then "none" else ", ".intercalate (ans.cuts.map renderCut)
  s!"{ans.outcome.status.render}\ncuts of the round, beside the outcome: {cuts}"

end Status

end Cleap.Bridge.NegTable
