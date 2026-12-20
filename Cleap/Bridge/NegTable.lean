import Cleap.Bridge.NegReply
import Cleap.Bridge.Binder
import Cleap.Bridge.AbsSearch

/-!
# Cleap.Bridge.NegTable: a declared rule table, and the reply computed from a request and one run (steps R1, R2)

**Step R2** (doc/TASK-R2.md; Fable's ruling 1 on R2): the layer is parametric in a rule library
(`RuleLib`; step A1's is `libA`); a table names roots (B2, B3); the checker takes the table
(`TableChecker`, B1) with knowledge per table and input (B7); a reply keeps its conclusion, the
checker's knowledge and the checked trees apart (`Explained`, B7, B14); a certified reply is worded
from its scheme's scope (B9); `unattainable` carries "no valuation of the domain has this input"
where the binder has the converse decoding law (B10, B11). R1's `NamedChecker` and `onTable` stay,
superseded.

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

/-- **A declared rule table** (P3; step R2, B2): rule names without duplicates. Over `AbsName` it is
R1's table; over a rule library's roots (`RuleLib.Root`) it is R2's, which selects **roots** (B3). -/
structure Table (R : Type) where
  names : List R
  nodup : names.Nodup

/-- The checker restricted to a table: a name of the table, or nothing. **Superseded by step R2**
(`TableChecker`): it checks globally and then filters by name, so with only the right-component
rule enabled it returns nothing where a valid certificate exists (doc/TASK-R2.md, T1). Kept for
R1's statements; proposed for removal in a cleanup round. -/
def NamedChecker.onTable (c : NamedChecker) (tbl : Table AbsName) {Γ : Ctx} {a : Ty} (ρ : Env Γ)
    (e : Tm Γ a) : Option {n // n ∈ tbl.names} :=
  match c.check ρ e with
  | some n => if h : n ∈ tbl.names then some ⟨n, h⟩ else none
  | none => none

namespace NamedChecker

variable {c : NamedChecker} {tbl : Table AbsName} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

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

/-! ## R2.1, R2.3: a rule library, and a checker that knows its table (B1, B7, B9) -/

/-- **The scope of a rule scheme** (B9): what a certificate with this root proves about the request. -/
inductive Scope where
  /-- No total result at this input. -/
  | noResult
  /-- This value is excluded (other values may be results). -/
  | valueExcluded
  deriving DecidableEq, Repr

/-- **A library of absence rules** (Fable's ruling 1 on R2, item 0): rule schemes (roots), proof
trees (certificates) with their root, each scheme's scope, and the admissible certificates with
their exclusion. The generic layer is parametric in it; the command uses step A1's library
(`libA`). A second library is a second instance (step A2; B9's fixture). -/
structure RuleLib where
  Root : Type
  [decRoot : DecidableEq Root]
  Cert : Type
  root : Cert → Root
  /-- Every root used in a certificate, top first (B3's message). -/
  roots : Cert → List Root
  label : Root → String
  /-- A certificate as text: the printed explanation is a function of the checked tree (B14). -/
  text : Cert → String
  scope : Root → Scope
  /-- The admissible certificates (B3), about the value `v`. -/
  Adm : {Γ : Ctx} → {a : Ty} → Cert → Env Γ → Tm Γ a → Val a → Prop
  /-- Every admissible certificate excludes its value, when total. -/
  excl : ∀ {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    Adm c ρ e v → Total v → ¬ Derives ρ e v
  /-- A scheme of scope `noResult` excludes every total value (B9). -/
  noResult : ∀ {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    scope (root c) = .noResult → Adm c ρ e v → Cleap.Bridge.AbsRules.Excl ρ e

attribute [instance] RuleLib.decRoot

open Cleap.Bridge.AbsRules (Root Cert AdmA) in
/-- **Step A1's library** (B3): the roots of `AbsRuleA`, the admissible certificates `AdmA`, every
scheme of scope `noResult`. Subproofs come from this fixed library, whichever roots a table
enables. -/
def libA : RuleLib where
  Root := Root
  Cert := Cert
  root := Cert.root
  roots := Cert.roots
  label := Root.label
  text := Cert.text
  scope _ := .noResult
  Adm c ρ e _ := AdmA c ρ e
  excl h hv := h.excl _ hv
  noResult _ h := h.excl

instance : DecidableEq libA.Cert := inferInstanceAs (DecidableEq Cleap.Bridge.AbsRules.Cert)
instance : DecidableEq libA.Root := inferInstanceAs (DecidableEq Cleap.Bridge.AbsRules.Root)
instance : Repr libA.Cert := inferInstanceAs (Repr Cleap.Bridge.AbsRules.Cert)

/-- **A checker that knows its table** (B1, B7): it takes the table, and never computes one global
answer to filter. Its knowledge is per table and input (`exactAt`): where it is exact, "nothing"
means no admissible certificate has an enabled root. On request it lists every enabled root that
applies (B4), with one tree each; where `listExact`, a root is listed iff it applies. -/
structure TableChecker (L : RuleLib) where
  check : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert
  /-- **C1, soundness**: the certificate has an enabled root and is admissible. -/
  sound : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    {c : L.Cert}, check tbl ρ e v = some c → L.root c ∈ tbl.names ∧ L.Adm c ρ e v
  /-- Where the checker knows the table at the input (B7). -/
  exactAt : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Bool
  /-- **C1, an empty result excludes every enabled root**, where the checker is exact. -/
  exact_spec : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    exactAt tbl ρ e v = true → check tbl ρ e v = none →
      ∀ c, L.root c ∈ tbl.names → ¬ L.Adm c ρ e v
  /-- All names (B4): every enabled root that applies, one tree each. -/
  listAll : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → List L.Cert
  list_sound : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    {c : L.Cert}, c ∈ listAll tbl ρ e v → L.root c ∈ tbl.names ∧ L.Adm c ρ e v
  listExact : Bool
  /-- **C2, exactness per name**, where the listing is exact. -/
  list_exact : listExact = true → ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ}
    {e : Tm Γ a} {v : Val a} {r : L.Root},
      r ∈ (listAll tbl ρ e v).map L.root ↔ r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c ρ e v
  /-- **Coherence** (step R3, Q8): where the single search returns nothing, the listing is empty, so a
  listed certificate never stands beside "no certificate found". -/
  coherent : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    check tbl ρ e v = none → listAll tbl ρ e v = []
  /-- **The absence search** (step R3, Q3): value-free; only roots of scope `noResult`. -/
  absent : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Option L.Cert
  absent_sound : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    absent tbl ρ e = some c →
      L.root c ∈ tbl.names ∧ L.scope (L.root c) = .noResult ∧ ∀ v, L.Adm c ρ e v
  /-- Where the absence search knows the table at the input. -/
  absentExact : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Bool
  absent_exact : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a},
    absentExact tbl ρ e = true → absent tbl ρ e = none →
      ∀ c, L.root c ∈ tbl.names → L.scope (L.root c) = .noResult → ¬ ∀ v, L.Adm c ρ e v

/-- **The library's table checker** (B5, B4): the table search `searchT` (the roots in table order,
the first with an admissible certificate), exact at every input; all names by `listT`, exact. -/
def libTableChecker : TableChecker libA where
  check tbl ρ e _ := Cleap.Bridge.AbsRules.searchT tbl.names ρ e
  sound h := Cleap.Bridge.AbsRules.searchT_sound h
  exactAt _ _ _ _ := true
  exact_spec _ h := Cleap.Bridge.AbsRules.searchT_none h
  listAll tbl ρ e _ := Cleap.Bridge.AbsRules.listT tbl.names ρ e
  list_sound h := Cleap.Bridge.AbsRules.listT_sound h
  listExact := true
  list_exact _ := Cleap.Bridge.AbsRules.listT_iff
  coherent h := List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
    Cleap.Bridge.AbsRules.searchT_none h c (Cleap.Bridge.AbsRules.listT_sound hc).1
      (Cleap.Bridge.AbsRules.listT_sound hc).2
  absent tbl ρ e := Cleap.Bridge.AbsRules.searchT tbl.names ρ e
  absent_sound h := ⟨(Cleap.Bridge.AbsRules.searchT_sound h).1, rfl,
    fun _ => (Cleap.Bridge.AbsRules.searchT_sound h).2⟩
  absentExact _ _ _ := true
  absent_exact _ h c hc _ hall := Cleap.Bridge.AbsRules.searchT_none h c hc (hall .bot)

/-- A supplied checker from a single-answer function: its soundness, not exact, listing its one
answer (not exact). -/
def TableChecker.ofCheck {L : RuleLib}
    (f : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert)
    (h : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
      {c : L.Cert}, f tbl ρ e v = some c → L.root c ∈ tbl.names ∧ L.Adm c ρ e v) :
    TableChecker L where
  check := f
  sound := h
  exactAt _ _ _ _ := false
  exact_spec hx := absurd hx Bool.false_ne_true
  listAll tbl ρ e v := (f tbl ρ e v).toList
  list_sound hc := h (Option.mem_toList.mp hc)
  listExact := false
  list_exact hx := absurd hx Bool.false_ne_true
  coherent h := by simp only [h, Option.toList_none]
  absent _ _ _ := none
  absent_sound h := nomatch h
  absentExact _ _ _ := false
  absent_exact hx := absurd hx Bool.false_ne_true

/-- A supplied checker with a proof that it is exact at every input (its listing is its one answer,
not exact). -/
def TableChecker.ofExact {L : RuleLib}
    (f : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert)
    (h : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
      {c : L.Cert}, f tbl ρ e v = some c → L.root c ∈ tbl.names ∧ L.Adm c ρ e v)
    (hx : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
      f tbl ρ e v = none → ∀ c, L.root c ∈ tbl.names → ¬ L.Adm c ρ e v) :
    TableChecker L where
  check := f
  sound := h
  exactAt _ _ _ _ := true
  exact_spec _ := hx
  listAll tbl ρ e v := (f tbl ρ e v).toList
  list_sound hc := h (Option.mem_toList.mp hc)
  listExact := false
  list_exact hx := absurd hx Bool.false_ne_true
  coherent h := by simp only [h, Option.toList_none]
  absent _ _ _ := none
  absent_sound h := nomatch h
  absentExact _ _ _ := false
  absent_exact hx := absurd hx Bool.false_ne_true

/-! ## R1.2: the query, its table, the specification derived from it (P2, P3, P4, A2) -/

open Cleap.Bridge.Graph (Binder) in
/-- **A query with one public binder of type `t`, as the negative request reads it**: the typing
context of its program, the interface, the environment of its body (read only off the interface),
the body, the canonical realisation of its binder (from `#logic_pair_source`), and (step R2.4) the
binder whose decoder the environment reads, typed in the context, with B10's capability when the
binder has it. -/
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
  b : Binder t
  env_dec : ∀ σ, env 0 σ = .cons (b.dec σ) .nil
  typed : b.Typed S
  exhaustive : Option (PLift b.Exhaustive)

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

/-- **A2, for a library**: an admissible certificate at the environment of a public assignment reads
only the interface. -/
theorem adm_invariant (L : RuleLib) (c : L.Cert) (v : Val a) :
    q.X.Invariant (fun ρ => L.Adm c (q.env 0 ρ) q.body v) :=
  fun σ τ hag h => by
    show L.Adm c (q.env 0 τ) q.body v
    rw [← q.envReads 0 0 σ τ hag]; exact h

/-- **The declared negative evidence of a table** (P3; step R2): an admissible certificate with an
enabled root, at the input. -/
def tableEv (L : RuleLib) (tbl : Table L.Root) (ρ : Valuation) (v : Val a) : Prop :=
  ∃ c, L.root c ∈ tbl.names ∧ L.Adm c (q.env 0 ρ) q.body v

/-- **The specification derived from the table** (P3): the query's graph, observations the total
values, declared negative evidence `tableEv`. No hand `Spec`. -/
def spec (L : RuleLib) (tbl : Table L.Root) : Spec (Val a) where
  dom := q.dom
  iface := q.X
  graph := envGraph q.env q.body
  invariant := envGraph_invariant q.envReads q.body
  obs := Total
  negEv := q.tableEv L tbl
  negEv_invariant v σ τ hag := fun ⟨c, hn, h⟩ => ⟨c, hn, q.adm_invariant L c v σ τ hag h⟩
  negEv_excl _ _ hv := fun ⟨_, _, h⟩ hg => L.excl h hv hg.2

/-- **The named rules of the table** (P1, P2; step R2, B2): a root of the table holds where some
admissible certificate with that root does; each is invariant (A2). -/
def rules (L : RuleLib) (tbl : Table L.Root) : RuleSet (q.spec L tbl) where
  R := {r // r ∈ tbl.names}
  holds r ρ v := ∃ c, L.root c = r.1 ∧ L.Adm c (q.env 0 ρ) q.body v
  sound r _ _ := fun ⟨c, hc, h⟩ => ⟨c, hc ▸ r.2, h⟩
  invariant _ v := fun σ τ hag ⟨c, hc, h⟩ => ⟨c, hc, q.adm_invariant L c v σ τ hag h⟩

/-- **The run of the table** (P4): its declared evidence, at every observation. -/
def run (L : RuleLib) (tbl : Table L.Root) : Run (q.spec L tbl) false :=
  Run.ofNegEv (q.spec L tbl)

theorem run_negSound (L : RuleLib) (tbl : Table L.Root) : NegSound (q.run L tbl) :=
  negSound_ofNegEv _

theorem run_coversRules (L : RuleLib) (tbl : Table L.Root) : NegCoversRules (q.run L tbl) :=
  coversRules_ofNegEv _

/-- **C5, R1's evidence derived** (B14): for a table of NEG4's leaf roots, the evidence of step A1's
library is R1's (`∃ n, n ∈ table ∧ AbsRuleN n …`). -/
theorem tableEv_leaves (ns : List AbsName) (tbl : Table libA.Root)
    (htbl : tbl.names = ns.map AbsName.toRoot) (ρ : Valuation) (v : Val a) :
    q.tableEv libA tbl ρ v ↔ ∃ n, n ∈ ns ∧ AbsRuleN n (q.env 0 ρ) q.body := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [htbl] at hc
    obtain ⟨n, hn, hr⟩ := List.mem_map.mp hc
    have hcl := Cleap.Bridge.AbsRules.eq_leaf_of_root hr.symm
    subst hcl
    exact ⟨n, hn, Cleap.Bridge.AbsRules.absRuleN_iff_admA.mpr h⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨n.leaf, ?_, Cleap.Bridge.AbsRules.absRuleN_iff_admA.mp h⟩
    show Cleap.Bridge.AbsRules.Cert.root n.leaf ∈ tbl.names
    rw [htbl, Cleap.Bridge.AbsRules.leaf_root]
    exact List.mem_map_of_mem hn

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

/-! ### B10: the converse decoding law (C3) -/

/-- **B10, the domain form**: with the capability, every valuation of the domain decodes to a total
input. -/
theorem total_of_dom (ex : q.b.Exhaustive) {σ : Valuation} (hσ : q.dom σ) : Total (q.b.dec σ) :=
  ex.dec_total q.typed hσ.1

/-- **C3**: with the capability, an input is total exactly when some valuation of the domain
decodes to it. -/
theorem total_iff (ex : q.b.Exhaustive) (u : Val t) :
    Total u ↔ ∃ σ, q.dom σ ∧ q.b.dec σ = u := by
  constructor
  · intro hu
    refine ⟨q.canon u, q.canon_dom u, ?_⟩
    have h := (q.env_dec (q.canon u)).symm.trans (q.canon_env hu)
    injection h
  · rintro ⟨σ, hσ, rfl⟩
    exact q.total_of_dom ex hσ

/-- With the capability, no valuation of the domain has an input that is not total. -/
theorem noVal (ex : q.b.Exhaustive) {u : Val t} (hu : ¬ Total u) :
    ¬ ∃ σ, q.dom σ ∧ q.env 0 σ = .cons u .nil := fun ⟨σ, hσ, he⟩ => by
  rw [q.env_dec σ] at he
  cases he
  exact hu (q.total_of_dom ex hσ)

end NegQuery

/-! ## R1.3: request, run report, answer (P5–P10, A3) -/

/-- **A negative request** about the query's body: an input, an observation (total, by its type),
optionally a direct refutation of the graph at the input, proved independently of the rules, and
(step R2, B4) whether every enabled rule that applies is to be listed. -/
structure Request {t a : Ty} (body : Tm [t] a) where
  input : Val t
  v : Val a
  obs : Total v
  direct : Option (PLift (¬ Derives (.cons input .nil) body v)) := none
  listAll : Bool := false

/-- A request whose observation's totality is decided (`isTotal`), so a client writes values only. -/
def Request.make {t a : Ty} {body : Tm [t] a} (input : Val t) (v : Val a)
    (h : isTotal v = true := by rfl)
    (direct : Option (PLift (¬ Derives (.cons input .nil) body v)) := none)
    (listAll : Bool := false) : Request body :=
  ⟨input, v, (isTotal_iff v).mp h, direct, listAll⟩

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

/-- **What the checker knows** (B7): exact for this table at this input, or not supplied. "Not
supplied" says nothing about the rules; no message calls the checker incomplete on that ground. -/
inductive Knowledge where
  | exact
  | notSupplied
  deriving DecidableEq, Repr

section Answer

variable {t a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery t a) (tbl : Table L.Root)
  (req : Request q.body)

/-- **What explains a reply** (A3, P7, P8; step R2, B7, B8), by its conclusion and the checker's
knowledge: a certified reply's root is the root of the checked tree; an excluded reply is returned
only where the checker returned nothing, and, when it is exact, no rule of the table applies;
"no rule applies" only with exact knowledge; "no certificate found" only where the knowledge is not
supplied and the checker returned nothing. -/
def Explains (know : Knowledge) (tree : Option L.Cert) (ρ : Valuation) :
    NegReply (q.spec L tbl) (q.rules L tbl) ρ req.v → Prop
  | .certified n _ _ => ∃ c, tree = some c ∧ L.root c = n.1
  | .excluded _ _ => ck.check tbl (.cons req.input .nil) q.body req.v = none ∧
      (know = .exact → ∀ r, ¬ (q.rules L tbl).holds r ρ req.v)
  | .unanswered (.noRule _) => know = .exact
  | .unanswered .noCertificate =>
      know = .notSupplied ∧ ck.check tbl (.cons req.input .nil) q.body req.v = none

/-- **A reply with its explanation** (B7: conclusion and knowledge as two fields; B14: the checked
trees as data, so the printed explanation is a function of them). -/
structure Explained (ρ : Valuation) where
  /-- The conclusion: what is proved about the request. -/
  reply : NegReply (q.spec L tbl) (q.rules L tbl) ρ req.v
  /-- The checker's knowledge. -/
  know : Knowledge
  know_spec : know = .exact → ck.exactAt tbl (.cons req.input .nil) q.body req.v = true
  /-- The checked tree of a certified reply. -/
  tree : Option L.Cert
  tree_spec : ∀ c, tree = some c →
    L.root c ∈ tbl.names ∧ L.Adm c (.cons req.input .nil) q.body req.v
  /-- On request (B4): every enabled root that applies, one checked tree each. -/
  all : List L.Cert
  all_spec : ∀ c ∈ all, L.root c ∈ tbl.names ∧ L.Adm c (.cons req.input .nil) q.body req.v
  /-- **C2 carried to the reply**: where the listing was asked for and the checker's listing is
  exact, a root is listed iff it is enabled and applies; else the listing is labelled inexact. -/
  all_exact : req.listAll = true → ck.listExact = true → ∀ r,
    r ∈ all.map L.root ↔ r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c (.cons req.input .nil) q.body req.v
  explains : Explains ck q tbl req know tree ρ reply

/-- **The outcome of a request** (P9; step R2, B11): a reply at a valuation of the domain whose
input is the request's, with its explanation; or `unattainable`, where the input is not total, with
(when the binder has B10's capability) the proof that no valuation of the domain has it. -/
inductive Outcome : Type where
  | at (ρ : Valuation) (hρ : q.dom ρ) (hin : q.env 0 ρ = .cons req.input .nil)
      (r : Explained ck q tbl req ρ)
  | unattainable (h : ¬ Total req.input)
      (noVal : Option (PLift (¬ ∃ σ, q.dom σ ∧ q.env 0 σ = .cons req.input .nil)))

/-- **The answer to a request from one run** (P5, P6): the run's cuts, equal to the report's by
type, beside the outcome. -/
structure Answer {α : Type} (β : Type) [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} (rep : RunReport q.S P) where
  cuts : List CutEvent
  cuts_eq : cuts = rep.cuts β
  outcome : Outcome ck q tbl req

variable {ck q tbl req} in
/-- **Every cut of an answer is an event of the reported round** (P6, T2), for any answer, however
built: its cuts are the report's by its type. -/
theorem Answer.cuts_stage {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} {rep : RunReport q.S P}
    (ans : Answer ck q tbl req β rep) {e : CutEvent} (h : e ∈ ans.cuts) : e.stage = rep.j :=
  rep.cuts_stage (ans.cuts_eq ▸ h)

/-- The listing a request asks for (B4). -/
def listing : List L.Cert :=
  if req.listAll then ck.listAll tbl (.cons req.input .nil) q.body req.v else []

theorem listing_spec : ∀ c ∈ listing ck q tbl req,
    L.root c ∈ tbl.names ∧ L.Adm c (.cons req.input .nil) q.body req.v := by
  intro c hc
  unfold listing at hc
  split at hc
  · exact ck.list_sound hc
  · cases hc

/-- **The listing is exact where it was asked for and the checker's listing is exact** (C2). -/
theorem listing_exact (ha : req.listAll = true) (hx : ck.listExact = true) (r : L.Root) :
    r ∈ (listing ck q tbl req).map L.root ↔
      r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c (.cons req.input .nil) q.body req.v := by
  unfold listing
  rw [if_pos ha]
  exact ck.list_exact hx

/-- **The reply at a valuation whose input is the request's** (P7, P8; step R2, B8): certified where
the table checker returns a tree; else, with exact knowledge, the direct refutation if supplied
(labelled `excluded`, no rule applies) or "no rule applies"; with knowledge not supplied, the direct
refutation if supplied ("output excluded, rule applicability unknown") or "no certificate found". -/
def replyAt (ρ : Valuation) (hin : q.env 0 ρ = .cons req.input .nil) : Explained ck q tbl req ρ :=
  match h : ck.check tbl (.cons req.input .nil) q.body req.v with
  | some c =>
    { reply := .certified ⟨L.root c, (ck.sound h).1⟩ req.obs
        ⟨c, rfl, show L.Adm c (q.env 0 ρ) q.body req.v by rw [hin]; exact (ck.sound h).2⟩
      know := if ck.exactAt tbl (.cons req.input .nil) q.body req.v then .exact else .notSupplied
      know_spec := fun hk => by
        revert hk; split
        · intro _; assumption
        · intro hk; cases hk
      tree := some c
      tree_spec := fun c' hc' => by cases hc'; exact ck.sound h
      all := listing ck q tbl req
      all_spec := listing_spec ck q tbl req
      all_exact := listing_exact ck q tbl req
      explains := ⟨c, rfl, rfl⟩ }
  | none =>
    if hx : ck.exactAt tbl (.cons req.input .nil) q.body req.v = true then
      have hno : ∀ r, ¬ (q.rules L tbl).holds r ρ req.v := fun r ⟨c, hc, hr⟩ =>
        ck.exact_spec hx h c (hc ▸ r.2) (by rw [hin] at hr; exact hr)
      match req.direct with
      | some d =>
        { reply := .excluded req.obs (fun hg => d.down (by
            have hd : Derives (q.env 0 ρ) q.body req.v := hg.2
            rw [hin] at hd; exact hd))
          know := .exact, know_spec := fun _ => hx
          tree := none, tree_spec := fun _ hc => nomatch hc
          all := listing ck q tbl req, all_spec := listing_spec ck q tbl req
          all_exact := listing_exact ck q tbl req
          explains := ⟨h, fun _ => hno⟩ }
      | none =>
        { reply := .unanswered (.noRule hno)
          know := .exact, know_spec := fun _ => hx
          tree := none, tree_spec := fun _ hc => nomatch hc
          all := listing ck q tbl req, all_spec := listing_spec ck q tbl req
          all_exact := listing_exact ck q tbl req
          explains := rfl }
    else
      match req.direct with
      | some d =>
        { reply := .excluded req.obs (fun hg => d.down (by
            have hd : Derives (q.env 0 ρ) q.body req.v := hg.2
            rw [hin] at hd; exact hd))
          know := .notSupplied, know_spec := fun hk => nomatch hk
          tree := none, tree_spec := fun _ hc => nomatch hc
          all := listing ck q tbl req, all_spec := listing_spec ck q tbl req
          all_exact := listing_exact ck q tbl req
          explains := ⟨h, fun hk => nomatch hk⟩ }
      | none =>
        { reply := .unanswered .noCertificate
          know := .notSupplied, know_spec := fun hk => nomatch hk
          tree := none, tree_spec := fun _ hc => nomatch hc
          all := listing ck q tbl req, all_spec := listing_spec ck q tbl req
          all_exact := listing_exact ck q tbl req
          explains := ⟨rfl, h⟩ }

/-- **The reply** to a request from one run (P5): the report's cuts; the outcome at the canonical
valuation of a total input, else `unattainable` (with B10's proof when the binder has the
capability).

**The outcome does not depend on the round** (B13; `reply_outcome_round`): it comes from the checker
at the input, and the round supplies only the cuts, shown beside it. A search-dependent answer will
need a stable reference to a branch of the search, and the form "this obligation remains open at
this cut". -/
def reply {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} (rep : RunReport q.S P) : Answer ck q tbl req β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome :=
    if hu : Total req.input then
      .at (q.canon req.input) (q.canon_dom req.input) (q.canon_env hu)
        (replyAt ck q tbl req (q.canon req.input) (q.canon_env hu))
    else .unattainable hu (q.exhaustive.map fun ex => ⟨q.noVal ex.down hu⟩)

end Answer

/-! ## A3: what an answer establishes -/

section A3

variable {t a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery t a} {tbl : Table L.Root}
  {req : Request q.body} {ρ : Valuation}

/-- **A certified outcome answers** (A3, P9, P10): the run of the table relates the observation to
the valuation, and the result is witnessed there (a valuation of the domain satisfying it). -/
theorem certified_rel (hρ : q.dom ρ) {n : {n // n ∈ tbl.names}}
    (h : (q.rules L tbl).holds n ρ req.v) :
    (q.run L tbl).rel req.v ρ ∧
      Nonempty (Witness (q.spec L tbl) ⟨req.v, 0, fun σ => (q.spec L tbl).negEv σ req.v, Option.none⟩) :=
  have hn : (q.spec L tbl).negEv ρ req.v := (q.rules L tbl).sound n ρ req.v h
  ⟨q.run_coversRules L tbl req.v req.obs ρ (KicsLean.NegProjection.public_of_mem _ hρ) hn,
    ⟨⟨ρ, hρ, hn⟩⟩⟩

/-- **An excluded reply with exact knowledge is a refutation of the request's graph, and no declared
rule holds** (A3, P8): never a certified answer. -/
theorem excluded_noRule {tree} {hv} {hg}
    (hex : Explains ck q tbl req .exact tree ρ (.excluded hv hg)) :
    ¬ (q.spec L tbl).graph ρ req.v ∧ ¬ (q.spec L tbl).negEv ρ req.v :=
  ⟨hg, fun ⟨c, hn, h⟩ => hex.2 rfl ⟨L.root c, hn⟩ ⟨c, rfl, h⟩⟩

/-- **An excluded reply with knowledge not supplied** (B8): the output is excluded, and the checker
returned nothing; rule applicability is unknown. -/
theorem excluded_unknown {tree} {hv} {hg}
    (hex : Explains ck q tbl req .notSupplied tree ρ (.excluded hv hg)) :
    ¬ (q.spec L tbl).graph ρ req.v ∧ ck.check tbl (.cons req.input .nil) q.body req.v = none :=
  ⟨hg, hex.1⟩

/-- **"No rule applies" is true**, and comes from exact knowledge (A3, P7). -/
theorem noRule_true {know tree} {h} (hex : Explains ck q tbl req know tree ρ (.unanswered (.noRule h))) :
    know = .exact ∧ ¬ (q.spec L tbl).negEv ρ req.v :=
  ⟨hex, fun ⟨c, hn, hr⟩ => h ⟨L.root c, hn⟩ ⟨c, rfl, hr⟩⟩

/-- **"No certificate found" is true of this checker at this input**, and comes from knowledge not
supplied (A3, P7). -/
theorem noCertificate_true {know tree} (hex : Explains ck q tbl req know tree ρ (.unanswered .noCertificate)) :
    know = .notSupplied ∧ ck.check tbl (.cons req.input .nil) q.body req.v = none :=
  hex

end A3

section A3reply

variable {t a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery t a) (tbl : Table L.Root)
  (req : Request q.body)
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
  {P : Program α}

/-- **A3, the cuts**: the reply's cuts are the reported round's, each at its stage (T2). -/
theorem reply_cuts (rep : RunReport q.S P) :
    (reply ck q tbl req rep).cuts = rep.cuts β ∧ ∀ e ∈ (reply ck q tbl req rep).cuts, e.stage = rep.j :=
  ⟨rfl, fun _ h => rep.cuts_stage h⟩

/-- **The outcome does not depend on the round** (R1, B13): two reports, one outcome. -/
theorem reply_outcome_round (rep rep' : RunReport q.S P) :
    (reply ck q tbl req rep).outcome = (reply ck q tbl req rep').outcome :=
  rfl

/-- **Unattainable exactly at an input that is not total** (P9). -/
theorem reply_unattainable_iff (rep : RunReport q.S P) :
    (∃ h n, (reply ck q tbl req rep).outcome = .unattainable h n) ↔ ¬ Total req.input := by
  unfold reply
  by_cases hu : Total req.input <;> simp [hu]

/-- **B11**: an unattainable outcome says "no valuation of the domain has this input" exactly when
the binder has the capability. -/
theorem reply_noVal (rep : RunReport q.S P) (hu : ¬ Total req.input) :
    (reply ck q tbl req rep).outcome = .unattainable hu (q.exhaustive.map fun ex => ⟨q.noVal ex.down hu⟩) := by
  unfold reply
  simp [hu]

end A3reply

/-! ## The status of an outcome, and its rendering (a function of the outcome, not stored) -/

/-- **The listing a user reads** (B4, C2): not asked for; asked for, from an exact listing (a root
is listed iff it applies); or asked for, from a listing that is sound but not exact (inexact). -/
inductive Listing (C : Type) where
  | notAsked
  | exact (all : List C)
  | inexact (all : List C)
  deriving DecidableEq, Repr

/-- What a user reads of an outcome, without its proofs: the conclusion, and for a certified reply
the checked tree and, on request, all trees (B4), labelled by the listing's exactness. -/
inductive Status (C : Type) where
  | certified (tree : C) (all : Listing C)
  | excluded
  | excludedUnknown
  | noRule
  | noCertificate
  | unattainable
  | notTotal
  deriving DecidableEq, Repr

section Status

variable {t a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery t a} {tbl : Table L.Root}
  {req : Request q.body}

/-- The label of a listing, from whether it was asked for and whether the checker's listing is
exact (`Explained.all_exact`). -/
def listingOf {C : Type} (asked exact : Bool) (all : List C) : Listing C :=
  if asked then (if exact then .exact all else .inexact all) else .notAsked

/-- The status of an outcome. -/
def Outcome.status : Outcome ck q tbl req → Status L.Cert
  | .at _ _ _ r => match r.reply, r.tree, r.know with
    | .certified _ _ _, some c, _ => .certified c (listingOf req.listAll ck.listExact r.all)
    | .certified _ _ _, none, _ => .noCertificate
    | .excluded _ _, _, .exact => .excluded
    | .excluded _ _, _, .notSupplied => .excludedUnknown
    | .unanswered (.noRule _), _, _ => .noRule
    | .unanswered .noCertificate, _, _ => .noCertificate
  | .unattainable _ (some _) => .unattainable
  | .unattainable _ none => .notTotal

/-- The roots a tree uses below its top that the table does not enable (B3). -/
def libraryUses (L : RuleLib) (names : List L.Root) (c : L.Cert) : List L.Root :=
  ((L.roots c).drop 1).filter (· ∉ names) |>.eraseDups

/-- **The text of a status** (B9: a certified reply is worded from its scheme's scope; B3: library
rules used in a subproof are named). -/
def Status.render (L : RuleLib) (names : List L.Root) : Status L.Cert → String
  | .certified c all =>
    let r := L.root c
    let what := match L.scope r with
      | .noResult => "no result at this input"
      | .valueExcluded => "this value is excluded"
    let uses := libraryUses L names c
    let usesTxt := if uses.isEmpty then "" else
      s!"; uses library rules not enabled at the root: {", ".intercalate (uses.map L.label)} (a table selects roots; subproofs come from the library)"
    let labels (cs : List L.Cert) : String :=
      if cs.isEmpty then "none" else ", ".intercalate (cs.map fun c => L.label (L.root c))
    let allTxt := match all with
      | .notAsked => ""
      | .exact cs => s!"\nrules of the table that apply (exact listing): {labels cs}"
      | .inexact cs =>
        s!"\nrules of the table found to apply (inexact listing: the checker's listing is not exact, other rules may apply): {labels cs}"
    s!"certified: {what}, by the rule {L.label r} (tree {L.text c}; witnessed at the canonical valuation of the input){usesTxt}{allTxt}"
  | .excluded => "excluded: a direct refutation of the graph, proved independently; no rule of the table applies, so it is not a certified answer"
  | .excludedUnknown => "excluded: output excluded by a direct refutation, proved independently; rule applicability unknown (the checker's knowledge of the table is not supplied)"
  | .noRule => "unanswered: no rule of the table applies (the checker is exact for the table at this input)"
  | .noCertificate => "unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)"
  | .unattainable => "unattainable: no valuation of the domain has this input"
  | .notTotal => "unattainable: the input is not total; nothing is offered"

/-- The text of a cut event. -/
def renderCut (e : CutEvent) : String :=
  let cause := match e.cause with
    | .fuel => "fuel"
    | .budget => "budget"
  s!"{cause} cut at stage {e.stage}"

/-- **What a user reads of an answer**: the outcome, and beside it the round's cuts. -/
def Answer.render {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : String :=
  let cuts := if ans.cuts.isEmpty then "none" else ", ".intercalate (ans.cuts.map renderCut)
  s!"{ans.outcome.status.render L tbl.names}\ncuts of the round, beside the outcome: {cuts}"

end Status

end Cleap.Bridge.NegTable
