import Cleap.Bridge.NegReply
import Cleap.Bridge.Binder
import Cleap.Bridge.AbsSearch
import Cleap.Bridge.M7Alts

/-!
# Cleap.Bridge.NegTable: a declared rule table, and the reply computed from a request and one run (steps R1, R2, R3)

**Step R3** (doc/TASK-R3.md; Fable's ruling 1 on R3): a request says which question it asks. A
value request (`Request.value x v`: is `v` an output at `x`?) and an absence request
(`Request.any x`: is there any total output at `x`?, with no output field and an optional
`Witness`) are two types, answered by one shell (`OutcomeG`, `AnswerG`, `replyG`) at two payloads
(`Explained`, `AnyExplained`). The absence reply reads only the value-free absence search
(`TableChecker.absent`, roots of scope *no result*: Q3); a certified absence converts to a certified
answer to every value request at its input (`AnyAnswer.toValue`, A1), and nothing converts back. A
table checker's operations cohere (`TableChecker.coherent`, Q8); a checker built root by root
(`RootChecker`, `TableChecker.ofRoots`) lists one tree per root (Q9); two libraries sum
(`RuleLib.sum`). R1's `NamedChecker` and `onTable` are retired (Q11).

**Step R2** (doc/TASK-R2.md; Fable's ruling 1 on R2): the layer is parametric in a rule library
(`RuleLib`; step A1's was `libA`, retired in step A5: the command's is `ValRule.libXV`); a table names roots (B2, B3); the checker takes the table
(`TableChecker`, B1) with knowledge per table and input (B7); a reply keeps its conclusion, the
checker's knowledge and the checked trees apart (`Explained`, B7, B14); a certified reply is worded
from its scheme's scope (B9); `unattainable` carries "no valuation of the domain has this input"
where the binder has the converse decoding law (B10, B11).

doc/TASK-R1.md R1.1–R1.5; Fable's ruling 1 on R1 (`/mnt/project-files/r1/fable-ruling.md`, items
1–4). The generic layer of the negative request: nothing here is about one query. The command
`#logic_neg_table` (`Cleap/Bridge/NegTableGen.lean`) instantiates it at a query; the client
(`Cleap/Bridge/R1Client.lean`) asks for replies.

* **Indexed soundness** (R1.1, P1): a checker's soundness is stated by root (since step R2, the
  root of the checked tree), so a checker with its labels exchanged has no proof of it (T1;
  `not_sound_of_sample` on the library's samples).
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
open Cleap.Bridge.NEG4Absence (AbsName AbsRuleN AbsRuleN.unique absRule?_soundN)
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

/-- A number is total, whatever it is: nothing is counted (step M147). -/
theorem isTotal_ofNat (n : Nat) : isTotal (.ofNat n) = true := (isTotal_iff _).mpr (Total.ofNat n)

instance decTotal {a : Ty} (v : Val a) : Decidable (Total v) :=
  decidable_of_iff _ (isTotal_iff v)

/-! ## M2.2: the input of a public context (Fable's ruling 1 on M2, Q1, Q5)

A request names one input for the query's public context `Γ`: the value itself where there is one
public binder (`Inp [t]` is `Val t`, so step M1's client writes `Request.any (.ofNat 2)`), and the
environment of the public binders otherwise (a query with two public numbers writes `q.input lo hi`,
emitted by `#logic_neg_table`). The environment an input denotes is `Inp.env`; at one binder it is
`.cons u .nil`, by `rfl`. -/

/-- Every value of an environment is total. -/
def EnvTotal : {Γ : Ctx} → Env Γ → Prop
  | _, .nil => True
  | _, .cons v ρ => Total v ∧ EnvTotal ρ

/-- Whether every value of an environment is total. -/
def envIsTotal : {Γ : Ctx} → Env Γ → Bool
  | _, .nil => true
  | _, .cons v ρ => isTotal v && envIsTotal ρ

theorem envIsTotal_iff : {Γ : Ctx} → (ρ : Env Γ) → envIsTotal ρ = true ↔ EnvTotal ρ
  | _, .nil => ⟨fun _ => trivial, fun _ => rfl⟩
  | _, .cons v ρ => by
    simp only [envIsTotal, EnvTotal, Bool.and_eq_true, isTotal_iff v, envIsTotal_iff ρ]

/-- **The input of a public context** (Q1): the value at one public binder, the environment
otherwise. -/
def Inp : Ctx → Type
  | [t] => Val t
  | Γ => Env Γ

/-- The environment an input denotes (`Inp.env u = .cons u .nil` at one binder, by `rfl`). -/
def Inp.env : {Γ : Ctx} → Inp Γ → Env Γ
  | [_], u => .cons u .nil
  | [], ρ => ρ
  | _ :: _ :: _, ρ => ρ

/-- An input is total (at one binder: `Total u`, by `rfl`). -/
def Inp.Total : {Γ : Ctx} → Inp Γ → Prop
  | [_], u => Cleap.Source.Total u
  | [], ρ => EnvTotal (Γ := []) ρ
  | _ :: _ :: _, ρ => EnvTotal ρ

theorem Inp.total_iff : {Γ : Ctx} → (u : Inp Γ) → Inp.Total u ↔ EnvTotal (Inp.env u)
  | [_], _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | [], _ => Iff.rfl
  | _ :: _ :: _, _ => Iff.rfl

/-- Totality of an input, decided (at one binder: `decTotal`). -/
def Inp.decTotal : {Γ : Ctx} → (u : Inp Γ) → Decidable (Inp.Total u)
  | [_], u => Cleap.Bridge.NegTable.decTotal u
  | [], ρ => decidable_of_iff _ (envIsTotal_iff (Γ := []) ρ)
  | _ :: _ :: _, ρ => decidable_of_iff _ (envIsTotal_iff ρ)

instance {Γ : Ctx} (u : Inp Γ) : Decidable (Inp.Total u) := Inp.decTotal u

/-! ## R1.1: the library's samples (P1; T1)

Step R1's `NamedChecker` and its restriction to a table (`onTable`, which filtered one global answer
by name) are retired by step R3 (Q11): the label-swap test (`Cleap/Bridge/R1Tests.lean`, T1) and the
disabled-root tests (`Cleap/Bridge/R2Tests.lean` T1, `Cleap/Bridge/R3Tests.lean` T7) run on the live
path, the command's table checker. The samples stay: the command's diagnostic of a mislabelled
checker evaluates a supplied checker on them. -/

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

/-- **A declared rule table** (P3; step R2, B2): rule names without duplicates, over a rule library's
roots (`RuleLib.Root`): a table selects **roots** (B3). -/
structure Table (R : Type) where
  names : List R
  nodup : names.Nodup

/-! ## R2.1, R2.3: a rule library, and a checker that knows its table (B1, B7, B9) -/

/-- **The scope of a certificate** (B9): what it proves about the request. -/
inductive Scope where
  /-- No total result at this input. -/
  | noResult
  /-- This value is excluded (other values may be results). -/
  | valueExcluded
  deriving DecidableEq, Repr

/-- **A library of absence rules** (Fable's ruling 1 on R2, item 0): rule schemes (roots), proof
trees (certificates) with their root and scope, and the admissible certificates with
their exclusion. The generic layer is parametric in it; the command uses `ValRule.libXV` (step A4;
step A1's `libA` was retired in step A5). -/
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
  /-- What a certificate proves about the request. It is the certificate's, not its root's: one of the root
  `alternatives` may exclude one value or every value (step M8.1). -/
  scope : Cert → Scope
  /-- The admissible certificates (B3), about the value `v`. -/
  Adm : {Γ : Ctx} → {a : Ty} → Cert → Env Γ → Tm Γ a → Val a → Prop
  /-- Every admissible certificate excludes its value, when total. -/
  excl : ∀ {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    Adm c ρ e v → Total v → ¬ Derives ρ e v
  /-- A certificate of scope `noResult` excludes every total value (B9). -/
  noResult : ∀ {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    scope c = .noResult → Adm c ρ e v → Cleap.Bridge.AbsRules.Excl ρ e

attribute [instance] RuleLib.decRoot

/-- **A row of the published rule inventory** (step A5, Z1): one rule of a library, keyed by its
root (so its exactness is read from the same decision as the search's) and by the constructor of the
certificate type it covers (so a constructor without a row is found: `#rule_inventory`). A root
with two rules (`guardJoint`) has two rows. -/
structure RuleRow (R : Type) where
  root : R
  /-- The constructor of the certificate type this row covers. -/
  ctor : Lean.Name
  /-- Where the rule applies (its scope of application in the term). -/
  applies : String
  /-- The printed tree. -/
  printed : String
  /-- What the checker demands of the term and the environment. -/
  demand : String
  /-- How the rule changes the evidence: from its premises to its conclusion. -/
  evidence : String
  /-- Its condition of exactness, from the library's decision for the root. -/
  exact : String
  deriving Repr

/-- A row of one summand as a row of a sum library. -/
def RuleRow.map {R S : Type} (f : R → S) (x : RuleRow R) : RuleRow S :=
  { x with root := f x.root }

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
  /-- Where the listing is exact, per table and input (step A4: a checker exact for some roots
  only lists exactly where the table enables only those). -/
  listExact : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Bool
  /-- **C2, exactness per name**, where the listing is exact. -/
  list_exact : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    listExact tbl ρ e v = true → ∀ {r : L.Root},
      r ∈ (listAll tbl ρ e v).map L.root ↔ r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c ρ e v
  /-- **Coherence** (step R3, Q8): where the single search returns nothing, the listing is empty, so a
  listed certificate never stands beside "no certificate found". -/
  coherent : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    check tbl ρ e v = none → listAll tbl ρ e v = []
  /-- **The absence search** (step R3, Q3): value-free; only roots of scope `noResult`. -/
  absent : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Option L.Cert
  absent_sound : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    absent tbl ρ e = some c →
      L.root c ∈ tbl.names ∧ L.scope c = .noResult ∧ ∀ v, L.Adm c ρ e v
  /-- Where the absence search knows the table at the input. -/
  absentExact : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Bool
  absent_exact : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a},
    absentExact tbl ρ e = true → absent tbl ρ e = none →
      ∀ c, L.root c ∈ tbl.names → L.scope c = .noResult → ¬ ∀ v, L.Adm c ρ e v
  /-- The checker's name, as a reply names it (step A5, Z2). -/
  name : String := "a supplied checker"
  /-- **Z2, the searches inexact at this input** (step A5): where the checker decides its knowledge
  root by root, the enabled roots whose search is not exact here; `none` where it does not report
  them. Derived from the same decisions as `exactAt` (`gaps_spec`). -/
  gaps : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option (List L.Root) :=
    fun _ _ _ _ => none
  gaps_spec : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    {rs : List L.Root}, gaps tbl ρ e v = some rs →
      (∀ r ∈ rs, r ∈ tbl.names) ∧ (exactAt tbl ρ e v = true ↔ rs = []) := by
        intro _ _ _ _ _ _ _ h; exact nomatch h
  /-- **Z2 for the absence search**: the enabled roots whose absence search is not exact here. -/
  absGaps : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Option (List L.Root) :=
    fun _ _ _ => none
  absGaps_spec : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a}
    {rs : List L.Root}, absGaps tbl ρ e = some rs →
      (∀ r ∈ rs, r ∈ tbl.names) ∧ (absentExact tbl ρ e = true ↔ rs = []) := by
        intro _ _ _ _ _ _ h; exact nomatch h

/-- **A value-free absence search** (step A4, T2): from a table, an environment and a term, a
certificate of scope *no result* admissible at every value, with its soundness; and where it knows
the table (`absentExact`), an empty result excludes every enabled root of that scope. A supplied
single-answer checker takes one explicitly (`TableChecker.ofCheck`), so an absence search that always
fails is a named choice (`unknown`), never a silent default. -/
structure AbsenceSearch (L : RuleLib) where
  absent : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Option L.Cert
  absent_sound : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    absent tbl ρ e = some c →
      L.root c ∈ tbl.names ∧ L.scope c = .noResult ∧ ∀ v, L.Adm c ρ e v
  absentExact : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Bool
  absent_exact : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a},
    absentExact tbl ρ e = true → absent tbl ρ e = none →
      ∀ c, L.root c ∈ tbl.names → L.scope c = .noResult → ¬ ∀ v, L.Adm c ρ e v

/-- **No absence search supplied**: nothing, never exact. Its name says what it is; a reply built on
it says "no certificate found" for every absence request. -/
def AbsenceSearch.unknown (L : RuleLib) : AbsenceSearch L where
  absent _ _ _ := none
  absent_sound h := nomatch h
  absentExact _ _ _ := false
  absent_exact hx := absurd hx Bool.false_ne_true

/-- **A library with no scheme of scope *no result*** (a value library): nothing, exact, since no
root can be of that scope. -/
def AbsenceSearch.none (L : RuleLib) (h : ∀ c, L.scope c ≠ .noResult) : AbsenceSearch L where
  absent _ _ _ := Option.none
  absent_sound h := nomatch h
  absentExact _ _ _ := true
  absent_exact _ _ c _ hs _ := h c hs

/-- A supplied checker from a single-answer function: its soundness, not exact, listing its one
answer (not exact); its absence search is supplied (step A4, T2). -/
def TableChecker.ofCheck {L : RuleLib}
    (f : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert)
    (h : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
      {c : L.Cert}, f tbl ρ e v = some c → L.root c ∈ tbl.names ∧ L.Adm c ρ e v)
    (abs : AbsenceSearch L) :
    TableChecker L where
  check := f
  sound := h
  exactAt _ _ _ _ := false
  exact_spec hx := absurd hx Bool.false_ne_true
  listAll tbl ρ e v := (f tbl ρ e v).toList
  list_sound hc := h (Option.mem_toList.mp hc)
  listExact _ _ _ _ := false
  list_exact hx := absurd hx Bool.false_ne_true
  coherent h := congrArg Option.toList h
  absent := abs.absent
  absent_sound := abs.absent_sound
  absentExact := abs.absentExact
  absent_exact := abs.absent_exact

/-- A supplied checker with a test of where it is exact, per table and input, and its proof (its
listing is its one answer, not exact); its absence search is supplied. Since step A5 the test is
supplied (Z2: exactness at this input): a checker over the extended library is exact for some roots
and inputs only. -/
def TableChecker.ofExact {L : RuleLib}
    (f : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert)
    (h : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
      {c : L.Cert}, f tbl ρ e v = some c → L.root c ∈ tbl.names ∧ L.Adm c ρ e v)
    (x : {Γ : Ctx} → {a : Ty} → Table L.Root → Env Γ → Tm Γ a → Val a → Bool)
    (hx : ∀ {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
      x tbl ρ e v = true → f tbl ρ e v = none → ∀ c, L.root c ∈ tbl.names → ¬ L.Adm c ρ e v)
    (abs : AbsenceSearch L) :
    TableChecker L where
  check := f
  sound := h
  exactAt := x
  exact_spec hx' := hx hx'
  listAll tbl ρ e v := (f tbl ρ e v).toList
  list_sound hc := h (Option.mem_toList.mp hc)
  listExact _ _ _ _ := false
  list_exact hx := absurd hx Bool.false_ne_true
  coherent h := congrArg Option.toList h
  absent := abs.absent
  absent_sound := abs.absent_sound
  absentExact := abs.absentExact
  absent_exact := abs.absent_exact

/-! ## R3.4: a checker built root by root, and the sum of two libraries (Fable's ruling 1 on R3, P2)

A `RootChecker` decides, for one root at an input, a certificate with that root (`find`, for a value)
and an absence certificate with that root (`abs`, value-free, only roots of scope `noResult`), each
sound and complete. `TableChecker.ofRoots` builds the table checker from it: its single search, its
listing and its absence search are one fold over the table's roots, so they cohere by construction
(Q8), its listing has one tree per root (Q9, `ofRoots_nodup`), and it is exact at every input. -/

/-- **A checker by root** (step R3, P2, P3): for each root, a sound and complete search for a
certificate with that root about a value, and a sound and complete value-free absence search. -/
structure RootChecker (L : RuleLib) where
  find : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert
  find_sound : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : L.Cert},
    find r ρ e v = some c → L.root c = r ∧ L.Adm c ρ e v
  find_complete : ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : L.Cert},
    L.Adm c ρ e v → (find (L.root c) ρ e v).isSome = true
  abs : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Option L.Cert
  abs_sound : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    abs r ρ e = some c → L.root c = r ∧ L.scope c = .noResult ∧ ∀ v, L.Adm c ρ e v
  abs_complete : ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    L.scope c = .noResult → (∀ v, L.Adm c ρ e v) → (abs (L.root c) ρ e).isSome = true

namespace RootChecker

variable {L : RuleLib} (rc : RootChecker L)

/-- A fold over roots whose results carry their root: the roots of the results are the roots that
gave one, in order, so they have no duplicate where the roots have none (Q9). -/
theorem nodup_map_root_filterMap {R C : Type} (g : C → R) (f : R → Option C)
    (hf : ∀ r c, f r = some c → g c = r) :
    ∀ {l : List R}, l.Nodup → ((l.filterMap f).map g).Nodup
  | [], _ => List.nodup_nil
  | r :: l, hl => by
    have ⟨hr, hl'⟩ := List.nodup_cons.mp hl
    have ih := nodup_map_root_filterMap g f hf hl'
    rw [List.filterMap_cons]
    cases hfr : f r with
    | none => exact ih
    | some c =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hr ?_, ih⟩
      obtain ⟨c', hc', hg⟩ := List.mem_map.mp hm
      obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hc'
      have hrr : r = r' := (hf r c hfr).symm.trans (hg.symm.trans (hf r' c' hfr'))
      exact hrr ▸ hr'

end RootChecker

/-- **The table checker of a checker by root** (Q8, Q9): the first enabled root, in table order,
with a certificate; the listing of every enabled root's certificate; the absence search over the
enabled roots. Exact at every input; the listing is exact. -/
def TableChecker.ofRoots {L : RuleLib} (rc : RootChecker L) : TableChecker L where
  check tbl ρ e v := tbl.names.findSome? (rc.find · ρ e v)
  sound h :=
    have ⟨r, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    have ⟨hroot, hadm⟩ := rc.find_sound hf
    ⟨hroot ▸ hr, hadm⟩
  exactAt _ _ _ _ := true
  exact_spec _ h c hc hadm := by
    have hn := List.findSome?_eq_none_iff.mp h _ hc
    have hs := rc.find_complete hadm
    rw [hn] at hs
    cases hs
  listAll tbl ρ e v := tbl.names.filterMap (rc.find · ρ e v)
  list_sound h :=
    have ⟨r, hr, hf⟩ := List.mem_filterMap.mp h
    have ⟨hroot, hadm⟩ := rc.find_sound hf
    ⟨hroot ▸ hr, hadm⟩
  listExact _ _ _ _ := true
  list_exact {_ _ tbl ρ e v} _ {r} := by
    constructor
    · intro hm
      obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hm
      obtain ⟨r', hr', hf⟩ := List.mem_filterMap.mp hc
      have ⟨hroot, hadm⟩ := rc.find_sound hf
      exact ⟨hcr ▸ hroot ▸ hr', c, hcr, hadm⟩
    · rintro ⟨hr, c, hcr, hadm⟩
      have hs := rc.find_complete hadm
      rw [hcr] at hs
      cases hf : rc.find r ρ e v with
      | none => rw [hf] at hs; cases hs
      | some c' =>
        exact List.mem_map.mpr ⟨c', List.mem_filterMap.mpr ⟨r, hr, hf⟩, (rc.find_sound hf).1⟩
  coherent h := List.filterMap_eq_nil_iff.mpr (List.findSome?_eq_none_iff.mp h)
  absent tbl ρ e := tbl.names.findSome? (rc.abs · ρ e)
  absent_sound h :=
    have ⟨r, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    have ⟨hroot, hsc, hadm⟩ := rc.abs_sound hf
    ⟨hroot ▸ hr, hsc, hadm⟩
  absentExact _ _ _ := true
  absent_exact _ h c hc hsc hall := by
    have hn := List.findSome?_eq_none_iff.mp h _ hc
    have hs := rc.abs_complete hsc hall
    rw [hn] at hs
    cases hs

/-- **Q9 for `ofRoots`**: its listing has one tree per root. -/
theorem TableChecker.ofRoots_nodup {L : RuleLib} (rc : RootChecker L) {Γ : Ctx} {a : Ty}
    (tbl : Table L.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (((TableChecker.ofRoots rc).listAll tbl ρ e v).map L.root).Nodup :=
  RootChecker.nodup_map_root_filterMap L.root _ (fun _ _ h => (rc.find_sound h).1) tbl.nodup

/-! ## A4: a search by root, sound, exact where it is proved (step A4, T1, T2, T8)

`RootChecker` asks every root's search to be complete. A search over a library whose admissible
certificates are not all reachable (the extended library: a linear refutation of any support) is
sound for every root and exact only for some roots at some inputs. `RootSearch` states that: a
certificate with the requested root, sound; and a flag per root and input where an empty result is
proved to exclude every certificate with that root (T8: exactness is local). The table checker
built from it (`ofRootSearch`) is directed by the table: it asks each enabled root in table order,
never one global search filtered by root (T1). -/

/-- **The root requests of one listing at one input** (step A6, Z9): what they share is computed when
this is built, so asking several roots reads it once. (A structure, not a bare function: compiled
code then builds the shared part before the first request, not at each.) -/
structure Requests (L : RuleLib) (a : Ty) where
  find : L.Root → Val a → Option L.Cert

/-- **A search by root** (T1, T2): for each root, a certificate with that root about a value
(`find`), and a value-free absence certificate with that root (`abs`), each sound; where the flag
says so, each is exact for that root at that input. -/
structure RootSearch (L : RuleLib) where
  /-- The search's name, as a reply names it (step A5, Z2). -/
  name : String := "a search by root"
  find : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Val a → Option L.Cert
  find_sound : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : L.Cert},
    find r ρ e v = some c → L.root c = r ∧ L.Adm c ρ e v
  /-- Where `find` is proved exact for the root at the input. -/
  findExact : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Val a → Bool
  find_exact : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a},
    findExact r ρ e v = true → find r ρ e v = none → ∀ c, L.root c = r → ¬ L.Adm c ρ e v
  abs : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Option L.Cert
  abs_sound : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a} {c : L.Cert},
    abs r ρ e = some c → L.root c = r ∧ L.scope c = .noResult ∧ ∀ v, L.Adm c ρ e v
  /-- Where `abs` is proved exact for the root at the input. -/
  absExact : {Γ : Ctx} → {a : Ty} → L.Root → Env Γ → Tm Γ a → Bool
  abs_exact : ∀ {Γ : Ctx} {a : Ty} {r : L.Root} {ρ : Env Γ} {e : Tm Γ a},
    absExact r ρ e = true → abs r ρ e = none →
      ∀ c, L.root c = r → L.scope c = .noResult → ¬ ∀ v, L.Adm c ρ e v
  /-- The root requests of one listing, which may share work; each returns what `find` returns. -/
  requests : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Requests L a := fun ρ e => ⟨fun r v => find r ρ e v⟩
  requests_eq : ∀ {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (r : L.Root) (v : Val a),
    (requests ρ e).find r v = find r ρ e v := by intros; rfl

/-- The listing of a search: every root's request, together. -/
def RootSearch.list {L : RuleLib} (rs : RootSearch L) {Γ : Ctx} {a : Ty} (names : List L.Root)
    (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List L.Cert :=
  let q := rs.requests ρ e
  names.filterMap (q.find · v)

/-- The listing returns what the separate root requests return. -/
theorem RootSearch.list_eq {L : RuleLib} (rs : RootSearch L) {Γ : Ctx} {a : Ty} (names : List L.Root)
    (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : rs.list names ρ e v = names.filterMap (rs.find · ρ e v) := by
  unfold RootSearch.list
  simp only [rs.requests_eq]

/-- A checker by root is a search by root, exact everywhere. -/
def RootChecker.toSearch {L : RuleLib} (rc : RootChecker L) : RootSearch L where
  name := "an exact checker by root"
  find := rc.find
  find_sound := rc.find_sound
  findExact _ _ _ _ := true
  find_exact {_ _ r ρ e v} _ h c hc hadm := by
    have hs := rc.find_complete hadm
    rw [hc, h] at hs
    cases hs
  abs := rc.abs
  abs_sound := rc.abs_sound
  absExact _ _ _ := true
  abs_exact {_ _ r ρ e} _ h c hc hsc hall := by
    have hs := rc.abs_complete hsc hall
    rw [hc, h] at hs
    cases hs

/-- Whether every root of a list satisfies `p` (a `Bool`-valued `List.all` with its law). -/
theorem all_mem {R : Type} {p : R → Bool} {l : List R} (h : l.all p = true) {r : R} (hr : r ∈ l) :
    p r = true :=
  List.all_eq_true.mp h r hr

/-- **Z2's law for a checker by root**: every root's search is exact iff no root is left out. -/
theorem gaps_iff {R : Type} {p : R → Bool} (l : List R) : l.all p = true ↔ l.filter (!p ·) = [] := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      simp only [List.all_cons, hx, Bool.true_and, List.filter_cons, Bool.not_true,
        Bool.false_eq_true, ite_false]
      exact ih
    | false =>
      simp only [List.all_cons, hx, Bool.false_and, List.filter_cons, Bool.not_false, ite_true,
        Bool.false_eq_true, reduceCtorEq]

/-- **The table checker of a search by root** (T1, T8): the first enabled root, in table order,
with a certificate; exact at an input where every enabled root's search is; the listing of every
enabled root's certificate, exact where every enabled root's search is; the absence search over the
enabled roots, exact where every enabled root's absence search is. Search, listing and absence
search are folds over the table's roots, so they cohere (Q8) and list one tree per root (Q9). -/
def TableChecker.ofRootSearch {L : RuleLib} (rs : RootSearch L) : TableChecker L where
  check tbl ρ e v := tbl.names.findSome? (rs.find · ρ e v)
  sound h :=
    have ⟨r, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    have ⟨hroot, hadm⟩ := rs.find_sound hf
    ⟨hroot ▸ hr, hadm⟩
  exactAt tbl ρ e v := tbl.names.all (rs.findExact · ρ e v)
  exact_spec hx h c hc hadm :=
    rs.find_exact (all_mem hx hc) (List.findSome?_eq_none_iff.mp h _ hc) c rfl hadm
  listAll tbl ρ e v := rs.list tbl.names ρ e v
  list_sound h :=
    have ⟨r, hr, hf⟩ := List.mem_filterMap.mp (rs.list_eq .. ▸ h)
    have ⟨hroot, hadm⟩ := rs.find_sound hf
    ⟨hroot ▸ hr, hadm⟩
  listExact tbl ρ e v := tbl.names.all (rs.findExact · ρ e v)
  list_exact {_ _ tbl ρ e v} hx {r} := by
    constructor
    · intro hm
      obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hm
      obtain ⟨r', hr', hf⟩ := List.mem_filterMap.mp (rs.list_eq .. ▸ hc)
      have ⟨hroot, hadm⟩ := rs.find_sound hf
      exact ⟨hcr ▸ hroot ▸ hr', c, hcr, hadm⟩
    · rintro ⟨hr, c, hcr, hadm⟩
      cases hf : rs.find r ρ e v with
      | none => exact absurd hadm (rs.find_exact (all_mem hx hr) hf c hcr)
      | some c' =>
        exact List.mem_map.mpr ⟨c', rs.list_eq .. ▸ List.mem_filterMap.mpr ⟨r, hr, hf⟩, (rs.find_sound hf).1⟩
  coherent h := (rs.list_eq ..).trans <| List.filterMap_eq_nil_iff.mpr (List.findSome?_eq_none_iff.mp h)
  absent tbl ρ e := tbl.names.findSome? (rs.abs · ρ e)
  absent_sound h :=
    have ⟨r, hr, hf⟩ := List.exists_of_findSome?_eq_some h
    have ⟨hroot, hsc, hadm⟩ := rs.abs_sound hf
    ⟨hroot ▸ hr, hsc, hadm⟩
  absentExact tbl ρ e := tbl.names.all (rs.absExact · ρ e)
  absent_exact hx h c hc hsc hall :=
    rs.abs_exact (all_mem hx hc) (List.findSome?_eq_none_iff.mp h _ hc) c rfl hsc hall
  name := rs.name
  gaps tbl ρ e v := some (tbl.names.filter (!rs.findExact · ρ e v))
  gaps_spec h := by
    cases h
    exact ⟨fun _ hr => (List.mem_filter.mp hr).1, gaps_iff _⟩
  absGaps tbl ρ e := some (tbl.names.filter (!rs.absExact · ρ e))
  absGaps_spec h := by
    cases h
    exact ⟨fun _ hr => (List.mem_filter.mp hr).1, gaps_iff _⟩

/-- **Q9 for `ofRootSearch`**: its listing has one tree per root. -/
theorem TableChecker.ofRootSearch_nodup {L : RuleLib} (rs : RootSearch L) {Γ : Ctx} {a : Ty}
    (tbl : Table L.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    (((TableChecker.ofRootSearch rs).listAll tbl ρ e v).map L.root).Nodup := by
  show ((rs.list tbl.names ρ e v).map L.root).Nodup
  rw [rs.list_eq]
  exact RootChecker.nodup_map_root_filterMap L.root _ (fun _ _ h => (rs.find_sound h).1) tbl.nodup

/-- **B1 of step A4, the table is respected**: the checker's answer is the first enabled root, in
table order, whose search succeeds; so a certificate with an enabled root that its root's search
finds is never hidden by a disabled one (the two-failed-fields test, U1). -/
theorem TableChecker.ofRootSearch_isSome {L : RuleLib} (rs : RootSearch L) {Γ : Ctx} {a : Ty}
    {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {r : L.Root} (hr : r ∈ tbl.names)
    (h : (rs.find r ρ e v).isSome = true) :
    ((TableChecker.ofRootSearch rs).check tbl ρ e v).isSome = true := by
  show (tbl.names.findSome? (rs.find · ρ e v)).isSome = true
  cases hf : tbl.names.findSome? (rs.find · ρ e v) with
  | some _ => rfl
  | none =>
    have := List.findSome?_eq_none_iff.mp hf r hr
    rw [this] at h; cases h

/-- **The sum of two libraries** (Fable's ruling 1 on R3, P2): roots and certificates side by side;
each certificate keeps its library's admissibility, exclusion and scope. -/
def RuleLib.sum (L₁ L₂ : RuleLib) : RuleLib where
  Root := L₁.Root ⊕ L₂.Root
  Cert := L₁.Cert ⊕ L₂.Cert
  root := Sum.map L₁.root L₂.root
  roots
    | .inl c => (L₁.roots c).map .inl
    | .inr c => (L₂.roots c).map .inr
  label := Sum.elim L₁.label L₂.label
  text := Sum.elim L₁.text L₂.text
  scope := Sum.elim L₁.scope L₂.scope
  Adm
    | .inl c, ρ, e, v => L₁.Adm c ρ e v
    | .inr c, ρ, e, v => L₂.Adm c ρ e v
  excl {_ _ c _ _ _} h hv := by
    cases c with
    | inl c => exact L₁.excl h hv
    | inr c => exact L₂.excl h hv
  noResult {_ _ c _ _ _} hs h := by
    cases c with
    | inl c => exact L₁.noResult hs h
    | inr c => exact L₂.noResult hs h

/-- **The sum of two checkers by root**: each root is decided by its library's checker. -/
def RootChecker.sum {L₁ L₂ : RuleLib} (r₁ : RootChecker L₁) (r₂ : RootChecker L₂) :
    RootChecker (L₁.sum L₂) where
  find
    | .inl r, ρ, e, v => (r₁.find r ρ e v).map .inl
    | .inr r, ρ, e, v => (r₂.find r ρ e v).map .inr
  find_sound {_ _ r ρ e v c} h := by
    cases r with
    | inl r =>
      obtain ⟨c₁, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inl (r₁.find_sound hf).1, (r₁.find_sound hf).2⟩
    | inr r =>
      obtain ⟨c₂, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inr (r₂.find_sound hf).1, (r₂.find_sound hf).2⟩
  find_complete {_ _ ρ e v c} h := by
    cases c with
    | inl c => exact Option.isSome_map.trans (r₁.find_complete h)
    | inr c => exact Option.isSome_map.trans (r₂.find_complete h)
  abs
    | .inl r, ρ, e => (r₁.abs r ρ e).map .inl
    | .inr r, ρ, e => (r₂.abs r ρ e).map .inr
  abs_sound {_ _ r ρ e c} h := by
    cases r with
    | inl r =>
      obtain ⟨c₁, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inl (r₁.abs_sound hf).1, (r₁.abs_sound hf).2.1, (r₁.abs_sound hf).2.2⟩
    | inr r =>
      obtain ⟨c₂, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inr (r₂.abs_sound hf).1, (r₂.abs_sound hf).2.1, (r₂.abs_sound hf).2.2⟩
  abs_complete {_ _ ρ e c} hs h := by
    cases c with
    | inl c => exact Option.isSome_map.trans (r₁.abs_complete hs h)
    | inr c => exact Option.isSome_map.trans (r₂.abs_complete hs h)

/-- **The sum of two searches by root** (step A4, T3): each root is decided by its library's search;
a root is exact where its library's search is. The value rules compose with the absence rules as
the second summand. -/
def RootSearch.sum {L₁ L₂ : RuleLib} (r₁ : RootSearch L₁) (r₂ : RootSearch L₂) :
    RootSearch (L₁.sum L₂) where
  name := "a sum of searches by root"
  find
    | .inl r, ρ, e, v => (r₁.find r ρ e v).map .inl
    | .inr r, ρ, e, v => (r₂.find r ρ e v).map .inr
  find_sound {_ _ r ρ e v c} h := by
    cases r with
    | inl r =>
      obtain ⟨c₁, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inl (r₁.find_sound hf).1, (r₁.find_sound hf).2⟩
    | inr r =>
      obtain ⟨c₂, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inr (r₂.find_sound hf).1, (r₂.find_sound hf).2⟩
  requests ρ e :=
    let q₁ := r₁.requests ρ e
    let q₂ := r₂.requests ρ e
    ⟨fun
      | .inl r, v => (q₁.find r v).map .inl
      | .inr r, v => (q₂.find r v).map .inr⟩
  requests_eq ρ e r v := by
    cases r with
    | inl r => exact congrArg (Option.map Sum.inl) (r₁.requests_eq ρ e r v)
    | inr r => exact congrArg (Option.map Sum.inr) (r₂.requests_eq ρ e r v)
  findExact
    | .inl r, ρ, e, v => r₁.findExact r ρ e v
    | .inr r, ρ, e, v => r₂.findExact r ρ e v
  find_exact {_ _ r ρ e v} hx h c hc hadm := by
    cases r with
    | inl r =>
      cases c with
      | inl c => exact r₁.find_exact hx (Option.map_eq_none_iff.mp h) c (Sum.inl.inj hc) hadm
      | inr c => cases hc
    | inr r =>
      cases c with
      | inl c => cases hc
      | inr c => exact r₂.find_exact hx (Option.map_eq_none_iff.mp h) c (Sum.inr.inj hc) hadm
  abs
    | .inl r, ρ, e => (r₁.abs r ρ e).map .inl
    | .inr r, ρ, e => (r₂.abs r ρ e).map .inr
  abs_sound {_ _ r ρ e c} h := by
    cases r with
    | inl r =>
      obtain ⟨c₁, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inl (r₁.abs_sound hf).1, (r₁.abs_sound hf).2.1, (r₁.abs_sound hf).2.2⟩
    | inr r =>
      obtain ⟨c₂, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨congrArg Sum.inr (r₂.abs_sound hf).1, (r₂.abs_sound hf).2.1, (r₂.abs_sound hf).2.2⟩
  absExact
    | .inl r, ρ, e => r₁.absExact r ρ e
    | .inr r, ρ, e => r₂.absExact r ρ e
  abs_exact {_ _ r ρ e} hx h c hc hsc hall := by
    cases r with
    | inl r =>
      cases c with
      | inl c => exact r₁.abs_exact hx (Option.map_eq_none_iff.mp h) c (Sum.inl.inj hc) hsc hall
      | inr c => cases hc
    | inr r =>
      cases c with
      | inl c => cases hc
      | inr c => exact r₂.abs_exact hx (Option.map_eq_none_iff.mp h) c (Sum.inr.inj hc) hsc hall

/-- The roots of a sum table from the first library. -/
def Table.inlPart {R₁ R₂ : Type} (tbl : Table (R₁ ⊕ R₂)) : Table R₁ where
  names := tbl.names.filterMap Sum.getLeft?
  nodup := by
    have h := RootChecker.nodup_map_root_filterMap (Sum.inl : R₁ → R₁ ⊕ R₂) Sum.getLeft?
      (fun r c hr => by cases r <;> simp_all [Sum.getLeft?]) tbl.nodup
    exact List.Pairwise.of_map Sum.inl (fun _ _ hne heq => hne (congrArg Sum.inl heq)) h

theorem Table.mem_inlPart {R₁ R₂ : Type} {tbl : Table (R₁ ⊕ R₂)} {r : R₁} :
    r ∈ tbl.inlPart.names ↔ Sum.inl r ∈ tbl.names := by
  unfold Table.inlPart
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨r', hr', hg⟩
    cases r' with
    | inl r' => simp only [Sum.getLeft?_inl, Option.some.injEq] at hg; exact hg ▸ hr'
    | inr _ => simp at hg
  · intro h; exact ⟨_, h, rfl⟩

/-- Whether a sum table enables a root of the second library. -/
def Table.hasInr {R₁ R₂ : Type} (tbl : Table (R₁ ⊕ R₂)) : Bool :=
  tbl.names.any Sum.isRight

/-- **A checker of the first library, lifted to a sum** (a supplied checker keeps its statement over
the extended library, step A5): it reads the table's first-library roots; it knows the table only where the
table enables no root of the second library; its listing is not exact; its absence search is the
supplied checker's, over the table's first-library roots, never exact (step A4, T9: a checker for
one summand doesn't decide the sum's table). -/
def TableChecker.liftInl {L₁ L₂ : RuleLib} (ck : TableChecker L₁) : TableChecker (L₁.sum L₂) where
  check tbl ρ e v := (ck.check tbl.inlPart ρ e v).map .inl
  sound {_ _ tbl ρ e v c} h := by
    obtain ⟨c₁, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨Table.mem_inlPart.mp (ck.sound hc).1, (ck.sound hc).2⟩
  exactAt tbl ρ e v := !tbl.hasInr && ck.exactAt tbl.inlPart ρ e v
  exact_spec {_ _ tbl ρ e v} hx h c hc hadm := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    have hn : ck.check tbl.inlPart ρ e v = none := Option.map_eq_none_iff.mp h
    cases c with
    | inl c => exact ck.exact_spec hx.2 hn c (Table.mem_inlPart.mpr hc) hadm
    | inr c =>
      have : tbl.hasInr = true := List.any_eq_true.mpr ⟨_, hc, rfl⟩
      rw [hx.1] at this; cases this
  listAll tbl ρ e v := ((ck.check tbl.inlPart ρ e v).map Sum.inl).toList
  list_sound {_ _ tbl ρ e v c} h := by
    obtain ⟨c₁, hc, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    exact ⟨Table.mem_inlPart.mp (ck.sound hc).1, (ck.sound hc).2⟩
  listExact _ _ _ _ := false
  list_exact hx := absurd hx Bool.false_ne_true
  coherent h := congrArg Option.toList h
  absent tbl ρ e := (ck.absent tbl.inlPart ρ e).map .inl
  absent_sound {_ _ tbl ρ e c} h := by
    obtain ⟨c₁, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨Table.mem_inlPart.mp (ck.absent_sound hc).1, (ck.absent_sound hc).2.1,
      (ck.absent_sound hc).2.2⟩
  absentExact _ _ _ := false
  absent_exact hx := absurd hx Bool.false_ne_true

/-! ## R1.2: the query, its table, the specification derived from it (P2, P3, P4, A2) -/

open Cleap.Bridge.Graph (Binder) in
/-- **A query with one public binder of type `t`, as steps R1–R3 built it** (the pair route and
step M1's number route): the typing context of its program, the interface, the environment of its
body (read only off the interface), the body, the canonical realisation of its binder (from
`#logic_pair_source`, or one free number), and (step R2.4) the binder whose decoder the environment
reads, typed in the context, with B10's capability when the binder has it. It is turned into the
query the shell consumes by `NegQuery.ofBinder`. -/
structure BinderQuery (t a : Ty) where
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

/-- **A query over a public context `Γ`, as the negative request reads it** (step M2.2; Fable's
ruling 1 on M2, Q1): the typing context of its program, the interface, the environment of its body
(read only off the interface), the body, and what the shell consumes: a canonical valuation of the
domain at each input (`canon`, `canon_dom`), which reads a total input back (`canon_env`), and, where
the representation has B10's capability, the proof that every valuation of the domain has a total
input (`exhaustive`). How the canonical valuation is built (a realisation, binders on a selection)
is the constructor's business: `NegQuery.ofBinder` (one public binder), `NegQuery.ofNumSel` (a
selection of public numbers). -/
structure NegQuery (Γ : Ctx) (a : Ty) where
  S : TypingCtx
  X : Interface
  env : Nat → Valuation → Env Γ
  envReads : EnvReads X env
  body : Tm Γ a
  /-- The canonical valuation whose public binders are the input. -/
  canon : Inp Γ → Valuation
  canon_dom : ∀ u, Dom S X (canon u)
  canon_env : ∀ {u : Inp Γ}, Inp.Total u → env 0 (canon u) = Inp.env u
  /-- B10's capability, where the representation has it: every valuation of the domain has a total
  input. -/
  exhaustive : Option (PLift (∀ σ, Dom S X σ → ∀ u : Inp Γ, env 0 σ = Inp.env u → Inp.Total u))

namespace NegQuery

variable {Γ : Ctx} {a : Ty} (q : NegQuery Γ a)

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

/-! ### B10: the converse decoding law (C3) -/

/-- **C3**: with the capability, an input is total exactly when some valuation of the domain has
it. -/
theorem total_iff (ex : ∀ σ, q.dom σ → ∀ u : Inp Γ, q.env 0 σ = Inp.env u → Inp.Total u)
    (u : Inp Γ) : Inp.Total u ↔ ∃ σ, q.dom σ ∧ q.env 0 σ = Inp.env u :=
  ⟨fun hu => ⟨q.canon u, q.canon_dom u, q.canon_env hu⟩, fun ⟨σ, hσ, he⟩ => ex σ hσ u he⟩

/-- With the capability, no valuation of the domain has an input that is not total. -/
theorem noVal (ex : ∀ σ, q.dom σ → ∀ u : Inp Γ, q.env 0 σ = Inp.env u → Inp.Total u)
    {u : Inp Γ} (hu : ¬ Inp.Total u) : ¬ ∃ σ, q.dom σ ∧ q.env 0 σ = Inp.env u :=
  fun ⟨σ, hσ, he⟩ => hu (ex σ hσ u he)

end NegQuery

/-! ### One public binder (steps R1–R3, M1): the realisation gives the canonical valuation (P9) -/

namespace BinderQuery

variable {t a : Ty} (B : BinderQuery t a)

/-- **The canonical valuation** whose public binder is `u`. -/
def canon (u : Val t) : Valuation :=
  Valuation.ofRoots (B.real.asg (.cons u .nil) (Cleap.Bridge.PairEnvKit.base B.S))

/-- The canonical valuation is in the domain. -/
theorem canon_dom (u : Val t) : Dom B.S B.X (B.canon u) :=
  ⟨Cleap.Bridge.PairEnvKit.ok_ofRoots
      (B.real.asg_typed B.real_typed _ (Cleap.Bridge.PairEnvKit.rootsTyped_base B.S)),
    Cleap.Bridge.Graph.canonOn_ofRoots _ _⟩

/-- At a total input, the canonical valuation reads the input back. -/
theorem canon_env {u : Val t} (hu : Total u) : B.env 0 (B.canon u) = .cons u .nil := by
  have hle : Env.Le (.cons u .nil) (B.real.env (B.canon u)) :=
    B.real.le_env B.real_nodup (.cons u .nil) ⟨trivial, Derives.free⟩
      (Cleap.Bridge.PairEnvKit.base B.S) _ fun _ _ => rfl
  rw [B.env_real]
  revert hle
  generalize B.real.env (B.canon u) = E
  match E with
  | .cons w .nil => intro hle; rw [hu.le_eq (hle t .here)]; rfl

/-- **B10, the domain form**: with the capability, every valuation of the domain has a total
input. -/
theorem total_of_dom (ex : B.b.Exhaustive) {σ : Valuation} (hσ : Dom B.S B.X σ) (u : Val t)
    (he : B.env 0 σ = .cons u .nil) : Total u := by
  rw [B.env_dec σ] at he
  cases he
  exact ex.dec_total B.typed hσ.1

end BinderQuery

/-- **A query with one public binder** (steps R1–R3, M1), as the shell consumes it: the canonical
valuation from the realisation, B10's capability from the binder's. -/
def NegQuery.ofBinder {t a : Ty} (B : BinderQuery t a) : NegQuery [t] a where
  S := B.S
  X := B.X
  env := B.env
  envReads := B.envReads
  body := B.body
  canon := B.canon
  canon_dom := B.canon_dom
  canon_env := B.canon_env
  exhaustive := B.exhaustive.map fun ex => ⟨fun _ hσ u he => B.total_of_dom ex.down hσ u he⟩

/-- B10 for a query with one public binder, from the binder's capability. -/
theorem NegQuery.ofBinder_exhaustive {t a : Ty} (B : BinderQuery t a) (ex : B.b.Exhaustive) :
    ∀ σ, (NegQuery.ofBinder B).dom σ → ∀ u : Inp [t],
      (NegQuery.ofBinder B).env 0 σ = Inp.env u → Inp.Total u :=
  fun _ hσ u he => B.total_of_dom ex hσ u he

/-! ### A selection of public numbers (step M2.2; Fable's ruling 1 on M2, Q2)

The number route's selection names the public binders, their roots and their positions; the opened
body is indexed by the selection's context. The query is built from them alone: the environment is
the positive side's (`envOf σ (NumSel.holes ns .nil)`, so both sides read one graph record, N9), the
canonical valuation puts each public value on its root (`Binders.setAll`), and B10 holds by A5
(`NumSel.decode_total`). Where a private binder stands among the public ones decides nothing: only
the selection and the opened body are read (N6). -/

open Cleap.Bridge.Graph (Sel NumSel Binders PEnvTotal ifaceN) in
/-- The public values of an environment of a selection's context, in source order, and the
environment below them: the inverse of `Sel.extend` (`Sel.extend_split`). -/
def Sel.split : (s : Sel) → {Δ : Ctx} → Env (Sel.ctx s Δ) → Sel.PEnv s × Env Δ
  | [], _, ρ => ((), ρ)
  | _ :: s, _, ρ => ((Env.hd (Sel.split s ρ).2, (Sel.split s ρ).1), Env.tl (Sel.split s ρ).2)
where
  /-- The first value of an environment. -/
  Env.hd {b : Ty} {Δ : Ctx} : Env (b :: Δ) → Val b
    | .cons v _ => v
  /-- The environment below the first value. -/
  Env.tl {b : Ty} {Δ : Ctx} : Env (b :: Δ) → Env Δ
    | .cons _ ρ => ρ

open Cleap.Bridge.Graph (Sel) in
theorem Sel.extend_split : ∀ (s : Sel) {Δ : Ctx} (ρ : Env (Sel.ctx s Δ)),
    Sel.extend s (Sel.split s ρ).1 (Sel.split s ρ).2 = ρ
  | [], _, _ => rfl
  | _ :: s, _, ρ => by
    show Sel.extend s (Sel.split s ρ).1
      (.cons (Sel.split.Env.hd (Sel.split s ρ).2) (Sel.split.Env.tl (Sel.split s ρ).2)) = ρ
    have h : ∀ {b : Ty} {Δ : Ctx} (e : Env (b :: Δ)),
        Env.cons (Sel.split.Env.hd e) (Sel.split.Env.tl e) = e := fun e => by cases e; rfl
    rw [h]; exact Sel.extend_split s ρ

open Cleap.Bridge.Graph (Sel PEnvTotal) in
theorem Sel.envTotal_extend : ∀ (s : Sel) {Δ : Ctx} (us : Sel.PEnv s) (ρ : Env Δ),
    EnvTotal (Sel.extend s us ρ) ↔ PEnvTotal s us ∧ EnvTotal ρ
  | [], _, _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _ :: s, _, (u, us), ρ => by
    show EnvTotal (Sel.extend s us (.cons u ρ)) ↔ (Total u ∧ PEnvTotal s us) ∧ EnvTotal ρ
    rw [Sel.envTotal_extend s us (.cons u ρ)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem Env.nil_eq : ∀ ρ : Env [], ρ = .nil
  | .nil => rfl

open Cleap.Bridge.Graph (Sel NumSel Binders PEnvTotal ifaceN) in
open Cleap.Bridge.PairComplete (envOf) in
/-- **A query over a selection of public numbers** (Q2): the context, the selection, the opened
body, the roots' typing and their distinctness, as the number route's `#logic_graph` emits them. -/
def NegQuery.ofNumSel {a : Ty} (S : TypingCtx) (ns : NumSel)
    (body : Tm (Sel.ctx (NumSel.sel ns) []) a)
    (hT : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) (hN : (NumSel.roots ns).Nodup) :
    NegQuery (Sel.ctx (NumSel.sel ns) []) a where
  S := S
  X := ifaceN ns
  env := fun _ σ => envOf σ (NumSel.holes ns .nil)
  envReads := Cleap.Bridge.Graph.NumSel.envReads ns
  body := body
  canon u := Valuation.ofRoots (Binders.setAll (Cleap.Bridge.PairEnvKit.base S) _
    (Cleap.Bridge.Graph.NumSel.binders ns) (Sel.split _ (Inp.env u)).1)
  canon_dom _ := Binders.dom_setAll _ _ _ _ (Cleap.Bridge.Graph.NumSel.typed_binders hT)
  canon_env {u} hu := by
    have ht : EnvTotal (Sel.extend _ (Sel.split _ (Inp.env u)).1 (Sel.split _ (Inp.env u)).2) := by
      rw [Sel.extend_split]; exact (Inp.total_iff u).mp hu
    show envOf _ (NumSel.holes ns .nil) = Inp.env u
    rw [Cleap.Bridge.Graph.NumSel.env_binders, Binders.dec_setAll _ _ _ _
      (Cleap.Bridge.Graph.NumSel.disjoint_binders hN) ((Sel.envTotal_extend _ _ _).mp ht).1,
      ← Env.nil_eq (Sel.split _ (Inp.env u)).2, Sel.extend_split]
  exhaustive := some ⟨fun σ hσ u he => by
    have hp := Cleap.Bridge.Graph.NumSel.decode_total hσ.1 hT
    have he' : Sel.extend _ (Binders.dec _ (Cleap.Bridge.Graph.NumSel.binders ns) σ) .nil = Inp.env u :=
      (Cleap.Bridge.Graph.NumSel.env_binders ns σ).symm.trans he
    exact (Inp.total_iff u).mpr (he' ▸ (Sel.envTotal_extend _ _ _).mpr ⟨hp, trivial⟩)⟩

/-! ## R1.3: request, run report, answer (P5–P10, A3) -/

/-- **A negative request** about the query's body: an input, an observation (total, by its type),
optionally a direct refutation of the graph at the input, proved independently of the rules, and
(step R2, B4) whether every enabled rule that applies is to be listed. -/
structure Request {Γ : Ctx} {a : Ty} (body : Tm Γ a) where
  input : Inp Γ
  v : Val a
  obs : Total v
  direct : Option (PLift (¬ Derives (Inp.env input) body v)) := none
  listAll : Bool := false

/-- A request whose observation's totality is decided (`isTotal`), so a client writes values only. -/
def Request.make {Γ : Ctx} {a : Ty} {body : Tm Γ a} (input : Inp Γ) (v : Val a)
    (h : isTotal v = true := by first | exact isTotal_ofNat _ | rfl)
    (direct : Option (PLift (¬ Derives (Inp.env input) body v)) := none)
    (listAll : Bool := false) : Request body :=
  ⟨input, v, (isTotal_iff v).mp h, direct, listAll⟩

/-- **The value request** (step R3, Q1): is `v` an output at `input`? Its output is decided total
(`isTotal`), so a client writes values only. -/
abbrev Request.value {Γ : Ctx} {a : Ty} {body : Tm Γ a} (input : Inp Γ) (v : Val a)
    (h : isTotal v = true := by first | exact isTotal_ofNat _ | rfl)
    (direct : Option (PLift (¬ Derives (Inp.env input) body v)) := none)
    (listAll : Bool := false) : Request body :=
  Request.make input v h direct listAll

/-- **A witness that the body has a result at an input** (step R3, Q5, P4): a concrete total value
and its derivation there. An existential in `Prop` is not a reply. -/
structure Witness {Γ : Ctx} {a : Ty} (body : Tm Γ a) (input : Inp Γ) where
  v : Val a
  total : Total v
  mem : Derives (Inp.env input) body v

/-- The selection law that made a witness (step M6.4, X5): for one private unknown, or for two that no
guard relates (`Cleap.Bridge.WitnessLaw.law`). -/
inductive SelectionLaw where
  | oneUnknown
  | twoUnknowns
  /-- The least numbers that satisfy the guards (step M7.2), outermost binder first. -/
  | leastNumbers (unknowns : List Nat)
  /-- Numbers raised until the guards hold, where a guard pushes up two unknowns: what it lacks is shared between
  them, each way tried in turn (step M8.3), outermost binder first. -/
  | sharedNumbers (unknowns : List Nat)
  deriving DecidableEq, Repr

/-- Where a positive reply's witness came from (Q5; step R4, S9): supplied with the request, or
generated from a source-level selection law (`Cleap.Bridge.WitnessLaw`), named by the witness itself
(step M6.4, X5). A witness found by a round
would carry its representation in that round; no round finds one yet, and eventual coverage is
never a provenance. -/
inductive Provenance where
  | supplied
  | generated (law : SelectionLaw := .oneUnknown)
  deriving DecidableEq, Repr

/-- **A generated witness**: a checked witness with the law that made it (step M6.4, X5). -/
structure GenWitness {Γ : Ctx} {a : Ty} (body : Tm Γ a) (input : Inp Γ) extends Witness body input where
  law : SelectionLaw

/-- **A source of generated witnesses** for a body (step R4, S8): at each input, a checked witness
with its law, or nothing. -/
abbrev WitnessSource {Γ : Ctx} {a : Ty} (body : Tm Γ a) : Type :=
  (input : Inp Γ) → Option (GenWitness body input)

/-- The source that generates nothing (the default: only supplied witnesses). -/
def WitnessSource.none {Γ : Ctx} {a : Ty} {body : Tm Γ a} : WitnessSource body := fun _ => Option.none

/-! ### A member for a requested value (step M6.1, X1) -/

/-- **The value reached with given private unknowns** (step M6.1): the unknowns, outermost binder
first, are the numbers of the leading `let x := free` binders, and the rest derives the value. -/
def Reaches : (us : List Nat) → {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop
  | [], _, _, ρ, e, v => Derives ρ e v
  | u :: us, _, _, ρ, .let_ (a := .nat) .free body, v => Reaches us (.cons (.ofNat u) ρ) body v
  | _ :: _, _, _, _, _, _ => False

/-- A value reached with some unknowns is a result. -/
theorem Reaches.derives {us : List Nat} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
    Reaches us ρ e v → Derives ρ e v := by
  fun_induction Reaches us ρ e v with
  | case1 => exact id
  | case2 _ _ _ _ _ ih => exact fun h => .let_ .free (ih h)
  | case3 => exact False.elim

/-- **A member of a value's preimages** (step M6.1, X1): the private unknowns as numbers, with the
derivation of the value there. Evidence that the value is a result. For a term with choices, also the path
of the alternative that gives it (step M7.3, X11; `Alts.alts`), with the same derivation there. -/
structure Member {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  unknowns : List Nat
  reach : Reaches unknowns ρ e v
  path : List Bool := []
  along : path = [] ∨ ∃ p ∈ Cleap.Bridge.Alts.alts e, p.1 = path ∧ Reaches unknowns ρ p.2 v := by exact .inl rfl

/-- **A source of members** for a body: at each input and value, a member or nothing. Nothing says
nothing about the value. -/
abbrev MemberSource {Γ : Ctx} {a : Ty} (body : Tm Γ a) : Type :=
  (input : Inp Γ) → (v : Val a) → Option (Member (Inp.env input) body v)

/-- The source that finds no member (the default). -/
def MemberSource.none {Γ : Ctx} {a : Ty} {body : Tm Γ a} : MemberSource body :=
  fun _ _ => Option.none

/-- **The absence request** (step R3, Q1): is there any total output at `input`? It has no output
field; it may carry a witness (Q5), checked by its type. -/
structure AnyRequest {Γ : Ctx} {a : Ty} (body : Tm Γ a) where
  input : Inp Γ
  witness : Option (Witness body input) := none

/-- The absence request at `input`, optionally with a witness that it has a result (Q1). -/
abbrev Request.any {Γ : Ctx} {a : Ty} {body : Tm Γ a} (input : Inp Γ)
    (witness : Option (Witness body input) := none) : AnyRequest body :=
  ⟨input, witness⟩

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

/-! ### The shell common to both requests (Fable's ruling 1 on R3, P1)

Both requests are answered by one shell, generic in the payload at a valuation `E ρ`: the reply at
the canonical valuation of a total input, or `unattainable`; the run's cuts beside it. Domain
failure, the payload (which says whether a certificate was found) and the cuts are three things
apart (Q4), stated once. Only the payload (`Explained`, `AnyExplained`) and its status differ per
request. -/

/-- **The outcome of a request** (P9; step R2, B11; step R3, P1): a payload at a valuation of the
domain whose input is the request's; or `unattainable`, where the input is not total, with (when the
binder has B10's capability) the proof that no valuation of the domain has it. -/
inductive OutcomeG {Γ : Ctx} {a : Ty} (q : NegQuery Γ a) (input : Inp Γ) (E : Valuation → Type) : Type where
  | at (ρ : Valuation) (hρ : q.dom ρ) (hin : q.env 0 ρ = Inp.env input) (r : E ρ)
  | unattainable (h : ¬ Inp.Total input)
      (noVal : Option (PLift (¬ ∃ σ, q.dom σ ∧ q.env 0 σ = Inp.env input)))

/-- **The answer to a request from one run** (P5, P6): the run's cuts, equal to the report's by
type, beside the outcome. -/
structure AnswerG {Γ : Ctx} {a : Ty} (q : NegQuery Γ a) (input : Inp Γ) (E : Valuation → Type) {α : Type}
    (β : Type) [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}
    (rep : RunReport q.S P) where
  cuts : List CutEvent
  cuts_eq : cuts = rep.cuts β
  outcome : OutcomeG q input E

section Shell

variable {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} {E : Valuation → Type}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **Every cut of an answer is an event of the reported round** (P6, T2), for any answer, however
built: its cuts are the report's by its type. -/
theorem AnswerG.cuts_stage {rep : RunReport q.S P} (ans : AnswerG q input E β rep) {e : CutEvent}
    (h : e ∈ ans.cuts) : e.stage = rep.j :=
  rep.cuts_stage (ans.cuts_eq ▸ h)

variable (q input E) in
/-- **The reply from one run** (P5): the report's cuts; the payload `f` at the canonical valuation of
a total input, else `unattainable` (with B10's proof when the binder has the capability).

**The outcome does not depend on the round** (B13; `replyG_outcome_round`): it comes from the
payload at the input, and the round supplies only the cuts, shown beside it. -/
def replyG (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ) (rep : RunReport q.S P) :
    AnswerG q input E β rep where
  cuts := rep.cuts β
  cuts_eq := rfl
  outcome :=
    if hu : Inp.Total input then
      .at (q.canon input) (q.canon_dom input) (q.canon_env hu) (f _ (q.canon_env hu))
    else .unattainable hu (q.exhaustive.map fun ex => ⟨q.noVal ex.down hu⟩)

variable (f : ∀ ρ, q.env 0 ρ = Inp.env input → E ρ)

/-- **A3, the cuts**: the reply's cuts are the reported round's, each at its stage (T2). -/
theorem replyG_cuts (rep : RunReport q.S P) :
    (replyG q input E f rep).cuts = rep.cuts β ∧
      ∀ e ∈ (replyG q input E f rep).cuts, e.stage = rep.j :=
  ⟨rfl, fun _ h => rep.cuts_stage h⟩

/-- **The outcome does not depend on the round** (R1, B13): two reports, one outcome. -/
theorem replyG_outcome_round (rep rep' : RunReport q.S P) :
    (replyG (β := β) q input E f rep).outcome = (replyG (β := β) q input E f rep').outcome :=
  rfl

/-- **Unattainable exactly at an input that is not total** (P9; Q4, the domain failure). -/
theorem replyG_unattainable_iff (rep : RunReport q.S P) :
    (∃ h n, (replyG q input E f rep).outcome = .unattainable h n) ↔ ¬ Inp.Total input := by
  unfold replyG
  by_cases hu : Inp.Total input <;> simp [hu]

/-- **B11**: an unattainable outcome says "no valuation of the domain has this input" exactly when
the binder has the capability. -/
theorem replyG_noVal (rep : RunReport q.S P) (hu : ¬ Inp.Total input) :
    (replyG q input E f rep).outcome =
      .unattainable hu (q.exhaustive.map fun ex => ⟨q.noVal ex.down hu⟩) := by
  unfold replyG
  simp [hu]

end Shell

/-- **The status of a payload** (a function of it, not stored): what a user reads, without proofs. -/
class HasStatus (E : Valuation → Type) (S : outParam Type) where
  status : {ρ : Valuation} → E ρ → S
  /-- The status of an input that no valuation of the domain has. -/
  unattainable : S
  /-- The status of an input that is not total, where the binder lacks B10's capability. -/
  notTotal : S

/-- The status of an outcome. -/
def OutcomeG.status {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} {E : Valuation → Type} {S : Type}
    [HasStatus E S] : OutcomeG q input E → S
  | .at _ _ _ r => HasStatus.status r
  | .unattainable _ (some _) => HasStatus.unattainable E
  | .unattainable _ none => HasStatus.notTotal E

section Answer

variable {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery Γ a) (tbl : Table L.Root)
  (req : Request q.body)

/-- **What explains a reply** (A3, P7, P8; step R2, B7, B8), by its conclusion and the checker's
knowledge: a certified reply's root is the root of the checked tree; an excluded reply is returned
only where the checker returned nothing, and, when it is exact, no rule of the table applies;
"no rule applies" only with exact knowledge; "no certificate found" only where the knowledge is not
supplied and the checker returned nothing. -/
def Explains (know : Knowledge) (tree : Option L.Cert) (ρ : Valuation) :
    NegReply (q.spec L tbl) (q.rules L tbl) ρ req.v → Prop
  | .certified n _ _ => ∃ c, tree = some c ∧ L.root c = n.1
  | .excluded _ _ => ck.check tbl (Inp.env req.input) q.body req.v = none ∧
      (know = .exact → ∀ r, ¬ (q.rules L tbl).holds r ρ req.v)
  | .unanswered (.noRule _) => know = .exact
  | .unanswered .noCertificate =>
      know = .notSupplied ∧ ck.check tbl (Inp.env req.input) q.body req.v = none

/-- **A reply with its explanation** (B7: conclusion and knowledge as two fields; B14: the checked
trees as data, so the printed explanation is a function of them). -/
structure Explained (ρ : Valuation) where
  /-- The conclusion: what is proved about the request. -/
  reply : NegReply (q.spec L tbl) (q.rules L tbl) ρ req.v
  /-- The checker's knowledge. -/
  know : Knowledge
  know_spec : know = .exact → ck.exactAt tbl (Inp.env req.input) q.body req.v = true
  /-- The checked tree of a certified reply. -/
  tree : Option L.Cert
  tree_spec : ∀ c, tree = some c →
    L.root c ∈ tbl.names ∧ L.Adm c (Inp.env req.input) q.body req.v
  /-- On request (B4): every enabled root that applies, one checked tree each. -/
  all : List L.Cert
  all_spec : ∀ c ∈ all, L.root c ∈ tbl.names ∧ L.Adm c (Inp.env req.input) q.body req.v
  /-- **C2 carried to the reply**: where the listing was asked for and the checker's listing is
  exact, a root is listed iff it is enabled and applies; else the listing is labelled inexact. -/
  all_exact : req.listAll = true → ck.listExact tbl (Inp.env req.input) q.body req.v = true → ∀ r,
    r ∈ all.map L.root ↔ r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c (Inp.env req.input) q.body req.v
  explains : Explains ck q tbl req know tree ρ reply
  /-- **A member** (step M6.1, X1): private unknowns at which the requested value is the result. It is
  independent of the table's rules, so it stands beside a conclusion about them
  (`replyAt_member`: then the conclusion certifies and excludes nothing). -/
  member : Option (Member (Inp.env req.input) q.body req.v) := none

/-- **The outcome of a value request**: the shell at its payload `Explained`. -/
abbrev Outcome : Type := OutcomeG q req.input (Explained ck q tbl req)

/-- **The answer to a value request from one run**: the shell at its payload `Explained`. -/
abbrev Answer {α : Type} (β : Type) [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} (rep : RunReport q.S P) : Type :=
  AnswerG q req.input (Explained ck q tbl req) β rep

/-- The listing a request asks for (B4). -/
def listing : List L.Cert :=
  if req.listAll then ck.listAll tbl (Inp.env req.input) q.body req.v else []

theorem listing_spec : ∀ c ∈ listing ck q tbl req,
    L.root c ∈ tbl.names ∧ L.Adm c (Inp.env req.input) q.body req.v := by
  intro c hc
  unfold listing at hc
  split at hc
  · exact ck.list_sound hc
  · cases hc

/-- **The listing is exact where it was asked for and the checker's listing is exact** (C2). -/
theorem listing_exact (ha : req.listAll = true)
    (hx : ck.listExact tbl (Inp.env req.input) q.body req.v = true) (r : L.Root) :
    r ∈ (listing ck q tbl req).map L.root ↔
      r ∈ tbl.names ∧ ∃ c, L.root c = r ∧ L.Adm c (Inp.env req.input) q.body req.v := by
  unfold listing
  rw [ite_eq_left ha]
  exact ck.list_exact hx

/-- **The reply at a valuation whose input is the request's** (P7, P8; step R2, B8): certified where
the table checker returns a tree; else, with exact knowledge, the direct refutation if supplied
(labelled `excluded`, no rule applies) or "no rule applies"; with knowledge not supplied, the direct
refutation if supplied ("output excluded, rule applicability unknown") or "no certificate found". -/
def replyRules (ρ : Valuation) (hin : q.env 0 ρ = Inp.env req.input) : Explained ck q tbl req ρ :=
  match h : ck.check tbl (Inp.env req.input) q.body req.v with
  | some c =>
    { reply := .certified ⟨L.root c, (ck.sound h).1⟩ req.obs
        ⟨c, rfl, show L.Adm c (q.env 0 ρ) q.body req.v by rw [hin]; exact (ck.sound h).2⟩
      know := if ck.exactAt tbl (Inp.env req.input) q.body req.v then .exact else .notSupplied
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
    if hx : ck.exactAt tbl (Inp.env req.input) q.body req.v = true then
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

/-- **The reply at a valuation**: the source's member beside the rules' conclusion (`replyRules`). The
member is a separate field, so reading it runs no rule search (step M6.1, X1: the decision that gives
the member comes first). -/
def replyAt (ρ : Valuation) (hin : q.env 0 ρ = Inp.env req.input) (gen : MemberSource q.body := .none) :
    Explained ck q tbl req ρ :=
  { replyRules ck q tbl req ρ hin with member := gen req.input req.v }

/-- **The reply** to a value request from one run (P5): the shell (`replyG`) at `replyAt`, with an
explicit source of members (none by default). -/
def reply {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} (rep : RunReport q.S P) (gen : MemberSource q.body := .none) :
    Answer ck q tbl req β rep :=
  replyG q req.input (Explained ck q tbl req) (fun ρ hin => replyAt ck q tbl req ρ hin gen) rep

end Answer

/-! ## A3: what an answer establishes -/

section A3

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {req : Request q.body} {ρ : Valuation}

/-- **A certified outcome answers** (A3, P9, P10): the run of the table relates the observation to
the valuation, and the result is witnessed there (a valuation of the domain satisfying it). -/
theorem certified_rel (hρ : q.dom ρ) {n : {n // n ∈ tbl.names}}
    (h : (q.rules L tbl).holds n ρ req.v) :
    (q.run L tbl).rel req.v ρ ∧
      Nonempty (KicsLean.Complement.Witness (q.spec L tbl) ⟨req.v, 0, fun σ => (q.spec L tbl).negEv σ req.v, Option.none⟩) :=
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
    ¬ (q.spec L tbl).graph ρ req.v ∧ ck.check tbl (Inp.env req.input) q.body req.v = none :=
  ⟨hg, hex.1⟩

/-- **"No rule applies" is true**, and comes from exact knowledge (A3, P7). -/
theorem noRule_true {know tree} {h} (hex : Explains ck q tbl req know tree ρ (.unanswered (.noRule h))) :
    know = .exact ∧ ¬ (q.spec L tbl).negEv ρ req.v :=
  ⟨hex, fun ⟨c, hn, hr⟩ => h ⟨L.root c, hn⟩ ⟨c, rfl, hr⟩⟩

/-- **"No certificate found" is true of this checker at this input**, and comes from knowledge not
supplied (A3, P7). -/
theorem noCertificate_true {know tree} (hex : Explains ck q tbl req know tree ρ (.unanswered .noCertificate)) :
    know = .notSupplied ∧ ck.check tbl (Inp.env req.input) q.body req.v = none :=
  hex

/-- **A member is never beside an exclusion** (step M6.1): where an explained reply carries a member,
its conclusion is `unanswered`: neither certified nor excluded. -/
theorem Explained.member_unanswered (r : Explained ck q tbl req ρ)
    (hin : q.env 0 ρ = Inp.env req.input) {m : Member (Inp.env req.input) q.body req.v}
    (_ : r.member = some m) : ∃ why, r.reply = .unanswered why := by
  have hd : Derives (q.env 0 ρ) q.body req.v := by rw [hin]; exact m.reach.derives
  have hg : (q.spec L tbl).graph ρ req.v := ⟨req.obs, hd⟩
  cases hr : r.reply with
  | certified n hv h =>
    exact ((q.spec L tbl).negEv_excl ρ req.v hv ((q.rules L tbl).sound n ρ req.v h) hg).elim
  | excluded hv hn => exact (hn hg).elim
  | unanswered why => exact ⟨why, rfl⟩

end A3


/-! ## The status of an outcome, and its rendering (a function of the outcome, not stored) -/

/-- **The listing a user reads** (B4, C2): not asked for; asked for, from an exact listing (a root
is listed iff it applies); or asked for, from a listing that is sound but not exact (inexact). -/
inductive Listing (C : Type) where
  | notAsked
  | exact (all : List C)
  | inexact (all : List C)
  deriving DecidableEq, Repr

/-- **Z2 (step A5): what a reply says where its checker is not exact here**: the checker used, and
the enabled roots whose search lacks exactness at this input (`none` where the checker does not
report them root by root). Taken from `TableChecker.name` and `gaps`/`absGaps`, so from the same
decisions as the status (`gaps_spec`). -/
structure Gaps (R : Type) where
  checker : String
  roots : Option (List R)
  deriving DecidableEq, Repr

/-- The text of the searches inexact here (Z2): "no certificate found" is never "satisfiable". -/
def Gaps.render {R : Type} (label : R → String) (g : Gaps R) : String :=
  let which := match g.roots with
    | some [] => "none listed"
    | some rs => ", ".intercalate (rs.map label)
    | none => "not reported by the checker"
  s!"searches of the table not exact at this input: {which} (checker: {g.checker})"

/-- Z2: "no certificate found" never reads as "the input has a result". -/
def noRefutationNote : String :=
  "not finding a certificate does not mean the input has a result"

/-- What a user reads of an outcome, without its proofs: the conclusion, and for a certified reply
the checked tree and, on request, all trees (B4), labelled by the listing's exactness. Where the
checker is not exact here, the reply names the searches inexact at this input (step A5, Z2). -/
inductive Status (C R : Type) where
  /-- The value is a result, with a member of its preimages: the value, and the private unknowns,
  outermost binder first (step M6.1, X1). -/
  | hasResult (v : Nat) (unknowns : List Nat)
  | certified (tree : C) (all : Listing C)
  | excluded
  | excludedUnknown (gaps : Gaps R)
  | noRule
  | noCertificate (gaps : Gaps R)
  | unattainable
  | notTotal
  deriving DecidableEq, Repr

section Status

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {req : Request q.body}

/-- The first tree of each root, in order (step R4.6, S11): `seen` holds the roots already kept. -/
def firstPerRoot {C R : Type} [DecidableEq R] (root : C → R) (seen : List R) : List C → List C
  | [] => []
  | c :: cs => if root c ∈ seen then firstPerRoot root seen cs
    else c :: firstPerRoot root (root c :: seen) cs

/-- **S11**: the kept trees have no two roots alike, and none already seen. -/
theorem firstPerRoot_nodup {C R : Type} [DecidableEq R] (root : C → R) :
    ∀ (cs : List C) (seen : List R),
      ((firstPerRoot root seen cs).map root).Nodup ∧ ∀ c ∈ firstPerRoot root seen cs, root c ∉ seen
  | [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | c :: cs, seen => by
    unfold firstPerRoot
    by_cases h : root c ∈ seen
    · simp only [h, ite_true]; exact firstPerRoot_nodup root cs seen
    · simp only [h, ite_false]
      obtain ⟨hn, hs⟩ := firstPerRoot_nodup root cs (root c :: seen)
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩, fun d hd => ?_⟩
      · obtain ⟨d, hd, hdr⟩ := List.mem_map.mp hm
        exact hs d hd (hdr ▸ List.mem_cons_self ..)
      · cases hd with
        | head => exact h
        | tail _ hd => exact fun hm => hs d hd (List.mem_cons_of_mem _ hm)

/-- **S11**: the kept roots are the listed roots not already seen (the root set is preserved). -/
theorem firstPerRoot_roots {C R : Type} [DecidableEq R] (root : C → R) :
    ∀ (cs : List C) (seen : List R) (r : R),
      r ∈ (firstPerRoot root seen cs).map root ↔ r ∈ cs.map root ∧ r ∉ seen
  | [], _, r => by simp [firstPerRoot]
  | c :: cs, seen, r => by
    unfold firstPerRoot
    by_cases h : root c ∈ seen
    · simp only [h, ite_true, firstPerRoot_roots root cs seen r, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd h h2
        · exact ⟨h1, h2⟩
    · simp only [h, ite_false, List.map_cons, List.mem_cons, firstPerRoot_roots root cs _ r]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · subst h1; exact ⟨.inl rfl, h⟩
        · exact ⟨.inr h1, fun hm => h2 (.inr hm)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact .inl h1
        · by_cases hr : r = root c
          · exact .inl hr
          · exact .inr ⟨h1, fun hm => hm.elim hr h2⟩

/-- The label of a listing, from whether it was asked for and whether the checker's listing is
exact (`Explained.all_exact`). Since step R4.6 (S11) it keeps the first tree of each root, so a
listing shows one explanation per root in the status itself, not only in the renderer. -/
def listingOf {C R : Type} [DecidableEq R] (root : C → R) (asked exact : Bool) (all : List C) :
    Listing C :=
  let one := firstPerRoot root [] all
  if asked then (if exact then .exact one else .inexact one) else .notAsked

/-- The status of the rules' conclusion. -/
def Explained.ruleStatus {ρ : Valuation} (r : Explained ck q tbl req ρ) : Status L.Cert L.Root :=
  let g : Gaps L.Root := ⟨ck.name, ck.gaps tbl (Inp.env req.input) q.body req.v⟩
  match r.reply, r.tree, r.know with
  | .certified _ _ _, some c, _ => .certified c (listingOf L.root req.listAll (ck.listExact tbl (Inp.env req.input) q.body req.v) r.all)
  | .certified _ _ _, none, _ => .noCertificate g
  | .excluded _ _, _, .exact => .excluded
  | .excluded _ _, _, .notSupplied => .excludedUnknown g
  | .unanswered (.noRule _), _, _ => .noRule
  | .unanswered .noCertificate, _, _ => .noCertificate g

/-- **The status of a value reply**: a member where there is one (step M6.1, X1: read first, so the
rules are not searched), else the rules' conclusion. -/
def Explained.status {ρ : Valuation} (r : Explained ck q tbl req ρ) : Status L.Cert L.Root :=
  match r.member with
  | some m => .hasResult (req.v.num?.getD 0) m.unknowns
  | none => r.ruleStatus

instance : HasStatus (Explained ck q tbl req) (Status L.Cert L.Root) where
  status r := r.status
  unattainable := .unattainable
  notTotal := .notTotal

/-- The roots a tree uses below its top that the table does not enable (B3). -/
def libraryUses (L : RuleLib) (names : List L.Root) (c : L.Cert) : List L.Root :=
  ((L.roots c).drop 1).filter (· ∉ names) |>.eraseDups

/-- Private unknowns with their numbers, by the names given (outermost binder first). -/
def numbersText (names : List String) (us : List Nat) : String :=
  let one (p : Nat × Nat) : String := s!"{names[p.2]?.getD s!"unknown {p.2 + 1}"} = {p.1}"
  match (us.zipIdx.map one).reverse with
  | [] => "no private unknown"
  | [x] => x
  | x :: xs => s!"{", ".intercalate xs.reverse} and {x}"

/-- The text of a member's private unknowns, nothing where there are none. -/
def unknownsText (names : List String) (us : List Nat) : String :=
  if us.isEmpty then "" else s!", with {numbersText names us}"

/-- **The text of a status** (B9: a certified reply is worded from its scheme's scope; B3: library
rules used in a subproof are named; step M6.4, X5: a member is worded by its unknowns, named by
`privs`, outermost binder first). -/
def Status.render (L : RuleLib) (names : List L.Root) (st : Status L.Cert L.Root)
    (privs : List String := []) : String :=
  match st with
  | .hasResult v us => s!"has a result: {v}{unknownsText privs us} (checked: every guard holds there, \
      and the result is the requested value)"
  | .certified c all =>
    let r := L.root c
    let what := match L.scope c with
      | .noResult => "no result at this input"
      | .valueExcluded => "this value is excluded"
    let uses := libraryUses L names c
    let usesTxt := if uses.isEmpty then "" else
      s!"; uses library rules not enabled at the root: {", ".intercalate (uses.map L.label)} (a table selects roots; subproofs come from the library)"
    -- Q9, S11: one line per root; the status already keeps one tree per root (`listingOf`).
    let labels (cs : List L.Cert) : String :=
      if cs.isEmpty then "none" else ", ".intercalate (cs.map (L.label ∘ L.root))
    let allTxt := match all with
      | .notAsked => ""
      | .exact cs => s!"\nrules of the table that apply (exact listing): {labels cs}"
      | .inexact cs =>
        s!"\nrules of the table found to apply (inexact listing: the checker's listing is not exact, other rules may apply): {labels cs}"
    s!"certified: {what}, by the rule {L.label r} (tree {L.text c}; witnessed at the canonical valuation of the input){usesTxt}{allTxt}"
  | .excluded => "excluded: a direct refutation of the graph, proved independently; no rule of the table applies, so it is not a certified answer"
  | .excludedUnknown g => s!"excluded: output excluded by a direct refutation, proved independently; rule applicability unknown (the checker's knowledge of the table is not supplied)\n{g.render L.label}"
  | .noRule => "unanswered: no rule of the table applies (the checker is exact for the table at this input)"
  | .noCertificate g => s!"unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)\n{g.render L.label}; {noRefutationNote}"
  | .unattainable => "unattainable: no valuation of the domain has this input"
  | .notTotal => "unattainable: the input is not total; nothing is offered"

/-- The text of a cut event. -/
def renderCut (e : CutEvent) : String :=
  let cause := match e.cause with
    | .fuel => "fuel"
    | .budget => "budget"
  s!"{cause} cut at stage {e.stage}"

end Status

/-! ## R3.1, R3.2: the absence request (Fable's ruling 1 on R3, P3, P4, P5)

The absence request is answered from the value-free absence search alone (`TableChecker.absent`,
roots of scope *no result*), so a success about one value never ends it (Q3); a supplied witness
comes first (Q5). A certified absence converts to a certified answer to every value request at the
same input, with the same tree and cuts (Q2, A1); there is no conversion the other way. -/

/-- **A certified absence** (Q3, P3): an enabled root of scope *no result*, with a certificate
admissible at every value. -/
structure Absent (L : RuleLib) (tbl : Table L.Root) {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) where
  c : L.Cert
  enabled : L.root c ∈ tbl.names
  scope : L.scope c = .noResult
  adm : ∀ v, L.Adm c ρ e v

section Absent

variable {L : RuleLib} {tbl : Table L.Root}

/-- **A certified absence excludes every total output** (P3: through the scope's law `noResult`). -/
theorem Absent.excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (A : Absent L tbl ρ e) :
    Cleap.Bridge.AbsRules.Excl ρ e :=
  L.noResult A.scope (A.adm .bot)

/-- **A positive reply and a certified absence never coexist** (P4). -/
theorem Absent.not_witness {Γ : Ctx} {a : Ty} {body : Tm Γ a} {input : Inp Γ}
    (A : Absent L tbl (Inp.env input) body) (w : Witness body input) : False :=
  A.excl w.v w.total w.mem

/-- **A certified absence holds over every valuation with the input**: the graph is empty there, over
all private realisations. -/
theorem Absent.noGraph {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ}
    (A : Absent L tbl (Inp.env input) q.body) {σ : Valuation} (hσ : q.env 0 σ = Inp.env input)
    (v : Val a) : ¬ envGraph q.env q.body σ v := fun ⟨hv, hd⟩ =>
  A.excl v hv (hσ ▸ hd)

end Absent

/-- **A witness is a member of the graph** at every valuation with its input (A2, Q5). -/
theorem Witness.graph {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {input : Inp Γ} (w : Witness q.body input)
    {σ : Valuation} (hσ : q.env 0 σ = Inp.env input) : envGraph q.env q.body σ w.v :=
  ⟨w.total, hσ ▸ w.mem⟩

section AnyAnswer

variable {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery Γ a) (tbl : Table L.Root)
  (req : AnyRequest q.body)

/-- **The payload of an absence reply** (Q4, Q5; P3, P4): a certified absence; a positive reply with
a witness and its provenance; "no rule of scope *no result* applies", where the absence search is
exact; or "no certificate found", where it is not and returned nothing. -/
inductive AnyExplained (ρ : Valuation) : Type where
  | absent (A : Absent L tbl (Inp.env req.input) q.body)
  | hasResult (w : Witness q.body req.input) (prov : Provenance)
  | noRule (hx : ck.absentExact tbl (Inp.env req.input) q.body = true)
      (h : ∀ c, L.root c ∈ tbl.names → L.scope c = .noResult →
        ¬ ∀ v, L.Adm c (Inp.env req.input) q.body v)
  | noCertificate (hx : ck.absentExact tbl (Inp.env req.input) q.body = false)
      (h : ck.absent tbl (Inp.env req.input) q.body = none)

/-- **The absence reply at a valuation**: the supplied witness first; else a generated one (step
R4, S9: the order is supplied, generated, absence); else the absence search (only roots of scope
*no result*: Q3); else "no rule applies" where that search is exact, or "no certificate found". -/
def replyAnyAt (ρ : Valuation) (gen : WitnessSource q.body := .none) : AnyExplained ck q tbl req ρ :=
  match req.witness with
  | some w => .hasResult w .supplied
  | none =>
    match gen req.input with
    | some w => .hasResult w.toWitness (.generated w.law)
    | none =>
    match h : ck.absent tbl (Inp.env req.input) q.body with
    | some c => .absent ⟨c, (ck.absent_sound h).1, (ck.absent_sound h).2.1, (ck.absent_sound h).2.2⟩
    | none =>
      if hx : ck.absentExact tbl (Inp.env req.input) q.body = true then
        .noRule hx (ck.absent_exact hx h)
      else .noCertificate (Bool.eq_false_iff.mpr hx) h

/-- **The outcome of an absence request**: the shell at its payload `AnyExplained`. -/
abbrev AnyOutcome : Type := OutcomeG q req.input (AnyExplained ck q tbl req)

/-- **The answer to an absence request from one run**: the shell at its payload `AnyExplained`. -/
abbrev AnyAnswer {α : Type} (β : Type) [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} (rep : RunReport q.S P) : Type :=
  AnswerG q req.input (AnyExplained ck q tbl req) β rep

/-- **The reply** to an absence request from one run: the shell (`replyG`) at `replyAnyAt`, with an
explicit source of generated witnesses (none by default). -/
def replyAny {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
    {P : Program α} (rep : RunReport q.S P) (gen : WitnessSource q.body := .none) :
    AnyAnswer ck q tbl req β rep :=
  replyG q req.input (AnyExplained ck q tbl req) (fun ρ _ => replyAnyAt ck q tbl req ρ gen) rep

variable {ck q tbl req}

/-- **Q3**: a certified absence comes from the absence search, never from a value search. -/
theorem replyAnyAt_absent {ρ : Valuation} {gen : WitnessSource q.body}
    {A : Absent L tbl (Inp.env req.input) q.body}
    (h : replyAnyAt ck q tbl req ρ gen = .absent A) :
    req.witness = none ∧ ck.absent tbl (Inp.env req.input) q.body = some A.c := by
  unfold replyAnyAt at h
  split at h
  · cases h
  · rename_i hw
    split at h
    · cases h
    · split at h
      · rename_i c hc
        cases h
        exact ⟨hw, hc⟩
      · split at h <;> cases h

/-- **A supplied witness is the reply** (Q5). -/
theorem replyAnyAt_witness {ρ : Valuation} {gen : WitnessSource q.body} {w : Witness q.body req.input}
    (h : req.witness = some w) : replyAnyAt ck q tbl req ρ gen = .hasResult w .supplied := by
  unfold replyAnyAt
  split
  · rename_i w' hw'
    rw [h] at hw'
    cases hw'
    rfl
  · rename_i hw'
    rw [h] at hw'
    cases hw'

end AnyAnswer

/-! ### The conversion (Q2, A1): a certified absence answers every value request at its input -/

section Conversion

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {req : AnyRequest q.body} (vreq : Request q.body) (hin : vreq.input = req.input)

/-- A certified absence as the payload of a value request at the same input: certified, the same
tree. -/
def Absent.toExplained (A : Absent L tbl (Inp.env req.input) q.body) (ρ : Valuation)
    (hρ : q.env 0 ρ = Inp.env vreq.input) : Explained ck q tbl vreq ρ :=
  have hadm : L.Adm A.c (Inp.env vreq.input) q.body vreq.v := by rw [hin]; exact A.adm vreq.v
  { reply := .certified ⟨L.root A.c, A.enabled⟩ vreq.obs
      ⟨A.c, rfl, show L.Adm A.c (q.env 0 ρ) q.body vreq.v by rw [hρ]; exact hadm⟩
    know := if ck.exactAt tbl (Inp.env vreq.input) q.body vreq.v then .exact else .notSupplied
    know_spec := fun hk => by
      revert hk; split
      · intro _; assumption
      · intro hk; cases hk
    tree := some A.c
    tree_spec := fun c' hc' => by cases hc'; exact ⟨A.enabled, hadm⟩
    all := listing ck q tbl vreq
    all_spec := listing_spec ck q tbl vreq
    all_exact := listing_exact ck q tbl vreq
    explains := ⟨A.c, rfl, rfl⟩ }

/-- **The conversion of an outcome**: a certified absence becomes the certified outcome of the value
request, at the same valuation; any other outcome converts to nothing. -/
def AnyOutcome.toValue : AnyOutcome ck q tbl req → Option (Outcome ck q tbl vreq)
  | .at ρ hρ hρin (.absent A) => some (.at ρ hρ (hin ▸ hρin) (Absent.toExplained vreq hin A ρ (hin ▸ hρin)))
  | _ => none

/-- **A1, the conversion of an answer**: the same cuts beside the converted outcome. -/
def AnyAnswer.toValue {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α β] [KicsLean.Simulates α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {P : Program α} {rep : RunReport q.S P}
    (ans : AnyAnswer ck q tbl req β rep) : Option (Answer ck q tbl vreq β rep) :=
  (AnyOutcome.toValue vreq hin ans.outcome).map fun o => ⟨ans.cuts, ans.cuts_eq, o⟩

end Conversion

/-! ### The status of an absence reply, and its rendering -/

/-- What a user reads of an absence reply, without its proofs. -/
inductive AnyStatus (C R V : Type) where
  | absent (tree : C)
  | hasResult (v : V) (prov : Provenance)
  | noRule
  | noCertificate (gaps : Gaps R)
  | unattainable
  | notTotal
  deriving DecidableEq, Repr

section AnyStatus

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {req : AnyRequest q.body}

/-- The status of an absence reply. -/
def AnyExplained.status {ρ : Valuation} : AnyExplained ck q tbl req ρ → AnyStatus L.Cert L.Root (Val a)
  | .absent A => .absent A.c
  | .hasResult w p => .hasResult w.v p
  | .noRule _ _ => .noRule
  | .noCertificate _ _ => .noCertificate ⟨ck.name, ck.absGaps tbl (Inp.env req.input) q.body⟩

instance : HasStatus (AnyExplained ck q tbl req) (AnyStatus L.Cert L.Root (Val a)) where
  status r := r.status
  unattainable := .unattainable
  notTotal := .notTotal

end AnyStatus

/-- A value as text: a number as a numeral, a pair in parentheses. -/
def valText {a : Ty} (v : Val a) : String := go v 0
where
  /-- The text of `v` with `k` successors above it. By structure at every type, so without `Val .nat` as the index of
  the recursion, which Lean would have to do along a well-founded order. -/
  go : {a : Ty} → Val a → (k : Nat) → String
    | _, .bot, 0 => "⊥"
    | _, .bot, k + 1 => s!"⊥ + {k + 1}"
    | _, .zero, _ => "0b"
    | _, .one, _ => "1b"
    | _, .pair v w, _ => s!"({go v 0}, {go w 0})"
    | _, .nzero, k => toString k
    | _, .succ v, k => go v (k + 1)

/-- **The text of an absence status** (Q3: a certified absence is worded *no result*; Q5: a positive
reply names its value and its provenance). -/
def AnyStatus.render {V : Type} (L : RuleLib) (names : List L.Root) (text : V → String)
    (privs : List String := []) : AnyStatus L.Cert L.Root V → String
  | .absent c =>
    let uses := libraryUses L names c
    let usesTxt := if uses.isEmpty then "" else
      s!"; uses library rules not enabled at the root: {", ".intercalate (uses.map L.label)} (a table selects roots; subproofs come from the library)"
    s!"certified: no result at this input, by the rule {L.label (L.root c)} (tree {L.text c}; every total output excluded){usesTxt}"
  | .hasResult v .supplied => s!"has a result: {text v} (a supplied witness, checked: a total value derived at the input)"
  | .hasResult v (.generated .oneUnknown) => s!"has a result: {text v} (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)"
  | .hasResult v (.generated .twoUnknowns) => s!"has a result: {text v} (a witness generated from the lower endpoints of the private intervals; checked: a total value derived at the input)"
  | .hasResult v (.generated (.leastNumbers us)) => s!"has a result: {text v}{unknownsText privs us} (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)"
  | .hasResult v (.generated (.sharedNumbers us)) => s!"has a result: {text v}{unknownsText privs us} (a witness generated by raising the private unknowns until the guards hold, trying in turn ways to share between them what a guard lacks; checked: a total value derived at the input)"
  | .noRule => "unanswered: no rule of scope \"no result\" in the table applies (the absence search is exact for the table at this input)"
  | .noCertificate g => s!"unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)\n{g.render L.label}; {noRefutationNote}"
  | .unattainable => "unattainable: no valuation of the domain has this input"
  | .notTotal => "unattainable: the input is not total; nothing is offered"

/-! ### A1, A2: what the conversion and a positive reply establish -/

section A1

variable {Γ : Ctx} {a : Ty} {L : RuleLib} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {req : AnyRequest q.body} {vreq : Request q.body} {hin : vreq.input = req.input}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
  {P : Program α} {rep : RunReport q.S P}

/-- **A1, soundness of the conversion**: the converted answer has the same cuts; the absence answer
was certified with a tree, and the converted one is certified with the same tree; the requested
value is excluded. -/
theorem AnyAnswer.toValue_sound {ans : AnyAnswer ck q tbl req β rep}
    {ans' : Answer ck q tbl vreq β rep} (h : ans.toValue vreq hin = some ans') :
    ans'.cuts = ans.cuts ∧ ∃ c, ans.outcome.status = .absent c ∧
      ans'.outcome.status =
        .certified c (listingOf L.root vreq.listAll (ck.listExact tbl (Inp.env vreq.input) q.body vreq.v) (listing ck q tbl vreq)) ∧
      ¬ Derives (Inp.env vreq.input) q.body vreq.v := by
  obtain ⟨cuts, ceq, o⟩ := ans
  unfold AnyAnswer.toValue at h
  simp only at h
  cases o with
  | unattainable => simp [AnyOutcome.toValue] at h
  | «at» ρ hρ hρin r =>
    cases r with
    | absent A =>
      simp only [AnyOutcome.toValue, Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨rfl, A.c, rfl, rfl, fun hd => A.excl vreq.v vreq.obs ?_⟩
      rw [← hin]; exact hd
    | hasResult => simp [AnyOutcome.toValue] at h
    | noRule => simp [AnyOutcome.toValue] at h
    | noCertificate => simp [AnyOutcome.toValue] at h

/-- **A converted answer exists exactly where the absence answer is certified.** -/
theorem AnyAnswer.toValue_isSome {ans : AnyAnswer ck q tbl req β rep} :
    (ans.toValue vreq hin).isSome = true ↔ ∃ c, ans.outcome.status = .absent c := by
  obtain ⟨cuts, ceq, o⟩ := ans
  unfold AnyAnswer.toValue
  cases o with
  | unattainable h n => cases n <;> simp [AnyOutcome.toValue, OutcomeG.status, HasStatus.unattainable, HasStatus.notTotal]
  | «at» ρ hρ hρin r =>
    cases r <;> simp [AnyOutcome.toValue, OutcomeG.status, HasStatus.status, AnyExplained.status]

end A1

/-! ## A1 (iv) of step R4 (S4): a reply reads only the input's environment and the body

Two queries over one body give equal statuses at every request: the status is a function of the
checker, the table, the input's environment, the body and the request (`statusAt`, `anyStatusAt`),
and of whether the representation has B10's capability. So the single-number route on the general
one (step R4.2) changes no reply. -/

/-- The status of the rules' conclusion, as a function of the checker, the table, the input's
environment, the body and the request's fields. -/
def ruleStatusAt {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root)
    (e : Env Γ) (body : Tm Γ a) (v : Val a) (direct listAll : Bool) : Status L.Cert L.Root :=
  match ck.check tbl e body v with
  | some c => .certified c (listingOf L.root listAll (ck.listExact tbl e body v) (if listAll then ck.listAll tbl e body v else []))
  | none =>
    if ck.exactAt tbl e body v then (if direct then .excluded else .noRule)
    else (if direct then .excludedUnknown ⟨ck.name, ck.gaps tbl e body v⟩
      else .noCertificate ⟨ck.name, ck.gaps tbl e body v⟩)

theorem replyRules_status {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery Γ a)
    (tbl : Table L.Root) (req : Request q.body) (ρ : Valuation) (hin : q.env 0 ρ = Inp.env req.input) :
    (replyRules ck q tbl req ρ hin).ruleStatus =
      ruleStatusAt ck tbl (Inp.env req.input) q.body req.v req.direct.isSome req.listAll := by
  unfold replyRules ruleStatusAt
  split
  · rename_i c hc
    simp only [Explained.ruleStatus, listing, hc]
  · rename_i hc
    simp only [hc]
    split
    · split <;> rename_i hd <;> simp only [ite_true, hd, Option.isSome] <;> rfl
    · split <;> rename_i hd <;> simp only [hd, Option.isSome] <;> rfl

/-- The status of a value reply, from the member's unknowns if there is one and the rest as in
`ruleStatusAt`. -/
def statusAt {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root)
    (e : Env Γ) (body : Tm Γ a) (v : Val a) (direct listAll : Bool) (m : Option (List Nat)) :
    Status L.Cert L.Root :=
  match m with
  | some us => .hasResult (v.num?.getD 0) us
  | none => ruleStatusAt ck tbl e body v direct listAll

theorem replyAt_status {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery Γ a)
    (tbl : Table L.Root) (req : Request q.body) (ρ : Valuation) (hin : q.env 0 ρ = Inp.env req.input)
    (gen : MemberSource q.body) :
    (replyAt ck q tbl req ρ hin gen).status =
      statusAt ck tbl (Inp.env req.input) q.body req.v req.direct.isSome req.listAll
        ((gen req.input req.v).map (·.unknowns)) := by
  unfold Explained.status statusAt
  show (match gen req.input req.v with
    | some m => Status.hasResult (req.v.num?.getD 0) m.unknowns
    | none => (replyRules ck q tbl req ρ hin).ruleStatus) = _
  cases gen req.input req.v with
  | some m => rfl
  | none => exact replyRules_status ck q tbl req ρ hin

/-- The status of an absence reply, as a function of the checker, the table, the input's
environment, the body and the supplied witness's value. -/
def anyStatusAt {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root)
    (e : Env Γ) (body : Tm Γ a) (w : Option (Val a)) (g : Option (SelectionLaw × Val a)) : AnyStatus L.Cert L.Root (Val a) :=
  match w with
  | some v => .hasResult v .supplied
  | none =>
    match g with
    | some (l, v) => .hasResult v (.generated l)
    | none =>
    match ck.absent tbl e body with
    | some c => .absent c
    | none => if ck.absentExact tbl e body then .noRule
      else .noCertificate ⟨ck.name, ck.absGaps tbl e body⟩

theorem replyAnyAt_status {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (q : NegQuery Γ a)
    (tbl : Table L.Root) (req : AnyRequest q.body) (ρ : Valuation) (gen : WitnessSource q.body) :
    (replyAnyAt ck q tbl req ρ gen).status =
      anyStatusAt ck tbl (Inp.env req.input) q.body (req.witness.map (·.v))
        ((gen req.input).map fun w => (w.law, w.v)) := by
  unfold replyAnyAt anyStatusAt
  split
  · rename_i w hw; simp only [hw, Option.map_some, AnyExplained.status]
  · rename_i hw
    simp only [hw, Option.map_none]
    split
    · rename_i w hg; simp only [hg, Option.map_some, AnyExplained.status]
    · rename_i hg
      simp only [hg, Option.map_none]
      split
      · rename_i c hc; simp only [hc, AnyExplained.status]
      · rename_i hc
        simp only [hc]
        split <;> rename_i hx <;> simp only [AnyExplained.status] <;> rfl

section StatusEq

variable {Γ : Ctx} {a : Ty} {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root)
  (q q' : NegQuery Γ a) (h : q'.body = q.body)
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β]
  {P P' : Program α}

/-- **A1 (iv), value requests**: two queries over one body, both with or both without B10's
capability, give equal statuses at every request and any two runs. -/
theorem reply_status_eq (hx : q.exhaustive.isSome = q'.exhaustive.isSome) (req : Request q.body) (rep : RunReport q.S P) (rep' : RunReport q'.S P')
    (gen : MemberSource q.body := .none) :
    (reply ck q tbl req (β := β) rep gen).outcome.status =
      (reply ck q' tbl (h ▸ req) (β := β) rep' (h ▸ gen)).outcome.status := by
  obtain ⟨S', X', env', er', body', canon', cd', ce', ex'⟩ := q'
  dsimp only at h hx rep' ⊢
  subst h
  unfold reply replyG
  by_cases hu : Inp.Total req.input
  · simp only [hu, dite_true, OutcomeG.status, HasStatus.status, replyAt_status]
  · simp only [hu, dite_false, OutcomeG.status]
    cases h1 : q.exhaustive <;> cases h2 : ex' <;> simp_all <;> rfl

/-- **A1 (iv), absence requests**: the same for `replyAny`. -/
theorem replyAny_status_eq (hx : q.exhaustive.isSome = q'.exhaustive.isSome)
    (req : AnyRequest q.body) (rep : RunReport q.S P)
    (rep' : RunReport q'.S P') (gen : WitnessSource q.body := .none) :
    (replyAny ck q tbl req (β := β) rep gen).outcome.status =
      (replyAny ck q' tbl (h ▸ req) (β := β) rep' (h ▸ gen)).outcome.status := by
  obtain ⟨S', X', env', er', body', canon', cd', ce', ex'⟩ := q'
  dsimp only at h hx rep' ⊢
  subst h
  unfold replyAny replyG
  by_cases hu : Inp.Total req.input
  · simp only [hu, dite_true, OutcomeG.status, HasStatus.status, replyAnyAt_status]
  · simp only [hu, dite_false, OutcomeG.status]
    cases h1 : q.exhaustive <;> cases h2 : ex' <;> simp_all <;> rfl

include h in
/-- **A1 (iv), the specification**: where the two environments agree on the domain, the declared
negative evidence (hence the specification's relation) is the same there. -/
theorem tableEv_congr (henv : ∀ ρ, q.dom ρ → q.env 0 ρ = q'.env 0 ρ) {ρ : Valuation}
    (hρ : q.dom ρ) (v : Val a) : q.tableEv L tbl ρ v ↔ q'.tableEv L tbl ρ v := by
  unfold NegQuery.tableEv
  rw [henv ρ hρ, h]

end StatusEq

end Cleap.Bridge.NegTable
