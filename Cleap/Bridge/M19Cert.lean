import Cleap.Bridge.M48Reason

/-!
# Cleap.Bridge.M19Cert: what a certificate proves without the search that found it (step M19, an experiment)

doc/TASK-LEAN-AFTER-476.md, M19; doc/reports/REPORT-M19.md. `#logic_neg_show` confirms the *status* of a reply in the kernel. The
status is what the table's checker returns, so the kernel runs the search again. Here the certificate is given, and the kernel
checks it alone.

**What is weaker.** A checked certificate proves that its rule is enabled and that the value, or every value, is excluded. It
doesn't prove that the checker returns this certificate (`first_iff` says what that takes), that a listing is complete, or anything
about a request for which no certificate is at hand.

* `check_of_certified`, `absent_of_status`: the statement that needs the search. A status that names a certificate says that the checker returns it.
* `Evidence`: a certificate of the command's library, a sum with the value's equation (step M15), or a derivation with exact integer bound tightening (step M48).
* `confirm`: the check. It reads the enabled rules, the environment, the term and the value from the request, and builds the
  rows from them. Only the evidence comes from outside.
* `ExcludedBy`, `AbsentBy`: what `#logic_neg_confirm` states (`Cleap.Bridge.M19Confirm`).
* `Enabled.answer`, `AbsentBy.answer`: a certificate gives an answer of the command's own type, with the status that a user reads.
  So the type of an answer doesn't say which certificate it holds.

**No rule and no table reads this module.**
-/

namespace Cleap.Bridge.M19Cert

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV ValCert LineCert)
open Cleap.Bridge.AbsCases (CertX checkX)
open Cleap.Bridge.M15Sum (valueSumOk valueSumOk_excl)

/-! ## A certificate, for any library -/

section Library

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {tbl : Table L.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : L.Cert}

/-- **What a certificate brings by itself**: its root is enabled, and it is admissible for this request. -/
structure Enabled (tbl : Table L.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (c : L.Cert) : Prop where
  root : L.root c ∈ tbl.names
  adm : L.Adm c ρ e v

/-- The answer of any checker is one. -/
theorem Enabled.of_check {ck : TableChecker L} (h : ck.check tbl ρ e v = some c) : Enabled tbl ρ e v c :=
  ⟨(ck.sound h).1, (ck.sound h).2⟩

/-- **The value is excluded**, if it is total. -/
theorem Enabled.excl (h : Enabled tbl ρ e v c) (hv : Total v) : ¬ Derives ρ e v := L.excl h.adm hv

/-- **A checker that is exact here answers too**, though perhaps with another certificate. -/
theorem Enabled.answered (h : Enabled tbl ρ e v c) {ck : TableChecker L} (hx : ck.exactAt tbl ρ e v = true) :
    ∃ d, ck.check tbl ρ e v = some d := by
  cases hc : ck.check tbl ρ e v with
  | some d => exact ⟨d, rfl⟩
  | none => exact absurd h.adm (ck.exact_spec hx hc c h.root)

/-- **What it says about a checker's status**: some certificate, or "no certificate found". Never "no rule applies". That is all: which of the two,
and which certificate, only the search tells. -/
theorem Enabled.status (h : Enabled tbl ρ e v c) (ck : TableChecker L) (listAll : Bool) :
    (∃ d l, ruleStatusAt ck tbl ρ e v false listAll = .certified d l) ∨
      ∃ g, ruleStatusAt ck tbl ρ e v false listAll = .noCertificate g := by
  unfold ruleStatusAt
  cases hc : ck.check tbl ρ e v with
  | some d => exact .inl ⟨d, _, rfl⟩
  | none =>
    cases hx : ck.exactAt tbl ρ e v with
    | true => obtain ⟨d, hd⟩ := h.answered hx; rw [hc] at hd; cases hd
    | false => exact .inr ⟨_, rfl⟩

/-- **What "the first certificate" says beyond that**, for a checker that asks root by root: every rule before it finds nothing, and its own rule finds this
one. Both are statements about searches. -/
theorem first_iff (rs : RootSearch L) : (TableChecker.ofRootSearch rs).check tbl ρ e v = some c ↔
    ∃ before after, tbl.names = before ++ L.root c :: after ∧ rs.find (L.root c) ρ e v = some c ∧
      ∀ r ∈ before, rs.find r ρ e v = none := by
  show tbl.names.findSome? (rs.find · ρ e v) = some c ↔ _
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨xs, r, ys, hn, hf, hb⟩
    have hr := (rs.find_sound hf).1
    subst hr
    exact ⟨xs, ys, hn, hf, hb⟩
  · rintro ⟨xs, ys, hn, hf, hb⟩
    exact ⟨xs, _, ys, hn, hf, hb⟩

end Library

/-! ## The same as an answer of the command's type -/

section Answers

open KicsLean (Valuation Program)
open KicsLean.Complement

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **The payload of a certified reply, from a certificate alone**, for a request that asks for no listing. What the checker knows about the
table is not claimed. -/
def Enabled.explained {req : Request q.body} {c : L.Cert} (h : Enabled tbl (Inp.env req.input) q.body req.v c)
    (hl : req.listAll = false) (ρ : Valuation) (hin : q.env 0 ρ = Inp.env req.input) : Explained ck q tbl req ρ where
  reply := .certified ⟨L.root c, h.root⟩ req.obs ⟨c, rfl, show L.Adm c (q.env 0 ρ) q.body req.v by rw [hin]; exact h.adm⟩
  know := .notSupplied
  know_spec hk := nomatch hk
  tree := some c
  tree_spec _ hc := by cases hc; exact ⟨h.root, h.adm⟩
  all := []
  all_spec _ hc := nomatch hc
  all_exact ha := absurd (hl.symm.trans ha) Bool.false_ne_true
  explains := ⟨c, rfl, rfl⟩

/-- **An answer of the command's type, from a certificate alone.** -/
def Enabled.answer (ck : TableChecker L) {req : Request q.body} {c : L.Cert} (h : Enabled tbl (Inp.env req.input) q.body req.v c)
    (hl : req.listAll = false) (rep : RunReport q.S P) : Answer ck q tbl req β rep :=
  replyG q req.input (Explained ck q tbl req) (fun ρ hin => h.explained hl ρ hin) rep

/-- **Its status is the one a user reads**, with the certificate that was given. The command's own reply may hold another. -/
theorem Enabled.answer_status {req : Request q.body} {c : L.Cert} (h : Enabled tbl (Inp.env req.input) q.body req.v c)
    (hl : req.listAll = false) (rep : RunReport q.S P) (hu : Inp.Total req.input) :
    (h.answer (β := β) ck hl rep).outcome.status = .certified c .notAsked := by
  have ho : (h.answer (β := β) ck hl rep).outcome =
      .at (q.canon req.input) (q.canon_dom _) (q.canon_env hu) (h.explained hl _ (q.canon_env hu)) := by
    show (if hu : Inp.Total req.input then _ else _) = _
    rw [dite_eq_left hu]
  rw [ho]
  show Status.certified c (listingOf L.root req.listAll _ []) = _
  rw [hl]; rfl

end Answers

/-! ## What the command's own status says -/

section Replies

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {ck : TableChecker L} {q : NegQuery Γ a} {tbl : Table L.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : KicsLean.Program α}

/-- **The statement that needs the search**: where the command's reply is "certified by `c`", the table's checker returns `c`. The kernel confirms that
equation by running the checker. -/
theorem check_of_certified {req : Request q.body} {rep : RunReport q.S P} {gen : MemberSource q.body} {c : L.Cert} {l : Listing L.Cert}
    (h : (reply ck q tbl req (β := β) rep gen).outcome.status = .certified c l) :
    ck.check tbl (Inp.env req.input) q.body req.v = some c := by
  unfold reply replyG at h
  by_cases hu : Inp.Total req.input
  · simp only [hu, dite_true, OutcomeG.status, HasStatus.status, replyAt_status] at h
    unfold statusAt ruleStatusAt at h
    repeat' split at h
    all_goals first | cases h | skip
    all_goals assumption
  · simp only [hu, dite_false, OutcomeG.status] at h
    cases hx : q.exhaustive <;> simp_all

/-- The same for "no result, by `c`". -/
theorem absent_of_status {req : AnyRequest q.body} {rep : RunReport q.S P} {gen : WitnessSource q.body} {c : L.Cert}
    (h : (replyAny ck q tbl req (β := β) rep gen).outcome.status = .absent c) :
    ck.absent tbl (Inp.env req.input) q.body = some c := by
  unfold replyAny replyG at h
  by_cases hu : Inp.Total req.input
  · simp only [hu, dite_true, OutcomeG.status, HasStatus.status, replyAnyAt_status] at h
    unfold anyStatusAt at h
    repeat' split at h
    all_goals first | cases h | skip
    all_goals assumption
  · simp only [hu, dite_false, OutcomeG.status] at h
    cases hx : q.exhaustive <;> simp_all

end Replies

/-! ## Evidence, and its check -/

/-- **Evidence from anywhere**: a certificate of the command's library, or one of three kinds that library doesn't have. Those are multipliers for the
guards and the two rows of the value's equation (step M15), and derivations of step M23, about the guards alone or with that equation. -/
inductive Evidence where
  | rule (c : libXV.Cert)
  | sum (multipliers : List Int)
  /-- A derivation with exact integer bound tightening, about the guards (step M38). -/
  | guards (D : M23Round.Derivation)
  /-- One with the equation of the requested value. -/
  | value (D : M23Round.Derivation)
  deriving DecidableEq

/-- The rule that must be enabled. **An entry of a table permits a claim, and not a way to prove it**: `guardsClash` that the guards contradict each other, and
`valueClash` that they contradict the equation of the value. So a derivation needs the same entry as other evidence for its claim (step M48, Tim's decision). -/
def Evidence.root : Evidence → libXV.Root
  | .rule c => libXV.root c
  | .sum _ | .value _ => .inr .valueClash
  | .guards _ => .inr .guardsClash

/-- What it is about. -/
def Evidence.scope : Evidence → Scope
  | .rule c => libXV.scope c
  | .sum _ | .value _ => .valueExcluded
  | .guards _ => .noResult

/-- The library's own check of a certificate, as a computation. -/
def certOk {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : libXV.Cert → Bool
  | .inl c => checkX c ρ e
  | .inr c => c.decide ρ e v

theorem certOk_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} : ∀ {c : libXV.Cert}, certOk ρ e v c = true ↔ libXV.Adm c ρ e v
  | .inl _ | .inr _ => Iff.rfl

/-- The check of the evidence. Everything but the evidence is the request's. -/
def Evidence.ok {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Evidence → Bool
  | .rule c => certOk ρ e v c
  | .sum ls => valueSumOk ρ e v ls
  | .guards D => (M23Round.checkGuards ρ e D).isNone
  | .value D => (M23Round.checkValue ρ e v D).isNone

/-- **What the kernel computes**: the rule is enabled, and the evidence checks. No search, but where a rule's certificate is defined by one
(`valueClash` and `guardsClash` by raising, REPORT-M19 section 3). -/
def confirm {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence) : Bool :=
  decide (w.root ∈ tbl.names) && w.ok ρ e v

/-- The same for a request about every value: the evidence has to be of that scope. The value is not read then, so any will do. -/
def confirmAny {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (w : Evidence) : Bool :=
  decide (w.scope = .noResult) && confirm tbl ρ e .bot w

section Evidence

variable {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {w : Evidence}

/-- A line's certificate about the guards doesn't read the value. -/
theorem leaf_any {c : LineCert} (h : c.guards = true) (v v' : Val a) : c.cert.leaf ρ e v = c.cert.leaf ρ e v' := by
  cases c <;> first | rfl | cases h

theorem linesOk_any (v v' : Val a) : ∀ {ls : List (List Bool × Tm Γ a)} {cs : List LineCert}, cs.all LineCert.guards = true →
    ValRule.linesOk ρ v ls cs = ValRule.linesOk ρ v' ls cs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | p :: ls, c :: cs, h => by
    have h := Bool.and_eq_true_iff.mp (List.all_cons ▸ h)
    show (_ && _) = (_ && _)
    rw [leaf_any h.1 v v', linesOk_any v v' h.2]

/-- **A certificate about every value doesn't read the value.** -/
theorem certOk_any (v v' : Val a) : ∀ {c : libXV.Cert}, libXV.scope c = .noResult → certOk ρ e v c = certOk ρ e v' c
  | .inl _, _ => rfl
  | .inr (.alternatives cs), h => by
    show (_ && ValRule.linesOk ρ v _ cs) = (_ && ValRule.linesOk ρ v' _ cs)
    rw [linesOk_any v v' (ValCert.scope_alternatives h)]
  | .inr (.guardsClash ..), _ | .inr (.guardsCycle ..), _ | .inr (.guardsTree _), _ => rfl

/-- **The evidence excludes the value**, if it is total. -/
theorem Evidence.excl (h : w.ok ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := by
  cases w with
  | rule c => exact libXV.excl (certOk_iff.mp h) hv
  | sum ls => exact valueSumOk_excl h hv
  | guards D => exact M23Round.guards_excl (Option.isNone_iff_eq_none.mp h) v hv
  | value D => exact M23Round.value_excl (Option.isNone_iff_eq_none.mp h) hv

/-- **What is confirmed about one value.** That the command's reply is this evidence is *not* part of it. -/
structure ExcludedBy (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence) : Prop where
  /-- The table has the rule. -/
  enabled : w.root ∈ tbl.names
  /-- The evidence checks for this very request. -/
  checks : w.ok ρ e v = true
  /-- The term doesn't give the value. -/
  excluded : ¬ Derives ρ e v

/-- **What is confirmed about every value.** That the command's reply is this evidence is *not* part of it. -/
structure AbsentBy (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (w : Evidence) : Prop where
  enabled : w.root ∈ tbl.names
  checks : ∀ v, w.ok ρ e v = true
  scope : w.scope = .noResult
  /-- The term gives no total value. -/
  absent : Excl ρ e

theorem ExcludedBy.of (h : confirm tbl ρ e v w = true) (hv : Total v) : ExcludedBy tbl ρ e v w :=
  have h := Bool.and_eq_true_iff.mp h
  ⟨of_decide_eq_true h.1, h.2, w.excl h.2 hv⟩

theorem AbsentBy.of (h : confirmAny tbl ρ e w = true) : AbsentBy tbl ρ e w := by
  have h := Bool.and_eq_true_iff.mp h
  have hs : w.scope = .noResult := of_decide_eq_true h.1
  have h := Bool.and_eq_true_iff.mp h.2
  have hall : ∀ v, w.ok ρ e v = true := fun v => by
    cases w with
    | rule c => exact (certOk_any v .bot hs).trans h.2
    | guards D => exact h.2
    | sum _ | value _ => cases hs
  exact ⟨of_decide_eq_true h.1, hall, hs, fun v hv => w.excl (hall v) hv⟩

/-- **Nothing is lost**: whatever holds of `ExcludedBy` the check finds. -/
theorem ExcludedBy.confirm (h : ExcludedBy tbl ρ e v w) : confirm tbl ρ e v w = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.enabled, h.checks⟩

theorem AbsentBy.confirm (h : AbsentBy tbl ρ e w) : confirmAny tbl ρ e w = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.scope, Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.enabled, h.checks _⟩⟩

/-- What is confirmed about every value holds of each. -/
theorem AbsentBy.value (h : AbsentBy tbl ρ e w) (hv : Total v) : ExcludedBy tbl ρ e v w :=
  ⟨h.enabled, h.checks v, h.absent v hv⟩

/-- **A value that is a result is confirmed excluded by nothing.** -/
theorem confirm_of_derives (hv : Total v) (hd : Derives ρ e v) (w : Evidence) : confirm tbl ρ e v w = false :=
  Bool.eq_false_iff.mpr fun h => (ExcludedBy.of h hv).excluded hd

/-- For the library's certificates it is `Enabled`. -/
theorem ExcludedBy.toEnabled {c : libXV.Cert} (h : ExcludedBy tbl ρ e v (.rule c)) : Enabled tbl ρ e v c :=
  ⟨h.enabled, certOk_iff.mp h.checks⟩

/-- **A checker's answer is confirmed**: the certificates that the command returns are among those that pass. -/
theorem confirm_of_check {ck : TableChecker libXV} {c : libXV.Cert} (h : ck.check tbl ρ e v = some c) :
    Cleap.Bridge.M19Cert.confirm tbl ρ e v (.rule c) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ck.sound h).1, certOk_iff.mpr (ck.sound h).2⟩

theorem confirmAny_of_absent {ck : TableChecker libXV} {c : libXV.Cert} (h : ck.absent tbl ρ e = some c) :
    confirmAny tbl ρ e (.rule c) = true :=
  have ⟨hr, hs, ha⟩ := ck.absent_sound h
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hr, certOk_iff.mpr (ha _)⟩⟩

end Evidence

/-! ## The absence of every value as an answer of the command's type -/

section AnyAnswers

variable {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : KicsLean.Program α}

/-- The certificate as the command's `Absent`. -/
def AbsentBy.toAbsent {ρ : Env Γ} {e : Tm Γ a} {c : libXV.Cert} (h : AbsentBy tbl ρ e (.rule c)) : Absent libXV tbl ρ e :=
  ⟨c, h.enabled, h.scope, fun v => certOk_iff.mp (h.checks v)⟩

/-- **An answer of the command's type to "is there any result?"**, from a certificate alone. -/
def AbsentBy.answer (ck : TableChecker libXV) {req : AnyRequest q.body} {c : libXV.Cert}
    (h : AbsentBy tbl (Inp.env req.input) q.body (.rule c)) (rep : RunReport q.S P) : AnyAnswer ck q tbl req β rep :=
  replyG q req.input (AnyExplained ck q tbl req) (fun _ _ => .absent h.toAbsent) rep

theorem AbsentBy.answer_status {ck : TableChecker libXV} {req : AnyRequest q.body} {c : libXV.Cert}
    (h : AbsentBy tbl (Inp.env req.input) q.body (.rule c)) (rep : RunReport q.S P) (hu : Inp.Total req.input) :
    (h.answer (β := β) ck rep).outcome.status = .absent c := by
  have ho : (h.answer (β := β) ck rep).outcome =
      .at (q.canon req.input) (q.canon_dom _) (q.canon_env hu) (.absent h.toAbsent) := by
    show (if hu : Inp.Total req.input then _ else _) = _
    rw [dite_eq_left hu]
  rw [ho]; rfl

end AnyAnswers

/-! ## The rows that a proposer reads

A proposer gets numbers, never the term, and it runs as an ordinary program, outside the kernel. What it returns is evidence like any other. -/

/-- The private numbers at the head of the term, and the rows of the guards after them: what `freeN` adds up. -/
def guardRows {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option (Nat × List Cleap.Bridge.AbsCases.Row) :=
  let n := Cleap.Bridge.AbsCases.chainLen e
  (Cleap.Bridge.AbsCases.peel n e).map fun body => (n, Cleap.Bridge.AbsCases.rowsOf n ρ (Cleap.Bridge.AbsRules.leadAtoms body))

/-- The same with the two rows of the value's equation, where that is read. -/
def valueRows {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option (Nat × List Cleap.Bridge.AbsCases.Row) :=
  let s := Cleap.Bridge.LeastPoint.valueSystem ρ e v
  if (Cleap.Bridge.LeastPoint.valueCons ρ e v).isEmpty then none
  else some (s.1, Cleap.Bridge.M13Sum.rowsAt s.2 (List.replicate s.1 0))

/-! ## Why evidence is refused -/

/-- **Why evidence proves nothing about a request.** Rows are counted from 0. -/
inductive Refusal where
  /-- The table doesn't have the rule. -/
  | notEnabled (root : libXV.Root)
  /-- The request is about every value, and the evidence about one. -/
  | oneValue
  /-- The evidence is for another number of private numbers before the guards. -/
  | unknowns (needed supplied : Nat)
  /-- One multiplier for each row is needed. -/
  | length (needed supplied : Nat)
  /-- An inequality may not be turned round. -/
  | negative (row : Nat) (multiplier : Int)
  /-- A sum with the value's equation, for the reason that step M15 gives. -/
  | sum (why : Cleap.Bridge.M15Sum.Refusal)
  /-- A derivation: its first wrong line, or its end, with the reason (`M48Reason.check_line`). -/
  | derivation (why : Cleap.Bridge.M23Round.Refused)
  /-- It doesn't check, for no reason above: with multipliers, their sum is no contradiction. -/
  | fails
  deriving DecidableEq

/-- The first negative multiplier of an inequality. -/
def firstTurned : List Cleap.Bridge.AbsCases.Row → List Int → Nat → Option (Nat × Int)
  | r :: rs, l :: ls, i => if l < 0 ∧ r.rel = .le then some (i, l) else firstTurned rs ls (i + 1)
  | _, _, _ => none

/-- The reason for one certificate that doesn't check. -/
def whyNot {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Evidence → Refusal
  | .rule (.inl (.freeN n ls)) => match guardRows ρ e with
    | none => .fails
    | some (m, rows) =>
      if m ≠ n then .unknowns m n else
      if ls.length ≠ rows.length then .length rows.length ls.length
      else match firstTurned rows ls 0 with
        | some (i, l) => .negative i l
        | none => .fails
  | .sum ls => match Cleap.Bridge.M15Sum.why? ρ e v ls with
    | some r => .sum r
    | none => .fails
  | .guards D => match M23Round.checkGuards ρ e D with
    | some r => .derivation r
    | none => .fails
  | .value D => match M23Round.checkValue ρ e v D with
    | some r => .derivation r
    | none => .fails
  | .rule _ => .fails

/-- **The check with its reason** (`refusal?_none`). -/
def refusal? {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence) : Option Refusal :=
  if w.root ∈ tbl.names then (if w.ok ρ e v then none else some (whyNot ρ e v w)) else some (.notEnabled w.root)

def refusalAny? {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (w : Evidence) : Option Refusal :=
  if w.scope = .noResult then refusal? tbl ρ e .bot w else some .oneValue

theorem refusal?_none {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {w : Evidence} :
    refusal? tbl ρ e v w = none ↔ confirm tbl ρ e v w = true := by
  unfold refusal? confirm
  by_cases hr : w.root ∈ tbl.names
  · cases ho : w.ok ρ e v <;> simp [hr]
  · simp [hr]

theorem refusalAny?_none {Γ : Ctx} {a : Ty} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {w : Evidence} :
    refusalAny? tbl ρ e w = none ↔ confirmAny tbl ρ e w = true := by
  unfold refusalAny? confirmAny
  by_cases hs : w.scope = .noResult
  · simp [hs, refusal?_none]
  · simp [hs]

/-- A refusal in words. -/
def Refusal.text : Refusal → String
  | .notEnabled r => s!"the table doesn't have the rule {libXV.label r}"
  | .oneValue => "it is about one value, and the request is about every value"
  | .unknowns m n => s!"it is for {n} private numbers before the guards, and the term has {m}"
  | .length n k => s!"{n} rows need a multiplier each, and there are {k}"
  | .negative i l => s!"row {i} is an inequality, and its multiplier {l} is negative"
  | .sum .unread => "the equation of the value isn't read: the result isn't one private number and a constant"
  | .sum (.length n k) => s!"{n} rows need a multiplier each, and there are {k}"
  | .sum (.negative i l) => s!"row {i} is an inequality, and its multiplier {l} is negative"
  | .sum (.leftover j c) => s!"the sum has unknown {j} with the coefficient {c}, so a large number satisfies it"
  | .sum (.holds k) => s!"the sum says {k} ≤ 0, which is no contradiction"
  | .derivation r => M48Reason.Refused.text r
  | .fails => "it doesn't check for this request"

end Cleap.Bridge.M19Cert
