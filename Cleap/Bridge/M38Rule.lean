import Cleap.Bridge.M19Cert
import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M38Rule: a private rule for rounding derivations beside the command's rules (step M38, an experiment)

doc/TASK-LEAN-AFTER-625.md M38; doc/reports/REPORT-M38.md. The command's library has certificates for sums of guards, and none for the derivations with rounding of
step M23. Here is a library of its own for them, with one rule for the guards alone and one for the guards with a requested value's equation. It is added to
the command's library with `RuleLib.sum`, so the shell that builds the command's replies takes both as they are. **No table and no command reads this module.**

* `Cert`, `Root`, `libRound`: a derivation, and what it is about. The kind of the certificate fixes its scope, so evidence about one value can't pass for "no result".
* `Cert.ok`: the check. The number of unknowns, the rows and the constants are built from the request. Only the derivation comes from outside.
* `guards_licence`, `value_licence`: what each rule needs. The first has no premise beside its check. The second also needs that the value is total.
* `confirm`, `Enabled.of_confirm`, `absent_of_confirm`: an exclusion on the original request, from the evidence alone, also as an answer of the command's type.
* `beside`: two checkers for one table. **Every certificate of the first stays the reply** (`beside_keep`), and with no new rule in the table the status is the old one
  (`beside_off`). A miss is called exact only where both are exact (`beside_miss`).
* `search`: any finder of step M30's type as a search by root. **A point settles that there is no derivation, and a stop settles
  nothing** (`settles_none`).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint (Con Sol system valueSystem system_length valueSystem_length)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Refused Src Line Why check checkValue checkGuards guards_excl value_excl)

namespace Cleap.Bridge.M38Rule

/-! ## The certificates and their check -/

/-- **The two rules**, which a table can enable one by one. -/
inductive Root where
  /-- The guards have no solution in whole numbers. -/
  | guards
  /-- The guards have none together with the equation of the requested value. -/
  | value
  deriving DecidableEq, Repr

/-- A derivation, with the rows that it is about. -/
inductive Cert where
  | guards (D : Derivation)
  | value (D : Derivation)
  deriving DecidableEq, Repr

def Cert.root : Cert → Root
  | .guards _ => .guards
  | .value _ => .value

def Root.scope : Root → Scope
  | .guards => .noResult
  | .value => .valueExcluded

def Root.label : Root → String
  | .guards => "guardRounding"
  | .value => "valueRounding"

def Cert.derivation : Cert → Derivation
  | .guards D | .value D => D

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- Why a certificate is refused for a request, if it is. The rows are built here from the environment, the term and the value. -/
def Cert.why? (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Cert → Option Refused
  | .guards D => checkGuards ρ e D
  | .value D => checkValue ρ e v D

/-- **The check.** -/
def Cert.ok (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (c : Cert) : Bool := (c.why? ρ e v).isNone

/-- **What the rule for the guards says: no total value is a result.** The premise is the check, and there is no other. The input may be undefined in part, and the
term may have more than what the rows say. -/
theorem guards_licence {D : Derivation} (h : (Cert.guards D).ok ρ e v = true) : Excl ρ e := guards_excl (Option.isNone_iff_eq_none.mp h)

/-- **What the rule for a value says: this value is no result.** The value has to be total, which every request to the command has as a field. -/
theorem value_licence {D : Derivation} (h : (Cert.value D).ok ρ e v = true) (hv : Total v) : ¬ Derives ρ e v := value_excl (Option.isNone_iff_eq_none.mp h) hv

theorem Cert.excl : ∀ {c : Cert}, c.ok ρ e v = true → Total v → ¬ Derives ρ e v
  | .guards _, h, hv => guards_licence h v hv
  | .value _, h, hv => value_licence h hv

/-- **A derivation about a value that names no row of its equation is one about the guards**, so it may be stated as the stronger rule. -/
theorem guards_of_value {D : Derivation} (hb : D.below (system (numIx ρ) 0 e).2.length = true) (h : (Cert.value D).ok ρ e v = true) :
    (Cert.guards D).ok ρ e v = true :=
  Option.isNone_iff_eq_none.mpr ((M23Round.check_append hb).symm.trans (Option.isNone_iff_eq_none.mp h))

/-- **A result refuses all evidence of either rule.** -/
theorem Cert.refused (hv : Total v) (hd : Derives ρ e v) (c : Cert) : c.ok ρ e v = false := Bool.eq_false_iff.mpr fun h => c.excl h hv hd

/-! ### The dimensions -/

theorem find_width {n : Nat} {gs : List Con} {ls : List Line} {b : Nat} {s : Src} {i k : Nat} (h : ∀ g ∈ gs, g.cs.length = n) :
    M23Round.find n gs ls b s ≠ .error (.width i k) := by
  intro he
  cases s with
  | row j =>
    dsimp only [M23Round.find] at he
    split at he
    · rename_i c hc
      rw [ite_eq_left (h c (List.mem_of_getElem? hc))] at he; cases he
    · cases he
  | line j =>
    dsimp only [M23Round.find] at he
    split at he
    · split at he <;> cases he
    · cases he
  | unknown j => dsimp only [M23Round.find] at he; split at he <;> cases he

/-- **Every row of a request has as many coefficients as the request has unknowns.** So the check never refuses a row for its length, and the user of the rule has
nothing to say about dimensions. -/
theorem widths : (∀ g ∈ (system (numIx ρ) 0 e).2, g.cs.length = (system (numIx ρ) 0 e).1) ∧
    ∀ g ∈ (valueSystem ρ e v).2, g.cs.length = (valueSystem ρ e v).1 := ⟨system_length, valueSystem_length⟩

end Request

/-! ## The library -/

/-- One line of a derivation as text is long, so the printed form has the counts. The certificate itself is in the reply. -/
def Cert.text (c : Cert) : String :=
  let ls := c.derivation.lines
  s!"{c.root.label}(derivation of {ls.length} lines, {(ls.filter fun l => l.how matches .div ..).length} with rounding)"

/-- **The library of the two rules.** -/
def libRound : RuleLib where
  Root := Root
  Cert := Cert
  root := Cert.root
  roots c := [c.root]
  label := Root.label
  text := Cert.text
  scope c := c.root.scope
  Adm c ρ e v := c.ok ρ e v = true
  excl h hv := Cert.excl h hv
  noResult {_ _ c _ _ _} hs h := by
    cases c with
    | guards D => exact guards_licence h
    | value D => cases hs

/-! ## Evidence without a search -/

section Confirm

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {tbl : Table (L.sum libRound).Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {c : Cert}

/-- **Why evidence proves nothing about a request.** -/
inductive Refusal where
  /-- The table doesn't have the rule. -/
  | notEnabled (root : Root)
  /-- The request is about every value, and the evidence about one. -/
  | oneValue
  /-- The check refuses this line, or the end. -/
  | check (why : Refused)
  deriving DecidableEq, Repr

def Root.is (r s : Root) : Bool := decide (s = r)

theorem Root.is_iff {r s : Root} : r.is s = true ↔ s = r := decide_eq_true_iff

def enabled (tbl : Table (L.sum libRound).Root) (r : Root) : Bool := tbl.names.any fun
  | .inl _ => false
  | .inr s => r.is s

theorem enabled_iff {r : Root} : enabled tbl r = true ↔ (.inr r : (L.sum libRound).Root) ∈ tbl.names := by
  unfold enabled
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | inl => cases h
    | inr s => exact Root.is_iff.mp h ▸ hs
  · exact fun h => ⟨_, h, Root.is_iff.mpr rfl⟩

/-- **The check of evidence about one value**, for a table over the command's library and this one. Nothing where it is accepted. -/
def refusal? (tbl : Table (L.sum libRound).Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (c : Cert) : Option Refusal :=
  if enabled tbl c.root then (c.why? ρ e v).map .check else some (.notEnabled c.root)

/-- **The check of evidence about every value.** The scope is read off the certificate. The value isn't read then, so any will do. -/
def refusalAny? (tbl : Table (L.sum libRound).Root) (ρ : Env Γ) (e : Tm Γ a) (c : Cert) : Option Refusal :=
  if c.root.scope = .noResult then refusal? tbl ρ e .bot c else some .oneValue

theorem refusal?_none (h : refusal? tbl ρ e v c = none) : (.inr c.root : (L.sum libRound).Root) ∈ tbl.names ∧ c.ok ρ e v = true := by
  unfold refusal? at h
  split at h
  · rename_i hr; exact ⟨enabled_iff.mp hr, Option.isNone_iff_eq_none.mpr (Option.map_eq_none_iff.mp h)⟩
  · cases h

/-- **Accepted evidence is a certificate of the joined library**, as step M19 states one: enabled and admissible for this very request. With it come the exclusion
(`Enabled.excl`) and an answer of the command's type (`Enabled.answer`). -/
theorem Enabled.of_confirm (h : refusal? tbl ρ e v c = none) : M19Cert.Enabled (L := L.sum libRound) tbl ρ e v (.inr c) :=
  ⟨(refusal?_none h).1, (refusal?_none h).2⟩

/-- **The value is excluded for the original request.** -/
theorem excluded_of_confirm (h : refusal? tbl ρ e v c = none) (hv : Total v) : ¬ Derives ρ e v := (Enabled.of_confirm h).excl hv

/-- **"No result", as the command's own type of a certified absence.** -/
def absentOf (h : refusalAny? tbl ρ e c = none) : Absent (L.sum libRound) tbl ρ e :=
  have hs : c.root.scope = .noResult := by
    unfold refusalAny? at h; split at h
    · assumption
    · cases h
  have h' : refusal? tbl ρ e .bot c = none := by unfold refusalAny? at h; rwa [ite_eq_left hs] at h
  ⟨.inr c, (refusal?_none h').1, hs, fun v => by
    cases c with
    | guards D => exact (refusal?_none h').2
    | value D => cases hs⟩

/-- **No total value is a result of the original request.** -/
theorem excl_of_confirm (h : refusalAny? tbl ρ e c = none) : Excl ρ e := (absentOf h).excl

/-- **A result refuses all evidence**, also for the stronger claim. -/
theorem refusal?_of_derives (hv : Total v) (hd : Derives ρ e v) (c : Cert) : (refusal? tbl ρ e v c).isSome = true := by
  cases h : refusal? tbl ρ e v c with
  | some _ => rfl
  | none => exact absurd hd (excluded_of_confirm h hv)

theorem refusalAny?_of_derives (hv : Total v) (hd : Derives ρ e v) (c : Cert) : (refusalAny? tbl ρ e c).isSome = true := by
  cases h : refusalAny? tbl ρ e c with
  | some _ => rfl
  | none => exact absurd hd (excl_of_confirm h v hv)

end Confirm

section Answers

open KicsLean (Program)
open KicsLean.Complement

variable {L : RuleLib} {Γ : Ctx} {a : Ty} {q : NegQuery Γ a} {tbl : Table (L.sum libRound).Root} {c : Cert}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **An answer of the command's type to "is there any result?"**, from a derivation alone. For one value it is `Enabled.answer` of step M19. -/
def absentAnswer (ck : TableChecker (L.sum libRound)) {req : AnyRequest q.body} (h : refusalAny? tbl (Inp.env req.input) q.body c = none) (rep : RunReport q.S P) :
    AnyAnswer ck q tbl req β rep :=
  replyG q req.input (AnyExplained ck q tbl req) (fun _ _ => .absent (absentOf h)) rep

theorem absentAnswer_status {ck : TableChecker (L.sum libRound)} {req : AnyRequest q.body} (h : refusalAny? tbl (Inp.env req.input) q.body c = none)
    (rep : RunReport q.S P) (hu : Inp.Total req.input) : (absentAnswer (β := β) ck h rep).outcome.status = .absent (.inr c) := by
  have ho : (absentAnswer (β := β) ck h rep).outcome = .at (q.canon req.input) (q.canon_dom _) (q.canon_env hu) (.absent (absentOf h)) := by
    show (if hu : Inp.Total req.input then _ else _) = _
    rw [dite_eq_left hu]
  rw [ho]; rfl

/-- **What the command's reply says about the original request**, for any library and any checker: a status that names a certificate excludes the value. -/
theorem excluded_of_status {L : RuleLib} {ck : TableChecker L} {tbl : Table L.Root} {req : Request q.body} {rep : RunReport q.S P} {gen : MemberSource q.body}
    {c : L.Cert} {l : Listing L.Cert} (h : (reply ck q tbl req (β := β) rep gen).outcome.status = .certified c l) :
    ¬ Derives (Inp.env req.input) q.body req.v := L.excl (ck.sound (M19Cert.check_of_certified h)).2 req.obs

/-- The same for "no result". -/
theorem excl_of_status {L : RuleLib} {ck : TableChecker L} {tbl : Table L.Root} {req : AnyRequest q.body} {rep : RunReport q.S P} {gen : WitnessSource q.body}
    {c : L.Cert} (h : (replyAny ck q tbl req (β := β) rep gen).outcome.status = .absent c) : Excl (Inp.env req.input) q.body :=
  have ⟨_, hs, ha⟩ := ck.absent_sound (M19Cert.absent_of_status h)
  L.noResult hs (ha .bot)

end Answers

/-! ## A finder as a search by root -/

/-- Anything with step M30's type of reply: for these rows an accepted derivation, a point that satisfies them, or a stop. So its author has nothing to prove here. -/
abbrev Finder : Type := (n : Nat) → (gs : List Con) → M30Bound.Reply n gs

/-- The finder of step M30. -/
def bound (lim : M30Bound.Limits) : Finder := fun n gs => (M30Bound.find lim n gs).1

/-- A derivation from elsewhere, checked like any other. -/
def given (D : Derivation) : Finder := fun n gs => M30Bound.accept n gs D

def derivation? {n : Nat} {gs : List Con} : M30Bound.Reply n gs → Option Derivation
  | .excluded D _ => some D
  | .point .. | .stopped _ => none

theorem derivation?_ok {n : Nat} {gs : List Con} {D : Derivation} : ∀ {r : M30Bound.Reply n gs}, derivation? r = some D → check n gs D = none
  | .excluded .., h => by cases h; assumption

/-- Whether the reply settles which derivations there are: it has one, or a point, which refuses all. -/
def settles {n : Nat} {gs : List Con} : M30Bound.Reply n gs → Bool
  | .stopped _ => false
  | _ => true

theorem settles_none {n : Nat} {gs : List Con} : ∀ {r : M30Bound.Reply n gs}, settles r = true → derivation? r = none → ∀ D, check n gs D ≠ none
  | .point _ _ hy, _, _, _ => fun hD => M23Round.check_sound hD hy

section Search

variable (F : Root → Finder) {Γ : Ctx} {a : Ty}

/-- The finder's reply on the rows of a rule. -/
def Root.found (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Root → Option Cert
  | .guards => (derivation? (F .guards (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2)).map .guards
  | .value => (derivation? (F .value (valueSystem ρ e v).1 (valueSystem ρ e v).2)).map .value

def Root.settled (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Root → Bool
  | .guards => settles (F .guards (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2)
  | .value => settles (F .value (valueSystem ρ e v).1 (valueSystem ρ e v).2)

/-- **The search by root.** Each rule asks its own finder, which gets rows and never the term. -/
def search : RootSearch libRound where
  name := "rounding derivations"
  find r ρ e v := r.found F ρ e v
  find_sound {_ _ r ρ e v c} h := by
    cases r <;> obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨rfl, Option.isNone_iff_eq_none.mpr (derivation?_ok hD)⟩
  findExact r ρ e v := r.settled F ρ e v
  find_exact {_ _ r ρ e v} hx h c hc hadm := by
    subst hc
    cases c <;> exact settles_none hx (Option.map_eq_none_iff.mp h) _ (Option.isNone_iff_eq_none.mp hadm)
  abs r ρ e := match r with
    | .guards => Root.found F ρ e .bot .guards
    | .value => none
  abs_sound {_ _ r ρ e c} h := by
    cases r with
    | guards =>
      obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, rfl, fun _ => Option.isNone_iff_eq_none.mpr (derivation?_ok hD)⟩
    | value => cases h
  absExact r ρ e := match r with
    | .guards => Root.settled F ρ e .bot .guards
    | .value => true
  abs_exact {_ _ r ρ e} hx h c hc hs hadm := by
    subst hc
    cases c with
    | guards D => exact settles_none hx (Option.map_eq_none_iff.mp h) D (Option.isNone_iff_eq_none.mp (hadm .bot))
    | value D => cases hs

end Search

/-! ## Beside the command's checker -/

section Tables

variable {R₁ R₂ : Type}

theorem table_eq {R : Type} : ∀ {t u : Table R}, t.names = u.names → t = u
  | ⟨_, _⟩, ⟨_, _⟩, h => by cases h; rfl

/-- The rules of the second library in a table. -/
def inrPart (tbl : Table (R₁ ⊕ R₂)) : Table R₂ where
  names := tbl.names.filterMap Sum.getRight?
  nodup := by
    have h := RootChecker.nodup_map_root_filterMap (Sum.inr : R₂ → R₁ ⊕ R₂) Sum.getRight?
      (fun r c hr => by cases r <;> simp_all [Sum.getRight?]) tbl.nodup
    exact List.Pairwise.of_map Sum.inr (fun _ _ hne heq => hne (congrArg Sum.inr heq)) h

theorem mem_inrPart {tbl : Table (R₁ ⊕ R₂)} {r : R₂} : r ∈ (inrPart tbl).names ↔ Sum.inr r ∈ tbl.names := by
  unfold inrPart
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨r', hr', hg⟩
    cases r' with
    | inr r' => simp only [Sum.getRight?_inr, Option.some.injEq] at hg; exact hg ▸ hr'
    | inl _ => simp at hg
  · intro h; exact ⟨_, h, rfl⟩

/-- **A table of the command with more rules**, after its own. -/
def add {L₁ L₂ : RuleLib} (t : Table L₁.Root) (u : Table L₂.Root) : Table (L₁.sum L₂).Root where
  names := t.names.map .inl ++ u.names.map .inr
  nodup := List.nodup_append.mpr
    ⟨List.Pairwise.map _ (fun _ _ h he => h (Sum.inl.inj he)) t.nodup, List.Pairwise.map _ (fun _ _ h he => h (Sum.inr.inj he)) u.nodup, by
      intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun h => nomatch h⟩

variable {L₁ L₂ : RuleLib} {t : Table L₁.Root} {u : Table L₂.Root}

theorem add_inl : Table.inlPart (add t u) = t := table_eq (by
  show (t.names.map Sum.inl ++ u.names.map Sum.inr).filterMap Sum.getLeft? = _
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  show t.names.filterMap some ++ u.names.filterMap (fun _ => none) = _
  rw [List.filterMap_some, List.filterMap_eq_nil_iff.mpr fun _ _ => rfl, List.append_nil])

theorem add_inr : inrPart (add t u) = u := table_eq (by
  show (t.names.map Sum.inl ++ u.names.map Sum.inr).filterMap Sum.getRight? = _
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  show t.names.filterMap (fun _ => none) ++ u.names.filterMap some = _
  rw [List.filterMap_some, List.filterMap_eq_nil_iff.mpr fun _ _ => rfl, List.nil_append])

end Tables

section Beside

/-- The rules whose searches aren't exact, from both checkers. Where one of them doesn't say, nothing is said. -/
def both {R₁ R₂ : Type} : Option (List R₁) → Option (List R₂) → Option (List (R₁ ⊕ R₂))
  | some l, some m => some (l.map .inl ++ m.map .inr)
  | _, _ => none

theorem both_spec {R₁ R₂ : Type} {tbl : Table (R₁ ⊕ R₂)} {x : Option (List R₁)} {y : Option (List R₂)} {b c : Bool} {rs : List (R₁ ⊕ R₂)}
    (hx : ∀ {l}, x = some l → (∀ r ∈ l, r ∈ tbl.inlPart.names) ∧ (b = true ↔ l = []))
    (hy : ∀ {m}, y = some m → (∀ r ∈ m, r ∈ (inrPart tbl).names) ∧ (c = true ↔ m = [])) (h : both x y = some rs) :
    (∀ r ∈ rs, r ∈ tbl.names) ∧ ((b && c) = true ↔ rs = []) := by
  cases x with
  | none => cases h
  | some l => cases y with
    | none => cases h
    | some m =>
      cases h
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        · exact Table.mem_inlPart.mp ((hx rfl).1 s hs)
        · exact mem_inrPart.mp ((hy rfl).1 s hs)
      · rw [Bool.and_eq_true_iff, (hx rfl).2, (hy rfl).2, List.append_eq_nil_iff, List.map_eq_nil_iff, List.map_eq_nil_iff]

variable {L₁ L₂ : RuleLib}

/-- **Two checkers for one table**, the first one's certificate first. A finder for the second library is asked only where the first finds nothing. A claim that a miss is
exact, or that a listing is complete, needs both. -/
def beside (ck₁ : TableChecker L₁) (ck₂ : TableChecker L₂) : TableChecker (L₁.sum L₂) where
  check tbl ρ e v := ((ck₁.check tbl.inlPart ρ e v).map .inl).or ((ck₂.check (inrPart tbl) ρ e v).map .inr)
  sound h := by
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩ <;> obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    · exact ⟨Table.mem_inlPart.mp (ck₁.sound hc).1, (ck₁.sound hc).2⟩
    · exact ⟨mem_inrPart.mp (ck₂.sound hc).1, (ck₂.sound hc).2⟩
  exactAt tbl ρ e v := ck₁.exactAt tbl.inlPart ρ e v && ck₂.exactAt (inrPart tbl) ρ e v
  exact_spec hx h c hc := by
    have hx := Bool.and_eq_true_iff.mp hx
    have h := Option.or_eq_none_iff.mp h
    cases c with
    | inl c => exact ck₁.exact_spec hx.1 (Option.map_eq_none_iff.mp h.1) c (Table.mem_inlPart.mpr hc)
    | inr c => exact ck₂.exact_spec hx.2 (Option.map_eq_none_iff.mp h.2) c (mem_inrPart.mpr hc)
  listAll tbl ρ e v := (ck₁.listAll tbl.inlPart ρ e v).map .inl ++ (ck₂.listAll (inrPart tbl) ρ e v).map .inr
  list_sound h := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    · exact ⟨Table.mem_inlPart.mp (ck₁.list_sound hc).1, (ck₁.list_sound hc).2⟩
    · exact ⟨mem_inrPart.mp (ck₂.list_sound hc).1, (ck₂.list_sound hc).2⟩
  listExact tbl ρ e v := ck₁.listExact tbl.inlPart ρ e v && ck₂.listExact (inrPart tbl) ρ e v
  list_exact {_ _ tbl ρ e v} hx {r} := by
    have hx := Bool.and_eq_true_iff.mp hx
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hd with h | h <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      · exact ⟨Table.mem_inlPart.mp (ck₁.list_sound hc).1, .inl c, rfl, (ck₁.list_sound hc).2⟩
      · exact ⟨mem_inrPart.mp (ck₂.list_sound hc).1, .inr c, rfl, (ck₂.list_sound hc).2⟩
    · rintro ⟨hr, c, rfl, ha⟩
      cases c with
      | inl c =>
        obtain ⟨d, hd, he⟩ := List.mem_map.mp ((ck₁.list_exact hx.1).mpr ⟨Table.mem_inlPart.mpr hr, c, rfl, ha⟩)
        exact List.mem_map.mpr ⟨.inl d, List.mem_append_left _ (List.mem_map_of_mem hd), congrArg Sum.inl he⟩
      | inr c =>
        obtain ⟨d, hd, he⟩ := List.mem_map.mp ((ck₂.list_exact hx.2).mpr ⟨mem_inrPart.mpr hr, c, rfl, ha⟩)
        exact List.mem_map.mpr ⟨.inr d, List.mem_append_right _ (List.mem_map_of_mem hd), congrArg Sum.inr he⟩
  coherent h := by
    have h := Option.or_eq_none_iff.mp h
    exact List.append_eq_nil_iff.mpr ⟨congrArg _ (ck₁.coherent (Option.map_eq_none_iff.mp h.1)), congrArg _ (ck₂.coherent (Option.map_eq_none_iff.mp h.2))⟩
  absent tbl ρ e := ((ck₁.absent tbl.inlPart ρ e).map .inl).or ((ck₂.absent (inrPart tbl) ρ e).map .inr)
  absent_sound h := by
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩ <;> obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    · exact ⟨Table.mem_inlPart.mp (ck₁.absent_sound hc).1, (ck₁.absent_sound hc).2⟩
    · exact ⟨mem_inrPart.mp (ck₂.absent_sound hc).1, (ck₂.absent_sound hc).2⟩
  absentExact tbl ρ e := ck₁.absentExact tbl.inlPart ρ e && ck₂.absentExact (inrPart tbl) ρ e
  absent_exact hx h c hc := by
    have hx := Bool.and_eq_true_iff.mp hx
    have h := Option.or_eq_none_iff.mp h
    cases c with
    | inl c => exact ck₁.absent_exact hx.1 (Option.map_eq_none_iff.mp h.1) c (Table.mem_inlPart.mpr hc)
    | inr c => exact ck₂.absent_exact hx.2 (Option.map_eq_none_iff.mp h.2) c (mem_inrPart.mpr hc)
  name := ck₁.name ++ ", then " ++ ck₂.name
  gaps tbl ρ e v := both (ck₁.gaps tbl.inlPart ρ e v) (ck₂.gaps (inrPart tbl) ρ e v)
  gaps_spec h := both_spec ck₁.gaps_spec ck₂.gaps_spec h
  absGaps tbl ρ e := both (ck₁.absGaps tbl.inlPart ρ e) (ck₂.absGaps (inrPart tbl) ρ e)
  absGaps_spec h := both_spec ck₁.absGaps_spec ck₂.absGaps_spec h

/-! ### What stays -/

variable {ck₁ : TableChecker L₁} {ck₂ : TableChecker L₂} {t : Table L₁.Root} {u : Table L₂.Root} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

theorem beside_check : (beside ck₁ ck₂).check (add t u) ρ e v = ((ck₁.check t ρ e v).map .inl).or ((ck₂.check u ρ e v).map .inr) := by
  show ((ck₁.check (Table.inlPart (add t u)) ρ e v).map _).or ((ck₂.check (inrPart (add t u)) ρ e v).map _) = _
  rw [add_inl, add_inr]

theorem beside_absent : (beside ck₁ ck₂).absent (add t u) ρ e = ((ck₁.absent t ρ e).map .inl).or ((ck₂.absent u ρ e).map .inr) := by
  show ((ck₁.absent (Table.inlPart (add t u)) ρ e).map _).or ((ck₂.absent (inrPart (add t u)) ρ e).map _) = _
  rw [add_inl, add_inr]

/-- **Every certificate of the old table stays the reply**, with the same evidence, whatever rules come beside it. -/
theorem beside_keep {c : L₁.Cert} (h : ck₁.check t ρ e v = some c) : (beside ck₁ ck₂).check (add t u) ρ e v = some (.inl c) := by
  rw [beside_check, h]; rfl

theorem beside_absent_keep {c : L₁.Cert} (h : ck₁.absent t ρ e = some c) : (beside ck₁ ck₂).absent (add t u) ρ e = some (.inl c) := by
  rw [beside_absent, h]; rfl

/-- **Where the old table finds nothing, the reply is that of the new rules.** -/
theorem beside_new (h : ck₁.check t ρ e v = none) : (beside ck₁ ck₂).check (add t u) ρ e v = (ck₂.check u ρ e v).map .inr := by
  rw [beside_check, h]; rfl

theorem beside_absent_new (h : ck₁.absent t ρ e = none) : (beside ck₁ ck₂).absent (add t u) ρ e = (ck₂.absent u ρ e).map .inr := by
  rw [beside_absent, h]; rfl

/-- **A miss is exact where it was, if the new rules' searches are exact too.** So "no rule applies" is lost only where a new rule may apply. -/
theorem beside_miss : (beside ck₁ ck₂).exactAt (add t u) ρ e v = (ck₁.exactAt t ρ e v && ck₂.exactAt u ρ e v) ∧
    (beside ck₁ ck₂).absentExact (add t u) ρ e = (ck₁.absentExact t ρ e && ck₂.absentExact u ρ e) := by
  constructor
  · show (ck₁.exactAt (Table.inlPart (add t u)) ρ e v && ck₂.exactAt (inrPart (add t u)) ρ e v) = _
    rw [add_inl, add_inr]
  · show (ck₁.absentExact (Table.inlPart (add t u)) ρ e && ck₂.absentExact (inrPart (add t u)) ρ e) = _
    rw [add_inl, add_inr]

/-- **The rules named as open are the old ones, then the new ones that are.** -/
theorem beside_gaps : (beside ck₁ ck₂).gaps (add t u) ρ e v = both (ck₁.gaps t ρ e v) (ck₂.gaps u ρ e v) := by
  show both (ck₁.gaps (Table.inlPart (add t u)) ρ e v) (ck₂.gaps (inrPart (add t u)) ρ e v) = _
  rw [add_inl, add_inr]

def widenList : Listing L₁.Cert → Listing (L₁.sum L₂).Cert
  | .notAsked => .notAsked
  | .exact cs => .exact (cs.map .inl)
  | .inexact cs => .inexact (cs.map .inl)

/-- A status of the first library, read in the sum. The name of the checker is another. -/
def widen (name : String) : Status L₁.Cert L₁.Root → Status (L₁.sum L₂).Cert (L₁.sum L₂).Root
  | .hasResult v us => .hasResult v us
  | .certified c l => .certified (.inl c) (widenList l)
  | .excluded => .excluded
  | .excludedUnknown g => .excludedUnknown ⟨name, g.roots.map (·.map .inl)⟩
  | .noRule => .noRule
  | .noCertificate g => .noCertificate ⟨name, g.roots.map (·.map .inl)⟩
  | .unattainable => .unattainable
  | .notTotal => .notTotal

theorem firstPerRoot_map {C D R S : Type} [DecidableEq R] [DecidableEq S] {f : C → R} {f' : D → S} {g : C → D} {i : R → S}
    (hf : ∀ c, f' (g c) = i (f c)) (hi : ∀ {r s}, i r = i s → r = s) :
    ∀ (cs : List C) (seen : List R), firstPerRoot f' (seen.map i) (cs.map g) = (firstPerRoot f seen cs).map g
  | [], _ => rfl
  | c :: cs, seen => by
    have hm : f' (g c) ∈ seen.map i ↔ f c ∈ seen :=
      ⟨fun h => by obtain ⟨r, hr, he⟩ := List.mem_map.mp h; exact hi (he.trans (hf c)) ▸ hr, fun h => hf c ▸ List.mem_map_of_mem h⟩
    rw [List.map_cons]
    unfold firstPerRoot
    by_cases h : f c ∈ seen
    · rw [ite_eq_left (hm.mpr h), ite_eq_left h]; exact firstPerRoot_map hf hi cs seen
    · rw [ite_eq_right (mt hm.mp h), ite_eq_right h, List.map_cons, hf c]
      exact congrArg _ (firstPerRoot_map hf hi cs (f c :: seen))

/-- The table with no rule. -/
def noRules {R : Type} : Table R := ⟨[], .nil⟩

/-- **With no new rule in the table the status is the old one**: the same evidence, the same listing, and the same claim at a miss. The user reads another name for the
checker, and nothing else. -/
theorem beside_off {s : RootSearch L₂} (direct asked : Bool) :
    ruleStatusAt (beside ck₁ (.ofRootSearch s)) (add t noRules) ρ e v direct asked =
      widen (ck₁.name ++ ", then " ++ s.name) (ruleStatusAt ck₁ t ρ e v direct asked) := by
  have hc : (beside ck₁ (.ofRootSearch s)).check (add t noRules) ρ e v = (ck₁.check t ρ e v).map .inl := by
    rw [beside_check]; exact Option.or_none
  have hx : (beside ck₁ (.ofRootSearch s)).exactAt (add t noRules) ρ e v = ck₁.exactAt t ρ e v := by
    rw [beside_miss.1]; exact Bool.and_true _
  have hg : (beside ck₁ (.ofRootSearch s)).gaps (add t noRules) ρ e v = (ck₁.gaps t ρ e v).map (·.map .inl) := by
    rw [beside_gaps]
    cases ck₁.gaps t ρ e v with
    | none => rfl
    | some l => exact congrArg some (List.append_nil _)
  have hl : (beside ck₁ (.ofRootSearch s)).listAll (add t noRules) ρ e v = (ck₁.listAll t ρ e v).map .inl := by
    show (ck₁.listAll (Table.inlPart (add t noRules)) ρ e v).map _ ++ (s.list (inrPart (add t noRules)).names ρ e v).map _ = _
    rw [add_inl, add_inr, s.list_eq]; exact List.append_nil _
  have he : (beside ck₁ (.ofRootSearch s)).listExact (add t noRules) ρ e v = ck₁.listExact t ρ e v := by
    show (ck₁.listExact (Table.inlPart (add t noRules)) ρ e v && (inrPart (add t noRules)).names.all _) = _
    rw [add_inl, add_inr]; exact Bool.and_true _
  unfold ruleStatusAt
  rw [hc, hx, hg, hl, he]
  cases ck₁.check t ρ e v with
  | none => cases ck₁.exactAt t ρ e v <;> cases direct <;> rfl
  | some c =>
    refine congrArg (Status.certified _) ?_
    cases asked with
    | false => rfl
    | true =>
      have := firstPerRoot_map (f := L₁.root) (f' := (L₁.sum L₂).root) (g := Sum.inl) (fun _ => rfl) Sum.inl.inj (ck₁.listAll t ρ e v) []
      cases ck₁.listExact t ρ e v
      · exact congrArg Listing.inexact this
      · exact congrArg Listing.exact this

/-- The same for "is there any result?". -/
theorem beside_absent_off {s : RootSearch L₂} :
    (beside ck₁ (.ofRootSearch s)).absent (add t noRules) ρ e = (ck₁.absent t ρ e).map .inl ∧
      (beside ck₁ (.ofRootSearch s)).absentExact (add t noRules) ρ e = ck₁.absentExact t ρ e :=
  ⟨beside_absent.trans Option.or_none, (beside_miss (v := .bot)).2.trans (Bool.and_true _)⟩

end Beside

end Cleap.Bridge.M38Rule
