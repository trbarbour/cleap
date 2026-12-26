import Cleap.Bridge.M7Any
import Cleap.Bridge.M7Member

/-!
# Cleap.Bridge.M65Reply: a whole reply, valid or exactly what is displayed (step M65, a study)

doc/TASK-LEAN-AFTER-726.md, M65; doc/reports/REPORT-M65.md. `#logic_neg_show` confirms a reply part by part: the status, then each explanation,
then the cuts. Here one function, `valueReply` or `anyReply`, says what is displayed for an answer, as one record. So one equation with that function
confirms everything at once. Nothing here is meant to be compiled: `scripts/m65` reads the record by reduction in `Meta`.

Two things are kept apart:

* **Valid** (`ValueValid`, `AnyValid`): each part shown is true of this answer. Several records can be valid: an explanation can be left out, or be
  another true one.
* **Exact** (`valueReply ans = r`): this is the very record that the command displays. Then it is valid (`ValueValid.of_eq`), and nothing is left out.

`ValueValid.fixed` says how far they can differ: only in the explanation and in the rule left out. `ValueValid.says` says what a valid status claims
of the request itself; a miss says only that the search found nothing.

**No command and no table reads this module.**
-/

namespace Cleap.Bridge.M65Reply

open Cleap.Source (Ctx Ty Tm Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV Reason)
open Cleap.Bridge.Diff (Edge)
open Cleap.Bridge.LeastPoint (Row)
open Cleap.Bridge.ValueAnswer (Unread outcomeUnread)
open Cleap.Bridge.AnyWitness (Why outcomeWhy outcomeLeftOut outcomeAnyLeftOut)
open Cleap.Bridge.LineMember
open Cleap.Bridge.AbsCases (RootX)
open KicsLean.Graph (CutEvent)

/-! ## The record -/

/-- What stands beside the status of a requested value. -/
inductive ValueDetail where
  | nothing
  /-- The alternative that gives the value: its number, how many there are, its path. -/
  | path (i n : Nat) (p : List Bool)
  | reason (r : Reason)
  | lines (ls : List (List Bool × Nat × Option Reason × List Edge))
  | cycle (es : List Edge)
  | tree (rows : List Row)
  | valueTree (rows : List Row)
  | undecided (i : Nat) (why : Option Unread)
  | unread (u : Unread)
  deriving DecidableEq

/-- What stands beside the status of a request for any result. -/
inductive AnyDetail where
  | nothing
  | cycles (ls : List (List Bool × Nat × List Edge))
  | cycle (es : List Edge)
  | tree (rows : List Row)
  | lineWhy (i : Nat) (w : Why)
  | why (w : Why)
  deriving DecidableEq

/-- **Everything that is shown**, for a status `S` with a detail `D`. -/
structure Reply (S D : Type) where
  round : Nat
  names : List libXV.Root
  cuts : List CutEvent
  status : S
  detail : D
  leftOut : Option RootX
  deriving DecidableEq

abbrev ValueReply : Type := Reply (Status libXV.Cert libXV.Root) ValueDetail
abbrev AnyReply (a : Ty) : Type := Reply (AnyStatus libXV.Cert libXV.Root (Val a)) AnyDetail

/-! ## What is valid -/

section Details

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}

/-- **What a detail says**, about the request of an outcome. `nothing` says nothing. -/
def ValueDetail.Valid {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) : ValueDetail → Prop
  | .nothing => True
  | .path i n p => outcomePath o = some (i, n, p)
  | .reason r => ValRule.outcomeReason o = some r
  | .lines ls => outcomeLines o = ls
  | .cycle es => outcomeCycle o = es
  | .tree rows => outcomeTree o = rows
  | .valueTree rows => outcomeValueTree o = rows
  | .undecided i w => outcomeUndecided o = some (i, w)
  | .unread u => outcomeUnread o = some u

instance {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) : (d : ValueDetail) → Decidable (d.Valid o)
  | .nothing => .isTrue trivial
  | .path i n p => inferInstanceAs (Decidable (outcomePath o = some (i, n, p)))
  | .reason r => inferInstanceAs (Decidable (ValRule.outcomeReason o = some r))
  | .lines ls => inferInstanceAs (Decidable (outcomeLines o = ls))
  | .cycle es => inferInstanceAs (Decidable (outcomeCycle o = es))
  | .tree rows => inferInstanceAs (Decidable (outcomeTree o = rows))
  | .valueTree rows => inferInstanceAs (Decidable (outcomeValueTree o = rows))
  | .undecided i w => inferInstanceAs (Decidable (outcomeUndecided o = some (i, w)))
  | .unread u => inferInstanceAs (Decidable (outcomeUnread o = some u))

def AnyDetail.Valid {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) : AnyDetail → Prop
  | .nothing => True
  | .cycles ls => outcomeCycles o = ls
  | .cycle es => outcomeCycle o = es
  | .tree rows => outcomeTree o = rows
  | .lineWhy i w => outcomeAnyWhy o = some (i, w)
  | .why w => outcomeWhy o = some w

instance {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) : (d : AnyDetail) → Decidable (d.Valid o)
  | .nothing => .isTrue trivial
  | .cycles ls => inferInstanceAs (Decidable (outcomeCycles o = ls))
  | .cycle es => inferInstanceAs (Decidable (outcomeCycle o = es))
  | .tree rows => inferInstanceAs (Decidable (outcomeTree o = rows))
  | .lineWhy i w => inferInstanceAs (Decidable (outcomeAnyWhy o = some (i, w)))
  | .why w => inferInstanceAs (Decidable (outcomeWhy o = some w))

/-- A rule left out is claimed only where one is named. -/
def LeftOut (found : Option RootX) : Option RootX → Prop
  | none => True
  | some r => found = some r

instance (found : Option RootX) : (r : Option RootX) → Decidable (LeftOut found r)
  | none => .isTrue trivial
  | some r => inferInstanceAs (Decidable (found = some r))

end Details

/-! ## What is displayed -/

section Program

open KicsLean (Program)

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **Each part shown is true** of the answer to a value request. -/
structure ValueValid {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) (r : ValueReply) : Prop where
  round : rep.j = r.round
  names : tbl.names = r.names
  cuts : ans.cuts = r.cuts
  status : ans.outcome.status = r.status
  detail : r.detail.Valid ans.outcome
  leftOut : LeftOut (outcomeLeftOut ans.outcome) r.leftOut

structure AnyValid {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) (r : AnyReply a) : Prop where
  round : rep.j = r.round
  names : tbl.names = r.names
  cuts : ans.cuts = r.cuts
  status : ans.outcome.status = r.status
  detail : r.detail.Valid ans.outcome
  leftOut : LeftOut (outcomeAnyLeftOut ans.outcome) r.leftOut

instance valueDecides {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) (r : ValueReply) : Decidable (ValueValid ans r) :=
  decidable_of_iff (rep.j = r.round ∧ tbl.names = r.names ∧ ans.cuts = r.cuts ∧ ans.outcome.status = r.status ∧ r.detail.Valid ans.outcome ∧
      LeftOut (outcomeLeftOut ans.outcome) r.leftOut)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance anyDecides {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) (r : AnyReply a) : Decidable (AnyValid ans r) :=
  decidable_of_iff (rep.j = r.round ∧ tbl.names = r.names ∧ ans.cuts = r.cuts ∧ ans.outcome.status = r.status ∧ r.detail.Valid ans.outcome ∧
      LeftOut (outcomeAnyLeftOut ans.outcome) r.leftOut)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- The detail that belongs to a status, as `#logic_neg_show` chooses it. -/
def valueDetail {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) :
    Status libXV.Cert libXV.Root → ValueDetail
  | .hasResult .. => match outcomePath o with
    | some (i, n, p) => .path i n p
    | none => .nothing
  | .certified (.inr (.alternatives _)) _ => .lines (outcomeLines o)
  | .certified (.inr (.guardsCycle ..)) _ => .cycle (outcomeCycle o)
  | .certified (.inr (.guardsTree _)) _ => .tree (outcomeTree o)
  | .certified (.inr (.valueTree _)) _ => .valueTree (outcomeValueTree o)
  | .certified (.inr _) _ => match ValRule.outcomeReason o with
    | some r => .reason r
    | none => .nothing
  | .noRule | .noCertificate _ => match outcomeUndecided o with
    | some (i, w) => .undecided i w
    | none => match outcomeUnread o with
      | some u => .unread u
      | none => .nothing
  | _ => .nothing

def anyDetail {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) :
    AnyStatus libXV.Cert libXV.Root (Val a) → AnyDetail
  | .absent (.inr (.alternatives _)) => .cycles (outcomeCycles o)
  | .absent (.inr (.guardsCycle ..)) => .cycle (outcomeCycle o)
  | .absent (.inr (.guardsTree _)) => .tree (outcomeTree o)
  | .noRule | .noCertificate _ => match outcomeAnyWhy o with
    | some (i, w) => .lineWhy i w
    | none => match outcomeWhy o with
      | some w => .why w
      | none => .nothing
  | _ => .nothing

/-- Whether a rule left out is looked for beside a value's status. -/
def openValue : Status libXV.Cert libXV.Root → Bool
  | .noRule | .noCertificate _ => true
  | _ => false

/-- The same for any result: not where the reason is a refutation already. -/
def openAny : AnyStatus libXV.Cert libXV.Root (Val a) → AnyDetail → Bool
  | .noRule, .why w | .noCertificate _, .why w => !w.refuted
  | .noRule, _ | .noCertificate _, _ => true
  | _, _ => false

/-- **The whole reply to a value request**, as the command displays it. -/
def valueReply {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : ValueReply :=
  let st := ans.outcome.status
  { round := rep.j, names := tbl.names, cuts := ans.cuts, status := st, detail := valueDetail ans.outcome st
    leftOut := if openValue st then outcomeLeftOut ans.outcome else none }

/-- **The whole reply to a request for any result**, as the command displays it. -/
def anyReply {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) : AnyReply a :=
  let st := ans.outcome.status
  let d := anyDetail ans.outcome st
  { round := rep.j, names := tbl.names, cuts := ans.cuts, status := st, detail := d
    leftOut := if openAny st d then outcomeAnyLeftOut ans.outcome else none }

/-! ## Every true explanation, not only the displayed one -/

/-- **All explanations that are true of an outcome**, whether they belong to its status or not. An empty cycle or tree is one too: it says that the
outcome has none. -/
def trueValueDetails {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) : List ValueDetail :=
  [.nothing, .lines (outcomeLines o), .cycle (outcomeCycle o), .tree (outcomeTree o), .valueTree (outcomeValueTree o)] ++
    ((outcomePath o).map fun (i, n, p) => .path i n p).toList ++ ((ValRule.outcomeReason o).map .reason).toList ++
    ((outcomeUndecided o).map fun (i, w) => .undecided i w).toList ++ ((outcomeUnread o).map .unread).toList

def trueAnyDetails {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) : List AnyDetail :=
  [.nothing, .cycles (outcomeCycles o), .cycle (outcomeCycle o), .tree (outcomeTree o)] ++
    ((outcomeAnyWhy o).map fun (i, w) => .lineWhy i w).toList ++ ((outcomeWhy o).map .why).toList

theorem mem_trueValueDetails {req : Request q.body} {o : OutcomeG q req.input (Explained ck q tbl req)} {d : ValueDetail} :
    d ∈ trueValueDetails o ↔ d.Valid o := by
  cases d <;> simp [trueValueDetails, ValueDetail.Valid]
  all_goals first
    | exact eq_comm
    | exact ⟨fun ⟨_, _, _, h, rfl, rfl, rfl⟩ => h, fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩⟩
    | exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => h, fun h => ⟨_, _, h, rfl, rfl⟩⟩

theorem mem_trueAnyDetails {req : AnyRequest q.body} {o : OutcomeG q req.input (AnyExplained ck q tbl req)} {d : AnyDetail} :
    d ∈ trueAnyDetails o ↔ d.Valid o := by
  cases d <;> simp [trueAnyDetails, AnyDetail.Valid]
  all_goals first
    | exact eq_comm
    | exact ⟨fun ⟨_, _, _, h, rfl, rfl, rfl⟩ => h, fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩⟩
    | exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => h, fun h => ⟨_, _, h, rfl, rfl⟩⟩

/-! ## Exact is valid, and how much more it is -/

theorem valueDetail_valid {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) (st : Status libXV.Cert libXV.Root) :
    (valueDetail o st).Valid o := by
  unfold valueDetail
  repeat' split
  all_goals first | trivial | rfl | assumption

theorem anyDetail_valid {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req))
    (st : AnyStatus libXV.Cert libXV.Root (Val a)) : (anyDetail o st).Valid o := by
  unfold anyDetail
  repeat' split
  all_goals first | trivial | rfl | assumption

theorem leftOut_valid (b : Bool) (x : Option RootX) : LeftOut x (if b then x else none) := by
  cases b with
  | false => trivial
  | true => cases x with
    | none => trivial
    | some _ => rfl

/-- **What is displayed is valid.** -/
theorem valueReply_valid {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : ValueValid ans (valueReply ans) :=
  ⟨rfl, rfl, rfl, rfl, valueDetail_valid _ _, leftOut_valid _ _⟩

theorem anyReply_valid {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) : AnyValid ans (anyReply ans) :=
  ⟨rfl, rfl, rfl, rfl, anyDetail_valid _ _, leftOut_valid _ _⟩

/-- **One equation gives everything.** -/
theorem ValueValid.of_eq {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply}
    (h : valueReply ans = r) : ValueValid ans r := h ▸ valueReply_valid ans

theorem AnyValid.of_eq {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a}
    (h : anyReply ans = r) : AnyValid ans r := h ▸ anyReply_valid ans

/-- **One equation for a record that names no rule left out.** It doesn't say that there is none, and so the search for one isn't repeated. Everything else
is as displayed. -/
theorem ValueValid.of_core {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply}
    (h : { valueReply ans with leftOut := none } = r) : ValueValid ans r :=
  have v := valueReply_valid ans
  h ▸ ⟨v.round, v.names, v.cuts, v.status, v.detail, trivial⟩

theorem AnyValid.of_core {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a}
    (h : { anyReply ans with leftOut := none } = r) : AnyValid ans r :=
  have v := anyReply_valid ans
  h ▸ ⟨v.round, v.names, v.cuts, v.status, v.detail, trivial⟩

/-- **Where a valid record can differ from the displayed one**: only in the explanation and in the rule left out. -/
theorem ValueValid.fixed {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply} (h : ValueValid ans r) :
    r = { valueReply ans with detail := r.detail, leftOut := r.leftOut } := by
  cases r; cases h; simp_all [valueReply]

theorem AnyValid.fixed {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a} (h : AnyValid ans r) :
    r = { anyReply ans with detail := r.detail, leftOut := r.leftOut } := by
  cases r; cases h; simp_all [anyReply]

end Program

/-! ## What a valid status says of the request -/

section Says

open Cleap.Source (Derives Total)
open KicsLean (Program)

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **What each status claims about the request itself**, without the reply. A miss says what the search did, and nothing about results. -/
def ValueSays (ck : TableChecker libXV) (tbl : Table libXV.Root) {body : Tm Γ a} (req : Request body) : Status libXV.Cert libXV.Root → Prop
  | .hasResult v us => v = req.v.num?.getD 0 ∧ Reaches us (Inp.env req.input) body req.v
  | .certified c _ => libXV.root c ∈ tbl.names ∧ libXV.Adm c (Inp.env req.input) body req.v ∧ ¬ Derives (Inp.env req.input) body req.v
  | .excluded => ¬ Derives (Inp.env req.input) body req.v ∧ ck.check tbl (Inp.env req.input) body req.v = none
  | .excludedUnknown _ => ¬ Derives (Inp.env req.input) body req.v ∧ ck.check tbl (Inp.env req.input) body req.v = none
  | .noRule => ∀ c, libXV.root c ∈ tbl.names → ¬ libXV.Adm c (Inp.env req.input) body req.v
  | .noCertificate _ => ck.check tbl (Inp.env req.input) body req.v = none
  | .unattainable | .notTotal => ¬ Inp.Total req.input

def AnySays (ck : TableChecker libXV) (tbl : Table libXV.Root) {body : Tm Γ a} (req : AnyRequest body) :
    AnyStatus libXV.Cert libXV.Root (Val a) → Prop
  | .absent c => libXV.root c ∈ tbl.names ∧ Cleap.Bridge.AbsRules.Excl (Inp.env req.input) body
  | .hasResult v _ => Total v ∧ Derives (Inp.env req.input) body v
  | .noRule => ∀ c, libXV.root c ∈ tbl.names → libXV.scope c = .noResult → ¬ ∀ v, libXV.Adm c (Inp.env req.input) body v
  | .noCertificate _ => ck.absent tbl (Inp.env req.input) body = none
  | .unattainable | .notTotal => ¬ Inp.Total req.input

/-- **A valid status is true of the request**: for any answer of the command's type, however it was made. -/
theorem ValueValid.says {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply}
    (h : ValueValid ans r) : ValueSays ck tbl req r.status := by
  rw [← h.status]
  cases ans.outcome with
  | unattainable hu n => cases n <;> exact hu
  | «at» ρ hρ hin r =>
    show ValueSays ck tbl req r.status
    unfold Explained.status
    cases r.member with
    | some m => exact ⟨rfl, m.reach⟩
    | none =>
      show ValueSays ck tbl req r.ruleStatus
      obtain ⟨reply, know, _, tree, trees, _, _, _, ex, _⟩ := r
      cases reply with
      | certified n hv hn =>
        obtain ⟨c, hc, _⟩ := ex
        subst hc
        have ⟨hr, ha⟩ := trees c rfl
        exact ⟨hr, ha, libXV.excl ha req.obs⟩
      | excluded hv hg =>
        have hd : ¬ Derives (Inp.env req.input) q.body req.v := fun hd => hg ⟨req.obs, hin ▸ hd⟩
        cases know <;> exact ⟨hd, ex.1⟩
      | unanswered why =>
        cases why with
        | noRule hn => exact fun c hc ha => hn ⟨libXV.root c, hc⟩ ⟨c, rfl, hin ▸ ha⟩
        | noCertificate => exact ex.2

theorem AnyValid.says {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a}
    (h : AnyValid ans r) : AnySays ck tbl req r.status := by
  rw [← h.status]
  cases ans.outcome with
  | unattainable hu n => cases n <;> exact hu
  | «at» ρ hρ hin r =>
    cases r with
    | absent A => exact ⟨A.enabled, A.excl⟩
    | hasResult w p => exact ⟨w.total, w.mem⟩
    | noRule hx hn => exact hn
    | noCertificate hx hn => exact hn

end Says

end Cleap.Bridge.M65Reply
