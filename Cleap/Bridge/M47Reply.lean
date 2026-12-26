import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M47Reply: a reply as one record, proposed by a program and confirmed by the kernel (step M47, a study)

doc/TASK-LEAN-AFTER-654.md, M47; doc/reports/REPORT-M47.md. `#logic_neg_show` reads each part of a reply by reduction in `Meta`, and the kernel
confirms the part afterwards. Here one ordinary function, `valueReply` or `anyReply`, makes the whole reply as a record. A command can run it as a
compiled program. **What the program returns is a proposal and proves nothing.** The kernel decides `Holds` for the very record, on the answer itself.

* `ValueReply`, `AnyReply`: everything that the command shows, as data: the round, the table's rules, the cuts, the status, its explanation, and a rule left out.
* `Holds`: what the kernel confirms. One equation for each part, about the answer.
* `valueReply_holds`, `anyReply_holds`: the function's own reply always holds. So a refusal means that what was run isn't what the function says.
* `ValueHolds.says`, `AnyHolds.says`: what a confirmed status says of the request itself. A miss says only that the search found nothing.
* `of_eq`: another proof of `Holds`, from one equation between the function's reply and the record.
* `text`: the message, a function of the record and of the source's names.

**No command and no table reads this module.**
-/

namespace Cleap.Bridge.M47Reply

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

/-! ## What is confirmed -/

section Details

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}

/-- **What a detail says**, about the request of an outcome. `nothing` says nothing. -/
def ValueDetail.Holds {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) : ValueDetail → Prop
  | .nothing => True
  | .path i n p => outcomePath o = some (i, n, p)
  | .reason r => ValRule.outcomeReason o = some r
  | .lines ls => outcomeLines o = ls
  | .cycle es => outcomeCycle o = es
  | .tree rows => outcomeTree o = rows
  | .valueTree rows => outcomeValueTree o = rows
  | .undecided i w => outcomeUndecided o = some (i, w)
  | .unread u => outcomeUnread o = some u

instance {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) : (d : ValueDetail) → Decidable (d.Holds o)
  | .nothing => .isTrue trivial
  | .path i n p => inferInstanceAs (Decidable (outcomePath o = some (i, n, p)))
  | .reason r => inferInstanceAs (Decidable (ValRule.outcomeReason o = some r))
  | .lines ls => inferInstanceAs (Decidable (outcomeLines o = ls))
  | .cycle es => inferInstanceAs (Decidable (outcomeCycle o = es))
  | .tree rows => inferInstanceAs (Decidable (outcomeTree o = rows))
  | .valueTree rows => inferInstanceAs (Decidable (outcomeValueTree o = rows))
  | .undecided i w => inferInstanceAs (Decidable (outcomeUndecided o = some (i, w)))
  | .unread u => inferInstanceAs (Decidable (outcomeUnread o = some u))

def AnyDetail.Holds {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) : AnyDetail → Prop
  | .nothing => True
  | .cycles ls => outcomeCycles o = ls
  | .cycle es => outcomeCycle o = es
  | .tree rows => outcomeTree o = rows
  | .lineWhy i w => outcomeAnyWhy o = some (i, w)
  | .why w => outcomeWhy o = some w

instance {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req)) : (d : AnyDetail) → Decidable (d.Holds o)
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

/-! ## The program -/

section Program

open KicsLean (Program)

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- **What the kernel confirms of a reply to a value request.** -/
structure ValueHolds {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) (r : ValueReply) : Prop where
  round : rep.j = r.round
  names : tbl.names = r.names
  cuts : ans.cuts = r.cuts
  status : ans.outcome.status = r.status
  detail : r.detail.Holds ans.outcome
  leftOut : LeftOut (outcomeLeftOut ans.outcome) r.leftOut

structure AnyHolds {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) (r : AnyReply a) : Prop where
  round : rep.j = r.round
  names : tbl.names = r.names
  cuts : ans.cuts = r.cuts
  status : ans.outcome.status = r.status
  detail : r.detail.Holds ans.outcome
  leftOut : LeftOut (outcomeAnyLeftOut ans.outcome) r.leftOut

instance valueDecides {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) (r : ValueReply) : Decidable (ValueHolds ans r) :=
  decidable_of_iff (rep.j = r.round ∧ tbl.names = r.names ∧ ans.cuts = r.cuts ∧ ans.outcome.status = r.status ∧ r.detail.Holds ans.outcome ∧
      LeftOut (outcomeLeftOut ans.outcome) r.leftOut)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance anyDecides {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) (r : AnyReply a) : Decidable (AnyHolds ans r) :=
  decidable_of_iff (rep.j = r.round ∧ tbl.names = r.names ∧ ans.cuts = r.cuts ∧ ans.outcome.status = r.status ∧ r.detail.Holds ans.outcome ∧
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

/-- **The whole reply to a value request**, by one run of the search. -/
def valueReply {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : ValueReply :=
  let st := ans.outcome.status
  { round := rep.j, names := tbl.names, cuts := ans.cuts, status := st, detail := valueDetail ans.outcome st
    leftOut := if openValue st then outcomeLeftOut ans.outcome else none }

/-- **The whole reply to a request for any result.** -/
def anyReply {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) : AnyReply a :=
  let st := ans.outcome.status
  let d := anyDetail ans.outcome st
  { round := rep.j, names := tbl.names, cuts := ans.cuts, status := st, detail := d
    leftOut := if openAny st d then outcomeAnyLeftOut ans.outcome else none }

/-! ## Why it holds -/

theorem valueDetail_holds {req : Request q.body} (o : OutcomeG q req.input (Explained ck q tbl req)) (st : Status libXV.Cert libXV.Root) :
    (valueDetail o st).Holds o := by
  unfold valueDetail
  repeat' split
  all_goals first | trivial | rfl | assumption

theorem anyDetail_holds {req : AnyRequest q.body} (o : OutcomeG q req.input (AnyExplained ck q tbl req))
    (st : AnyStatus libXV.Cert libXV.Root (Val a)) : (anyDetail o st).Holds o := by
  unfold anyDetail
  repeat' split
  all_goals first | trivial | rfl | assumption

theorem leftOut_holds (b : Bool) (x : Option RootX) : LeftOut x (if b then x else none) := by
  cases b with
  | false => trivial
  | true => cases x with
    | none => trivial
    | some _ => rfl

/-- **The function's own reply holds.** What is confirmed is thus never refused because of what the function says. -/
theorem valueReply_holds {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : ValueHolds ans (valueReply ans) :=
  ⟨rfl, rfl, rfl, rfl, valueDetail_holds _ _, leftOut_holds _ _⟩

theorem anyReply_holds {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) : AnyHolds ans (anyReply ans) :=
  ⟨rfl, rfl, rfl, rfl, anyDetail_holds _ _, leftOut_holds _ _⟩

/-- **From one equation.** The kernel runs the function once and compares. -/
theorem ValueHolds.of_eq {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply}
    (h : valueReply ans = r) : ValueHolds ans r := h ▸ valueReply_holds ans

theorem AnyHolds.of_eq {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a}
    (h : anyReply ans = r) : AnyHolds ans r := h ▸ anyReply_holds ans

end Program

/-! ## What a confirmed status says of the request -/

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

/-- **A confirmed value status is true of the request**: for any answer of the command's type, however it was made. -/
theorem ValueHolds.says {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply}
    (h : ValueHolds ans r) : ValueSays ck tbl req r.status := by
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

theorem AnyHolds.says {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a}
    (h : AnyHolds ans r) : AnySays ck tbl req r.status := by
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

/-! ## The message -/

/-- The private unknowns' names, outermost first, as many as a tree's numbers. -/
def treeNames (ops : List String) : List Row → List String
  | .split _ _ _ _ us :: _ => (ops.take us.length).reverse
  | _ => []

/-- As the command writes them. -/
def cutsText (cs : List CutEvent) : String :=
  if cs.isEmpty then "none" else ", ".intercalate (cs.map renderCut)

/-- The alternatives' lines, with their certificates. -/
def linesText (ops : List String) (cs : List ValRule.LineCert) (ls : List (List Bool × Nat × Option Reason × List Edge)) : String :=
  "\n".intercalate ((ls.zip cs).zipIdx.map fun (((p, k, r, es), c), i) =>
    let names := NegTableGen.lineNames ops k
    NegTableGen.lineText (i + 1) p names c (r.map (·.render names)) es)

/-- The text of a detail, after a line break; nothing where there is none. `ops` are the operands' names, innermost first. -/
def ValueDetail.text (ops : List String) (st : Status libXV.Cert libXV.Root) : ValueDetail → String
  | .nothing => ""
  | .path i n p => s!"\nthe result is alternative {i} of {n} ({pathText p})"
  | .reason r => s!"\nreason: {r.render ops}"
  | .lines ls => match st with
    | .certified (.inr (.alternatives cs)) _ => s!"\nreason: each of the {cs.length} alternatives excludes it:\n{linesText ops cs ls}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .certified (.inr (.guardsTree ss)) _ => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .valueTree rows => match st with
    | .certified (.inr (.valueTree ss)) _ =>
      s!"\nreason: with the value for the result, every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .undecided i (some u) => s!"\nreason: alternative {i} is {u.render}"
  | .undecided i none => s!"\nreason: alternative {i} is undecided"
  | .unread u => s!"\nreason: {u.render}"

/-- The names for the numbers in a missing answer. -/
def whyNames (ops : List String) : Why → List String
  | .clash _ us => (ops.take us.length).reverse
  | .shared w _ => (ops.take (AnyWitness.openReached w).length).reverse
  | .cycle _ => ops.reverse
  | _ => []

def AnyDetail.text {a : Ty} (ops : List String) (st : AnyStatus libXV.Cert libXV.Root (Val a)) : AnyDetail → String
  | .nothing => ""
  | .cycles ls => match st with
    | .absent (.inr (.alternatives cs)) =>
      s!"\nreason: none of the {cs.length} alternatives has a result:\n{linesText ops cs (ls.map fun (p, k, es) => (p, k, none, es))}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .absent (.inr (.guardsTree ss)) => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .lineWhy i w => match w with
    | .clash .. | .cycle .. | .tree _ =>
      "\nreason: no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table"
    | w => s!"\nreason: alternative {i} is {w.render []}"
  | .why w => s!"\nreason: {w.render (whyNames ops w)}"

def leftOutLine : Option RootX → String
  | none => ""
  | some r => s!"\nbeside the table: {AnyWitness.leftOutText r.label}"

/-- **The message of `#logic_neg_show`**, from the record. -/
def valueText (ops : List String) (r : ValueReply) : String :=
  let privs := match r.status with
    | .hasResult _ us => (ops.take us.length).reverse
    | _ => []
  s!"{r.status.render libXV r.names privs}{r.detail.text ops r.status}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

def anyText {a : Ty} (ops : List String) (r : AnyReply a) : String :=
  let privs := match r.status with
    | .hasResult _ (.generated (.leastNumbers us)) | .hasResult _ (.generated (.sharedNumbers us)) => (ops.take us.length).reverse
    | _ => match r.detail with
      | .why w => whyNames ops w
      | _ => []
  s!"{r.status.render libXV r.names valText privs}{r.detail.text ops r.status}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

end Cleap.Bridge.M47Reply
