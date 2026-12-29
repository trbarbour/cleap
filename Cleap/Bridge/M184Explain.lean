import Cleap.Bridge.M144Stops
import Cleap.Bridge.M177Client

/-!
# Cleap.Bridge.M184Explain: how much a table's evidence excludes, said on request (step M184, an experiment)

doc/TASK-LEAN-AFTER-1379.md M184; doc/reports/REPORT-M184.md. `#logic_neg_show` says that a value is excluded, and by which evidence. Step M177 turns some of that evidence into a tree of splits, and proves how much the tree excludes: only the value, one side of it, or everything.
Here that is added to the reply, with the names of the query and the places of the guards in its source.

* `#m184_show ans` prints what `#logic_neg_show ans` prints, and does nothing else.
* `#m184_show (explaining) ans` prints the same and then the explanation, or why there is none.

**The reply is finished before the explanation begins**, so nothing that happens there can change it. The tree isn't trusted: Lean's kernel computes `explain` on the query's own term, input and value (`explain_ok`), and an explanation that it doesn't accept isn't shown. One that isn't finished within Lean's limits isn't shown either.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M184Explain

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M168Split (Joint)
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M177Client
open Cleap.Bridge.NegShow (Asked FromExpr)

/-! ## The full and the short tree -/

/-- `Tree` as the table's nodes give it, before the splits that aren't needed go. -/
def fullTree (n : Nat) (guards value : List Con) (c : ValRule.libXV.Cert) : Except Why (Bool × Tree) := do
  match c with
  | .inl _ => .error .absence
  | .inr c =>
    let (withValue, ss) ← nodes c
    if withValue && value.isEmpty then throw .value
    let gs := if withValue then guards ++ value else guards
    let (b, rest) ← node gs gs.length (ss.length + 1) ss (List.replicate n 0)
    if rest.isEmpty then return (withValue, b []) else .error .malformed

/-- **Step M177's tree is the full one, shortened.** -/
theorem adapt_full (n : Nat) (guards value : List Con) (c : ValRule.libXV.Cert) : adapt n guards value c = (fullTree n guards value c).map fun p => (p.1, p.2.prune 0) := by
  unfold adapt fullTree
  cases c with
  | inl _ => rfl
  | inr c =>
    cases hn : nodes c with
    | error w => simp only [hn]; rfl
    | ok p =>
      obtain ⟨v, ss⟩ := p
      simp only [hn, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      split
      · rfl
      · unfold convert
        simp only [bind, Except.bind, pure, Except.pure]
        cases node (if v = true then guards ++ value else guards) (if v = true then guards ++ value else guards).length (ss.length + 1) ss (List.replicate n 0) with
        | error w => rfl
        | ok q =>
          obtain ⟨b, rest⟩ := q
          dsimp only
          cases rest.isEmpty <;> rfl

/-! ## The words -/

/-- An unknown of the tree by its name. The names have the innermost unknown first, and `explanation` has one for each (`NegFind.privateNames`). -/
def nameOf (names : List String) (j : Nat) : String := names.getD j "an unknown without a name"

/-- At least the first number, and at most the second. -/
abbrev Range := Nat × Option Nat

def Range.Has (r : Range) (m : Nat) : Prop := r.1 ≤ m ∧ ∀ h, r.2 = some h → m ≤ h

/-- One assumption about the number `m`. -/
def Allows (a : Assume) (m : Nat) : Prop := if a.above then a.k + 1 ≤ m else m ≤ a.k

/-- One assumption more. -/
def tighten (a : Assume) : Range → Range
  | (lo, hi) => if a.above then (Nat.max lo (a.k + 1), hi) else (lo, some (match hi with | none => a.k | some h => Nat.min h a.k))

theorem tighten_iff : ∀ (a : Assume) (m : Nat) (r : Range), (tighten a r).Has m ↔ Allows a m ∧ r.Has m
  | ⟨_, true, _⟩, _, (_, _) =>
    ⟨fun ⟨h1, h2⟩ => ⟨Nat.le_trans (Nat.le_max_right ..) h1, Nat.le_trans (Nat.le_max_left ..) h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨Nat.max_le.mpr ⟨h2, h1⟩, h3⟩⟩
  | ⟨_, false, _⟩, _, (_, none) => ⟨fun ⟨h1, h2⟩ => ⟨h2 _ rfl, h1, nofun⟩, fun ⟨h1, h2, _⟩ => ⟨h2, fun k hk => by cases hk; exact h1⟩⟩
  | ⟨_, false, _⟩, _, (_, some _) =>
    ⟨fun ⟨h1, h2⟩ => ⟨Nat.le_trans (h2 _ rfl) (Nat.min_le_right ..), h1, fun _ hk => by cases hk; exact Nat.le_trans (h2 _ rfl) (Nat.min_le_left ..)⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h2, fun _ hk => by cases hk; exact Nat.le_min.mpr ⟨h3 _ rfl, h1⟩⟩⟩

/-- **All that a branch assumes about unknown `j`**, in one step. -/
def range (j : Nat) (as : List Assume) : Range := (as.filter (·.unknown == j)).foldr tighten (0, none)

/-- **It says neither more nor less** than the assumptions one by one. -/
theorem range_iff (j m : Nat) (as : List Assume) : (range j as).Has m ↔ ∀ a ∈ as, a.unknown = j → Allows a m := by
  have all : ∀ {bs : List Assume}, (bs.foldr tighten (0, none)).Has m ↔ ∀ a ∈ bs, Allows a m := by
    intro bs
    induction bs with
    | nil => exact iff_of_true ⟨Nat.zero_le m, nofun⟩ nofun
    | cons b bs ih => rw [List.foldr_cons, tighten_iff, ih, List.forall_mem_cons]
  unfold range
  rw [all]
  exact ⟨fun h a ha hj => h a (List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr hj⟩), fun h a ha => h a (List.mem_filter.mp ha).1 (beq_iff_eq.mp (List.mem_filter.mp ha).2)⟩

/-- What a branch assumes, each unknown once. -/
def assumedText (names : List String) (as : List Assume) : String :=
  " and ".intercalate <| (as.map (·.unknown)).eraseDups.map fun j => match nameOf names j, range j as with
    | x, (lo, none) => s!"{x} ≥ {lo}"
    | x, (lo, some hi) => if lo = hi then s!"{x} = {lo}" else if lo = 0 then s!"{x} ≤ {hi}" else s!"{lo} ≤ {x} ≤ {hi}"

/-- "guard 1", "guards 1 and 3", "guards 1, 2 and 3". The places are those in the source, counted from 1. -/
def placesText (gs : List Nat) : String := match (gs.map fun i => toString (i + 1)).reverse with
  | [] => "no guard"
  | [x] => s!"guard {x}"
  | x :: xs => s!"guards {", ".intercalate xs.reverse} and {x}"

/-- **What is excluded**, and no more than that. For `only` it is said that other values are open here. -/
def scopeText (value : Nat) : Joint → String
  | .every => "there is no result at all"
  | .upTo => s!"no result is {value} or less"
  | .from => s!"no result is {value} or more"
  | .only => s!"{value} is no result. This evidence says nothing about any other number"

/-- The same for one case. -/
def caseScope (value : Nat) : M158Value.Scope → String
  | .every => "no result"
  | .upTo => s!"none is {value} or less"
  | .from => s!"none is {value} or more"

/-- A guard of the source, by its rows. An equation has two, each the other one's opposite. -/
def guardText (names : List String) (rows : List Con) (i : Nat) : Option String :=
  let row (r : Con) := NegFind.rowText ((List.range r.cs.length).map (nameOf names)) r.cs r.k
  match rows.filter (·.guard == i + 1) with
  | [] => none
  | [r] => some s!"guard {i + 1}: {row r}"
  | r :: _ => some s!"guard {i + 1}: {(row r).replace " ≤ " " = "}"

/-- At most so many cases are shown. The others are counted. -/
def shownCases : Nat := 8

/-- **The explanation.** `rows` are the guards of the query, and `value` the requested value. -/
def text (names : List String) (rows : List Con) (value : Nat) (says : Says) : String :=
  let (scope, shown, cases) : String × List Nat × List (List Assume × List Nat × String) := match says with
    | .value x => (scopeText value x.scope, x.shown.guards, x.cases.map fun c => (c.assumed, c.guards, caseScope value c.scope))
    | .nothing x => (scopeText value .every, x.shown, x.cases.map fun c => (c.1, c.2, caseScope value .every))
  let lines := cases.map fun (as, gs, s) => s!"  if {assumedText names as}: {s}{if gs.isEmpty then "" else s!", by {placesText gs}"}"
  let more := if lines.length > shownCases then [s!"  and {lines.length - shownCases} more cases"] else []
  let by_ := if shown.isEmpty then "" else s!"\nby {placesText shown} alone:"
  let each := shown.filterMap fun i => (guardText names rows i).map ("  " ++ ·)
  let byCases := if cases.length ≤ 1 then [] else s!"in {cases.length} cases:" :: lines.take shownCases ++ more
  s!"how much is excluded: {scope}{by_}\n{"\n".intercalate (each ++ byCases ++ ["checked by the kernel on the query itself"])}"

/-- Why the evidence isn't turned into a tree. -/
def reasonText : Why → String
  | .noEvidence => "the table has no evidence at this request"
  | .absence => "the evidence is an absence rule, which has no guards to add up"
  | .otherRule => "the evidence goes over the numbers that give this one value, so it is about no other"
  | .value => "the result isn't one unknown, or one more or less, so the value can't be compared with the guards"
  | .choice => "the evidence has a part for each alternative of a choice, and this explanation can only read one"
  | .cycle => "the guards contradict one another in a cycle, and that may take exact integer bound tightening, which adding up guards can't show"
  | .malformed => "the evidence doesn't fit the guards"

/-- Why there is no explanation. -/
def withheld (form reason : String) : String := s!"how much is excluded isn't said ({form}): {reason}"

/-- **The explanation of a table's answer**, or why there is none. A limit of Lean's withholds it. -/
def explanation (a : Asked) : MetaM String := do
  let run : MetaM String := do
    let names ← NegTableGen.operandNames a.type.getAppArgs
    let (form, r) ← convertAnswer a
    match r with
    | .error (.why .noEvidence) => return s!"how much is excluded isn't said: {reasonText .noEvidence}"
    | .error (.why w) => return withheld form (reasonText w)
    | .error (.refused r) => return withheld form r.text
    | .error .kernel => return withheld form "the kernel didn't accept the explanation"
    | .ok c =>
      let some (n, rows) ← NegFind.read? (Nat × List Con) (← mkAppM ``LeastPoint.system #[← mkAppM ``SumFibre.numIx #[← a.env], mkRawNatLit 0, ← a.body]) | return withheld form "the guards aren't read"
      let value ← if a.isValue then do pure ((← NegFind.read? Nat (← mkAppM ``AbsCases.numD #[← mkAppM ``NegTable.Request.v #[a.request]])).getD 0) else pure 0
      -- A query written by hand has no names. Then its unknowns are numbered as in the reply above.
      return text (NegFind.privateNames n names) rows value c.says
  match ← (M144Stops.within (fun r => return r) run).run with
  | .ok s => return s
  | .error .heartbeats => return "how much is excluded isn't said: Lean's heartbeat limit was reached"
  | .error .depth => return "how much is excluded isn't said: Lean's recursion depth limit was reached"

/-- What `#logic_neg_show` says of an answer that is elaborated already. `M184Tests` stops if the command's own text is made in another way. -/
def shownText (a : Asked) : TermElabM String := do
  a.text (← tryCatchRuntimeEx a.settle? fun _ => return none)

/-- **The whole reply.** Without a request it is the installed command's text, from the same function. The answer is elaborated once: a limit that is reached while the explanation is made can't cost the reply. -/
def replyText (e : Term) (explaining : Bool) : TermElabM String := do
  unless explaining do return ← NegShow.answerText e
  let a ← NegShow.ask e
  let reply ← shownText a
  return s!"{reply}\n{← explanation a}"

/-- `#m184_show ans` is `#logic_neg_show ans`. With `(explaining)` the reply also says how much is excluded. -/
syntax (name := m184Show) "#m184_show " (atomic("(" &"explaining" ")") ppSpace)? term : command

@[command_elab m184Show] def elabM184Show : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM (replyText ⟨stx[2]⟩ (stx[1].getNumArgs != 0)))

end Cleap.Bridge.M184Explain
