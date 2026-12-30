import Cleap.Bridge.REP178Joined
import Cleap.Bridge.REP167Read
import Cleap.Tests.REP157Client
import Cleap.Tests.REP167Queries
import Cleap.Tests.REP178Queries

/-!
# Cleap.Tests.REP178Client: joined matches, the fuel of each level, and their callers (step REP178)

doc/TASK-LEAN-AFTER-1440.md, "REP178"; `Cleap/Bridge/REP178Joined.lean`; doc/reports/REPORT-REP178.md.

1. **The texts**, read from the definitions: a `let` in front, one more level, the other component, a match in a branch.
2. **The proofs** that the generated programs are these texts, at every fuel.
3. **The first difference** from matches that don't join.
4. The fuels 0, one below, exact and one more, against plain functions.
5. **Callers**: a query that draws the pair, and the recursion that step REP167 could not prove. Where its rule fails.
6. The controls: another component, and definitions outside the fragment.
-/

namespace Cleap.Tests.REP178Client

open Cleap.REP178 Cleap.Tests.REP178Queries
open Cleap.Tests.REP167Queries
open Cleap.REP76 (Own)
open KicsLean (ID Supply Valuation Sem)

/-! ## The texts -/

/-- The last two variables. -/
abbrev v0 {Γ : List Shape} {a : Shape} : Var (a :: Γ) a := .z
abbrev v1 {Γ : List Shape} {a b : Shape} : Var (b :: a :: Γ) a := .s .z

/-- **The two levels are one match.** `test` stands right in `split`. -/
theorem joined_text : joined% joined = .split v0 (.test v0 (.var v1) (.lit false)) := rfl
/-- **A `let` in front doesn't separate them.** It only gives the branches the caller's fuel. -/
theorem lead_text : joined% lead = .enter (.split v0 (.test v0 (.leave (.var v1)) (.leave (.lit false)))) := rfl
/-- A `let` between them does, but the second match has only the rest of the fuel. -/
theorem between_text : joined% between = .split v0 (.enter (.test v0 (.leave (.var v1)) (.leave (.lit false)))) := rfl
/-- With both the second match has all the fuel. -/
theorem apart_text : joined% apart =
    .enter (.split v0 (.leave (.enter (.test v0 (.leave (.var v1)) (.leave (.lit false)))))) := rfl
theorem second_text : joined% second = .split v0 (.test v1 (.var v0) (.lit false)) := rfl
/-- **Three levels in one match.** -/
theorem threefold_text : joined% threefold = .split v0 (.split v0 (.test v0 (.var (.s (.s v1))) (.var v1))) := rfl

/-- **A match in a branch** never joins, and it has only the rest of the fuel, with a `let` in front of the outer match too. -/
theorem branch_text : joined% branch =
      .split v0 (.test v0 (.enter (.test v1 (.leave (.lit true)) (.leave (.lit false)))) (.lit false)) ∧
    joined% leadBranch =
      .enter (.split v0 (.test v0 (.test v1 (.leave (.lit true)) (.leave (.lit false))) (.leave (.lit false)))) ∧
    joined% twiceLet =
      .enter (.split v0 (.test v0 (.leave (.enter (.test v1 (.leave (.lit true)) (.leave (.lit false))))) (.leave (.lit false)))) :=
  ⟨rfl, rfl, rfl⟩

/-! ## The proofs -/

/-- **The generated program is the text that was read**, at every fuel and for every tree as argument. -/
theorem joined_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    joined.L n p = (joined% joined).run n n (.cons p .nil) :=
  (joined_agreement% joined) n p

theorem lead_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    lead.L n p = (joined% lead).run n n (.cons p .nil) :=
  (joined_agreement% lead) n p

theorem between_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    between.L n p = (joined% between).run n n (.cons p .nil) :=
  (joined_agreement% between) n p

theorem apart_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    apart.L n p = (joined% apart).run n n (.cons p .nil) :=
  (joined_agreement% apart) n p

theorem second_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    second.L n p = (joined% second).run n n (.cons p .nil) :=
  (joined_agreement% second) n p

/-- One more level. -/
theorem threefold_agrees (n : Nat) (p : Shape.Val (.pair (.pair .bit .bit) .bit)) :
    threefold.L n p = (joined% threefold).run n n (.cons p .nil) :=
  (joined_agreement% threefold) n p

theorem branch_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    branch.L n p = (joined% branch).run n n (.cons p .nil) :=
  (joined_agreement% branch) n p

theorem leadBranch_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    leadBranch.L n p = (joined% leadBranch).run n n (.cons p .nil) :=
  (joined_agreement% leadBranch) n p

theorem twiceLet_agrees (n : Nat) (p : Shape.Val (.pair .bit .bit)) :
    twiceLet.L n p = (joined% twiceLet).run n n (.cons p .nil) :=
  (joined_agreement% twiceLet) n p

theorem direct_agrees (n : Nat) (p : Shape.Val .bit) (q : Shape.Val .bit) :
    direct.L n p q = (joined% direct).run n n (.cons p (.cons q .nil)) :=
  (joined_agreement% direct) n p q

theorem deep_agrees (n : Nat) (p : Shape.Val .bit) (q : Shape.Val .bit) :
    deep.L n p q = (joined% deep).run n n (.cons p (.cons q .nil)) :=
  (joined_agreement% deep) n p q

/-! ## The first difference -/

/-- **From which fuel on nothing is cut.** Each joined level costs one unit more, and matches that are apart cost one in all. -/
theorem needs : (joined% joined).need = 2 ∧ (joined% lead).need = 2 ∧ (joined% between).need = 2 ∧ (joined% apart).need = 1 ∧
    (joined% second).need = 2 ∧ (joined% threefold).need = 3 ∧ (joined% branch).need = 3 ∧ (joined% leadBranch).need = 3 ∧
    (joined% twiceLet).need = 2 ∧ (joined% direct).need = 1 ∧ (joined% deep).need = 2 := by decide +kernel

/-- **On an opened pair joined and separate matches are the same**, at every fuel. -/
theorem opened_same (n : Nat) (u v : Own) : joined.L n (.mk u v) = apart.L n (.mk u v) := by
  rw [joined_agrees, apart_agrees]; rfl

/-- **On an unknown pair they aren't.** The joined match goes on with one unit of fuel less, and the separate one with all of it. -/
theorem hole_rule (n : Nat) (i : ID) :
    joined.L (n + 1) (.hole i) = .choice i [2] (one (joined.L n (.mk (.hole (.arg 0 i)) (.hole (.arg 1 i))))) ∧
    apart.L (n + 1) (.hole i) = .choice i [2] (one (joined.L (n + 1) (.mk (.hole (.arg 0 i)) (.hole (.arg 1 i))))) := by
  rw [opened_same, opened_same, joined_agrees, apart_agrees, apart_agrees, apart_agrees]; exact ⟨rfl, rfl⟩

/-! ## Fuels -/

/-- The unknown that a query draws first, and its components. -/
abbrev i : ID := .prog [0]
/-- The unknowns `ps` are pairs, and the bits that `f` gives. -/
def given (ps : List ID) (f : ID → Bool) : Valuation := fun j => if j ∈ ps then .app 0 [.app 0 [], .app 0 []] else .app (f j).toNat []

/-- For the four pairs of bits: how often a program says what the function `f` says, and how often it is cut. -/
def table (F : Nat → Shape.Val (.pair .bit .bit) → Own) (f : Bool → Bool → Bool) : List (Nat × Nat) := [0, 1, 2, 3, 4].map fun n =>
  let said := [(false, false), (false, true), (true, false), (true, true)].map fun (a, b) =>
    (KicsLean.Bool.L.sem (given [i] fun j => if j = ID.arg 0 i then a else b) (F n (.hole i)).toRef, f a b)
  (said.countP fun (s, b) => s = Sem.value b, said.countP fun (s, _) => s = Sem.cut)

/-- **At the needed fuel every answer is right, and one below something is cut.** The fuels are 0 to 4. No answer is wrong. The
first difference between joined and separate matches is at fuel 1. -/
theorem tables : table joined.L (· && ·) = [(0, 4), (0, 4), (4, 0), (4, 0), (4, 0)] ∧
    table lead.L (· && ·) = [(0, 4), (0, 4), (4, 0), (4, 0), (4, 0)] ∧
    table between.L (· && ·) = [(0, 4), (0, 4), (4, 0), (4, 0), (4, 0)] ∧
    table apart.L (· && ·) = [(0, 4), (4, 0), (4, 0), (4, 0), (4, 0)] ∧
    table second.L (· && ·) = [(0, 4), (0, 4), (4, 0), (4, 0), (4, 0)] ∧
    table branch.L (· && ·) = [(0, 4), (0, 4), (2, 2), (4, 0), (4, 0)] ∧
    table leadBranch.L (· && ·) = [(0, 4), (0, 4), (2, 2), (4, 0), (4, 0)] ∧
    table twiceLet.L (· && ·) = [(0, 4), (0, 4), (4, 0), (4, 0), (4, 0)] := by decide +kernel

/-- The same for the eight values of the threefold pair. -/
theorem threefold_table : ([0, 1, 2, 3, 4].map fun n =>
    let said := [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun d =>
      (KicsLean.Bool.L.sem (given [i, .arg 0 i] fun j => if j = ID.arg 0 (.arg 0 i) then a else if j = ID.arg 1 (.arg 0 i) then b else d)
        (threefold.L n (.hole i)).toRef, if a then d else b)
    (said.countP fun (s, b) => s = Sem.value b, said.countP fun (s, _) => s = Sem.cut)) =
    [(0, 8), (0, 8), (0, 8), (8, 0), (8, 0)] := by decide +kernel

/-! ## Callers -/

/-- **A query that draws the pair** has the text of the definition that it calls, and is whole from its need on. -/
theorem anyJoined_agrees (n : Nat) (s : Supply) :
    anyJoined.L n s = (joined% joined).run n n (.cons (.hole (Supply.idAt 0 s)) .nil) := joined_agrees n _
theorem anyLead_agrees (n : Nat) (s : Supply) :
    anyLead.L n s = (joined% lead).run n n (.cons (.hole (Supply.idAt 0 s)) .nil) := lead_agrees n _
theorem anyJoined_whole (n : Nat) (h : 2 ≤ n) (s : Supply) : REP96.Whole (anyJoined.L n s).toRef :=
  anyJoined_agrees n s ▸ run_whole _ (needs.1 ▸ h) (e := .cons (a := .pair .bit .bit) _ .nil) ⟨Shape.hole_whole _ _, trivial⟩

/-- **The recursion that step REP167 read and could not prove.** Its call `direct b (calling k b)` is one match, whose branches use
no fuel, so `writes_called` closes the gap. -/
theorem calling_follows : REP157.Follows (m := 1) (fun n s x e => calling.L n s x (e 0)) (recursion% calling) := by
  refine REP157.Rec.follows (fun k n s x e => calling.G (fun s b x => k s x fun _ => b) n s (e 0) x)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
  · intro k n s i e
    rw [show e = fun _ => e 0 from funext fun | ⟨0, _⟩ => rfl]
    exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  · intro k n s x e c h
    refine .bind (body := fun y => KicsLean.ensure.L n y.toRef
      (direct.L n (e 0) (calling.G (fun s b x => k s x fun _ => b) n (Supply.site 1 s) (e 0) x))) .free fun y => .post (.var 0 rfl) ?_
    refine .bind (body := fun r => direct.L n (e 0) r) (.self h rfl _ (fun _ => e 0) fun _ => rfl) fun r => ?_
    refine .inside ?_
    exact writes_called (x := .z) (t := .var (.s .z)) (f := .lit false) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (e := .cons (a := .bit) (e 0) (.cons (a := .bit) r .nil)) (direct_agrees n _ _) (.var _ rfl) (.lit false) (.var _ rfl)

/-- **Two adjacent matches in the called definition break the reader of step REP167.** It puts the inner one into its text with all
the fuel, and the program has one unit less there. The number is 1, `b` is unknown, and all bits are `true`. -/
theorem callingDeep_rows : ([0, 1, 2, 3].map fun n =>
    (KicsLean.Bool.L.sem (given [] fun _ => true) (callingDeep.L n Supply.root (.succ .zero) (.hole (.prog [7]))).toRef,
      KicsLean.Bool.L.sem (given [] fun _ => true)
        ((recursion% callingDeep).run n (.succ .zero) Supply.root fun _ => .hole (.prog [7])))) =
    [(.cut, .cut), (.cut, .value true), (.value true, .value true), (.value true, .value true)] := by decide +kernel
theorem callingDeep_fails : ¬ REP157.Follows (m := 1) (fun n s x e => callingDeep.L n s x (e 0)) (recursion% callingDeep) := by
  intro h
  have := congrArg (KicsLean.Bool.L.sem (given [] fun _ => true)) (h 1 Supply.root (.succ .zero) fun _ => .hole (.prog [7]))
  exact absurd this (by decide +kernel)

/-- error: recursion_agreement%: the program of `Cleap.Tests.REP178Queries.deep` is itself a match on a parameter, with a body `Cleap.Tests.REP178Queries.deep.G` of its own. There is no rule for that. A `let` in front of the match avoids it -/
#guard_msgs in example := recursion_agreement% callingDeep

/-- **The premise of `writes_called` fails there**: a branch with a match uses fuel. -/
theorem not_still : ¬ (Text.enter (.test v1 (.lit true) (.lit false)) : Text [.bit, .bit]).still := by
  intro h
  have := congrArg (fun t => KicsLean.Bool.L.sem (given [] fun _ => true) t.toRef)
    (h 0 0 1 1 (.cons (a := .bit) .true (.cons (a := .bit) (.hole i) .nil)))
  exact absurd this (by decide +kernel)

/-! ## The controls -/

/-- The text of `lead` is right for `joined` too, since their branches use no fuel. -/
theorem joined_lead (n : Nat) (p : Shape.Val (.pair .bit .bit)) : joined.L n p = (joined% lead).run n n (.cons p .nil) :=
  (joined_agreement% joined for lead) n p

/-- **The two components aren't the same.** -/
theorem components : KicsLean.Bool.L.sem (given [] fun _ => true) (joined.L 0 (.mk .true (.hole i))).toRef = .value true ∧
    KicsLean.Bool.L.sem (given [] fun _ => true) (second.L 0 (.mk .true (.hole i))).toRef = .cut := by decide +kernel
/-- error: joined_agreement%: the text has a joined match on a bit here, and the generated program has
  joined.L n (Prod.L.mk u v) -/
#guard_msgs in example := joined_agreement% joined for second
/-- error: joined_agreement%: the text has the end of a match here, and the generated program has
  joined.L n (Prod.L.mk u v) -/
#guard_msgs in example := joined_agreement% joined for apart
/-- error: joined_agreement%: the text has the end of a match here, and the generated program has
  branch.M2.L n (fun x => Bool.L.false) (fun x => Bool.L.true) v -/
#guard_msgs in example := joined_agreement% branch for twiceLet
/-- error: joined_agreement%: `Cleap.Tests.REP178Queries.joined` and `Cleap.Tests.REP178Queries.threefold` have different parameters -/
#guard_msgs in example := joined_agreement% joined for threefold
/-- error: joined%: a use of `Cleap.Tests.REP178Queries.deep` is not in the fragment:
  LogicSkel.Cleap.Tests.REP178Queries.deep d c -/
#guard_msgs in example := joined% other
/-- error: joined%: a match on `a`, which is known there -/
#guard_msgs in example := joined% again
/-- error: joined%: the parameter `n` isn't made of bits and pairs:
  Std.N -/
#guard_msgs in example := joined% number
/-- error: joined%: the value of `p` isn't a variable:
  Logic.free -/
#guard_msgs in example := joined% anyJoined
/-- error: joined%: `nothing` is not a `@[logic]` definition -/
#guard_msgs in example := joined% nothing

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP178Client.joined_agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms joined_agrees
/-- info: 'Cleap.Tests.REP178Client.leadBranch_agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms leadBranch_agrees
/-- info: 'Cleap.Tests.REP178Client.threefold_agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms threefold_agrees
/-- info: 'Cleap.Tests.REP178Client.hole_rule' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms hole_rule
/-- info: 'Cleap.Tests.REP178Client.anyJoined_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms anyJoined_whole
/-- info: 'Cleap.Tests.REP178Client.calling_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms calling_follows
/-- info: 'Cleap.Tests.REP178Client.callingDeep_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms callingDeep_fails

end Cleap.Tests.REP178Client
