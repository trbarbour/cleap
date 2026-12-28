import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M145Equal
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M143ATests: what steps M143 to M146 brought to `#logic_neg_find` and `#logic_neg_show` (step M143A)

doc/reports/REPORT-M143A.md. Tim approved the four on 28 December 2026 (doc/DECISION-M143-M146.md). `NegFindTests` and `M144Tests` have the rest: each reason to ask the table, and both stops at every stage.
-/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.NegFind

namespace Cleap.Tests.M143ATests

/-! ## Totals (step M143)

Ada works on three days, at most `day` hours on each and at least 2 on the first. The result is what she works in all. The table has no rule for it. -/

@[logic] def total : N :=
  let day : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(2 ≤ a) &> atom!(a ≤ day) &> atom!(b ≤ day) &> atom!(c ≤ day) &> Cleap.Std.add a (Cleap.Std.add b c)
#guard_msgs (drop info) in #logic_graph total public day
#guard_msgs (drop info) in #logic_neg_table total rules [guardAtom, letFree]
def run : RunReport total.ctx total.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 7, with a = 2, b = 2 and c = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value (total.input 3) (.ofNat 7)) run
/-! No plan has ten hours, or one. -/
/--
info: this value is excluded, since these can't hold together:
  guard 2: a ≤ 3
  guard 3: b ≤ 3
  guard 4: c ≤ 3
  the requested value: 10 ≤ a + b + c
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value (total.input 3) (.ofNat 10)) run
/--
info: this value is excluded, since these can't hold together:
  guard 1: 2 ≤ a
  the requested value: a + b + c ≤ 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value (total.input 3) (.ofNat 1)) run
/-! The size of the numbers costs nothing. -/
/--
info: this value is excluded, since these can't hold together:
  guard 2: a ≤ 1000000000000000000000000000000
  guard 3: b ≤ 1000000000000000000000000000000
  guard 4: c ≤ 1000000000000000000000000000000
  the requested value: 3000000000000000000000000000001 ≤ a + b + c
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value (total.input (10 ^ 30)) (.ofNat (3 * 10 ^ 30 + 1))) run

/-! **Only a requested value is read in this way.** "Any result" of a total of three, a request for every rule, one with its own answer and an undefined input go to the table as before. -/

/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
reason: undecided: no witness is looked for, since the result is not read as a sum of numbers
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find total.replyAny (Request.any (total.input 3)) run
/--
info: asked the query's table, as `#logic_neg_show` does, since the request asks for every rule that applies:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value (total.input 3) (.ofNat 10) (listAll := true)) run
/--
info: asked the query's table, as `#logic_neg_show` does, since an input isn't defined:
unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find total.reply (Request.value .bot (.ofNat 7)) run

/-- A sum in a choice. -/
@[logic] def either : N :=
  let a : N := free; let b : N := free; (atom!(a ≤ 1) &> Cleap.Std.add a a) <|> (atom!(b ≤ 1) &> b)
#guard_msgs (drop info) in #logic_graph either
#guard_msgs (drop info) in #logic_neg_table either rules [guardAtom, letFree, alternatives]
def runE : RunReport either.ctx either.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
/--
info: asked the query's table, as `#logic_neg_show` does, since the query isn't a plain list of guards with a sum as its result:
has a result: 2, with a = 1 and b = 0 (checked: every guard holds there, and the result is the requested value)
the result is alternative 1 of 2 (left)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_find either.reply (Request.value either.input (.ofNat 2)) runE

/-! ## One limit for every number (step M145) -/

/-- The longer limits are the ones that step M145's theorems are about. -/
example : evenLimits = M145Equal.wider limits 1024 1024 := rfl

/-- `2c·a = 2c·b + c` for `c = 10⁷⁷`: the last sum needs 257 bits. Step LU4's limit was 256, and the table was asked. -/
@[logic] def far : N :=
  let a : N := free; let b : N := free
  atom!(200000000000000000000000000000000000000000000000000000000000000000000000000000 * a =
    200000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 100000000000000000000000000000000000000000000000000000000000000000000000000000) &> a
#guard_msgs (drop info) in #logic_graph far
#guard_msgs (drop info) in #logic_neg_table far rules [guardAtom, letFree]
def runF : RunReport far.ctx far.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
/--
info: no result at this input, since these can't hold together:
  guard 1: 200000000000000000000000000000000000000000000000000000000000000000000000000000·a ≤ 200000000000000000000000000000000000000000000000000000000000000000000000000000·b + 100000000000000000000000000000000000000000000000000000000000000000000000000000
  guard 1: 200000000000000000000000000000000000000000000000000000000000000000000000000000·b + 100000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 200000000000000000000000000000000000000000000000000000000000000000000000000000·a
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find far.replyAny (Request.any far.input) runF

/-! ## The commands as data -/

section Data

open Lean Meta Elab
open M144Stops (Stage)

/-- `x` as in a command, with Lean's usual heartbeat limit and this token. -/
def fresh {α : Type} (x : MetaM α) (token? : Option IO.CancelToken := none) : TermElabM α := do
  M128Verdict.countAnew
  let before ← IO.getNumHeartbeats
  let a ← withOptions NegShow.options <| withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth, cancelTk? := token? <|> c.cancelTk? }) x
  IO.setNumHeartbeats before
  return a

/-- What becomes of `x`, and of its error. An interruption is caught here only, outside of `x`: `MetaM` itself never catches one. -/
def outcome (x : MetaM String) (token? : Option IO.CancelToken := none) : TermElabM String :=
  fresh (token? := token?) fun c s => fun c' s' => do
    try x c s c' s' catch e => if e.isInterrupt then return "interrupted" else return s!"thrown: {((← e.toMessageData.toString).splitOn "\n").head!}"

/-- The troubles that a stage may meet: the editor's interruption, the heartbeats used up, the recursion depth, and an error that is no limit. -/
def troubles : List (String × (IO.CancelToken → MetaM Unit)) :=
  [("an interruption", fun t => t.set), ("the heartbeats", fun _ => IO.addHeartbeats 800000000), ("the depth", fun _ => throwMaxRecDepthAt .missing), ("another error", fun _ => throwError "a fault")]

/-! **Each stage of the fast way for a total, with each trouble.** -/

/--
info: while the request was read
  an interruption: interrupted
  the heartbeats: both: the fast way used up its share of Lean's heartbeat limit, while the request was read; and the table at Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined
  the depth: the table's reply, since the fast way met Lean's recursion depth limit
  another error: thrown: a fault
---
info: while the search ran
  an interruption: interrupted
  the heartbeats: both: the fast way used up its share of Lean's heartbeat limit, while the search ran; and the table at Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined
  the depth: the table's reply, since the fast way met Lean's recursion depth limit
  another error: thrown: a fault
---
info: while what the search found was checked
  an interruption: interrupted
  the heartbeats: both: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked; and the table at Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined
  the depth: the table's reply, since the fast way met Lean's recursion depth limit
  another error: thrown: a fault
-/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(total.reply (Request.value (total.input 3) (.ofNat 7)) run)) findCmd
  for s in [Stage.request, .search, .check] do
    let lines ← troubles.mapM fun (name, trouble) => do
      let token ← IO.CancelToken.new
      return s!"  {name}: {← outcome (token? := token) do
        match ← respond a (watch := fun s' => if s' = s then trouble token else pure ()) with
        | .done (.direct _) => return "answered"
        | .done (.table w ..) => return s!"the table's reply, since {w.text}"
        | .both f t => return s!"both: {f.text}; and the table at {t.limit.text}, while {t.stage.text}"}"
    logInfo m!"while {s.text}\n{"\n".intercalate lines}"

/-! ## A kernel check that stopped is no refusal

Both commands ask `NegShow.confirms`. Before step M143A it said of all of these that the kernel doesn't confirm the reply. A refusal, two limits and an interruption are real here. The kernel's memory limit isn't one that a test can meet safely, so its exception is made up. -/

/-- **The classification is exact**: a refusal is what is neither an interruption nor one of the three limits. -/
example (x : Kernel.Exception) : NegShow.Ending.of x = .refused ↔ ¬ (x matches .interrupted | .deepRecursion | .deterministicTimeout | .excessiveMemory) := by
  cases x <;> simp [NegShow.Ending.of]
example : NegShow.Ending.of .interrupted = .interrupted ∧ NegShow.Ending.of .deepRecursion = .stopped .depth ∧ NegShow.Ending.of .deterministicTimeout = .stopped .heartbeats ∧
    NegShow.Ending.of .excessiveMemory = .stopped .memory := ⟨rfl, rfl, rfl, rfl⟩

/-- 5,000 successors counted one inside the other. -/
def slow : MetaM NegShow.Claim := do
  let n ← mkAppM ``List.foldr #[mkLambda `x .default (mkConst ``Unit) (mkConst ``Nat.succ), mkRawNatLit 0, ← mkAppM ``List.replicate #[mkRawNatLit 5000, mkConst ``Unit.unit]]
  return { statement := ← mkEq n (mkRawNatLit 5000), proof := ← mkEqRefl n }

def verdict (c : MetaM NegShow.Claim) (o : Options → Options) : MetaM String := do
  let c ← c
  match ← withOptions o (NegShow.confirms c) with
  | .ok _ => return "accepted"
  | .error x@(.refused _) => return s!"refused. {(← x.text.toString).takeWhile (· != '\n')}"
  | .error x@(.stopped ..) => return s!"stopped. {← x.text.toString}"

/--
info: right: accepted
wrong: refused. #logic_neg_show: the kernel does not confirm the reply read by reduction: (kernel) declaration type mismatch, '_logicNegShow' has type
few heartbeats: stopped. #logic_neg_show: undecided: the kernel's check of the reply read by reduction stopped at the heartbeat limit
Use `set_option maxHeartbeats <num>` to raise it.
little depth: stopped. #logic_neg_show: undecided: the kernel's check of the reply read by reduction stopped at the recursion depth limit
Use `set_option maxRecDepth <num>` to raise it.
enough of both: accepted
an interruption: interrupted
memory, made up: #logic_neg_show: undecided: the kernel's check of the reply read by reduction stopped at the memory limit
-/
#guard_msgs in
run_elab do
  let small : MetaM NegShow.Claim := return { statement := ← mkEq (mkNatLit 2) (mkNatLit 2), proof := ← mkEqRefl (mkNatLit 2) }
  let wrong : MetaM NegShow.Claim := return { statement := ← mkEq (mkNatLit 2) (mkNatLit 3), proof := ← mkEqRefl (mkNatLit 2) }
  let token ← IO.CancelToken.new
  token.set
  logInfo m!"right: {← outcome (verdict small id)}\nwrong: {← outcome (verdict wrong id)}\nfew heartbeats: {← outcome (verdict slow (maxHeartbeats.set · 1))}\n\
    little depth: {← outcome (verdict slow (maxRecDepth.set · 100))}\nenough of both: {← outcome (verdict slow id)}\nan interruption: {← outcome (verdict small id) token}\n\
    memory, made up: {← outcome do return (← (← NegShow.Unconfirmed.of .excessiveMemory).text.toString)}"

/-! ## `#logic_neg_show` reads the names before the record (step M146)

So the heartbeats that the kernel's check uses up can't stop them. Here they are gone after the check: names that were read before still give the reply, and the names read afterwards don't. -/

/--
info: names last: thrown: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached
names first: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
the command: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
-/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(total.replyAny (Request.any (total.input 3)) run))
  let after ← outcome do
    let r ← a.record (← a.settle?)
    IO.addHeartbeats 800000000
    return ((r.text (← NegTableGen.operandNames a.type.getAppArgs)).splitOn "\n").head!
  let before ← outcome do
    let ops ← NegTableGen.operandNames a.type.getAppArgs
    let r ← a.record (← a.settle?)
    IO.addHeartbeats 800000000
    return ((r.text ops).splitOn "\n").head!
  logInfo m!"names last: {after}\nnames first: {before}\nthe command: {(← outcome do return ((← a.text (← a.settle?)).splitOn "\n").head!)}"

/-! **Without the parts it can do without.** `#logic_neg_show` looks for a proof that the inputs are defined, and for a rule left out. If the depth stops the first, it goes on, and says the same. An interruption ends it, wherever it comes. -/

/-- info: the same words: true; interrupted while it settles: interrupted; and while it reads: interrupted -/
#guard_msgs in
run_elab do
  let a ← NegShow.ask (← `(total.replyAny (Request.any (total.input 3)) run))
  let token ← IO.CancelToken.new
  let whole ← outcome do a.text (← a.settle?)
  let without ← outcome do a.text (← tryCatchRuntimeEx (do throwMaxRecDepthAt .missing) fun _ => return none)
  token.set
  logInfo m!"the same words: {decide (whole = without)}; interrupted while it settles: {← outcome (token? := token) do return if (← tryCatchRuntimeEx a.settle? fun _ => return none).isSome then "settled" else "went on"}; \
    and while it reads: {← outcome (a.text none) token}"

end Data

end Cleap.Tests.M143ATests
