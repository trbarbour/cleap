import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M144Tests: both reasons after two stops (step M144)

doc/TASK-LEAN-AFTER-1147.md M144; doc/reports/REPORT-M144.md. `scripts/m144` has the measurement on real double stops.
-/

open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M144Stops

namespace Cleap.Tests.M144Tests

/-! ## The command

`2c·a = 2c·b + c` for `c = 10⁷⁷`: the last sum of the search is too long by one bit, and the table answers with about 5,000 heartbeats. -/

@[logic] def far : N :=
  let a : N := free; let b : N := free
  atom!(200000000000000000000000000000000000000000000000000000000000000000000000000000 * a =
    200000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 100000000000000000000000000000000000000000000000000000000000000000000000000000) &> a
#guard_msgs (drop info) in #logic_graph far
#guard_msgs (drop info) in #logic_neg_table far rules [guardAtom, letFree, guardsClash]
def runFar : RunReport far.ctx far.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
error: #m144_find: undecided: the query's table was asked, since the fast search reached one of its own limits (a divisor wasn't tried; the length of a sum in a round; the length of the last sum, about 257 bits),
and it stopped at Lean's heartbeat limit (2000), while its reply was read.
cuts of the round, read but not checked by the kernel: none
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
#m144_find far.replyAny (Request.any far.input) runFar

/-! `#logic_neg_find` has this form since step M143A. Since step M155 it answers `far` directly, so the number is longer here, `10¹⁵⁴`, and since step M170A
it divides a guard by the common divisor of its coefficients, so there is a `c` without one. -/

@[logic] def farther : N :=
  let a : N := free; let b : N := free; let c : N := free
  atom!(20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * a + c =
    20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * b + 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) &> atom!(c ≤ 1) &> a
#guard_msgs (drop info) in #logic_graph farther
#guard_msgs (drop info) in #logic_neg_table farther rules [guardAtom, letFree, guardsClash]
def runFarther : RunReport farther.ctx farther.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
error: #logic_neg_find: undecided: the query's table was asked, since the first search reached its limits (numbers of 1024 bits in a table, where about 1027 were needed), and no second search is made after the limit for the numbers in a table,
and it stopped at Lean's heartbeat limit (2000), while its reply was read.
cuts of the round, read but not checked by the kernel: none
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
#logic_neg_find farther.replyAny (Request.any farther.input) runFarther

/-! ## Other requests -/

/-- `2a ≤ 2b + 5` and `3a + 5b = 9`: no solution, and a rule of the table shows it. -/
@[logic] def nested : N :=
  let a : N := free; let b : N := free
  atom!(2 * a ≤ 2 * b + 5) &> atom!(9 ≤ 3 * a + 5 * b) &> atom!(3 * a + 5 * b ≤ 9) &> a
#guard_msgs (drop info) in #logic_graph nested
#guard_msgs (drop info) in #logic_neg_table nested rules [guardAtom, letFree, guardsClash]
def runN : RunReport nested.ctx nested.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `1 ≤ 5t - 5a - 5b ≤ 4`: no rule of the table answers. -/
@[logic] def strip : N :=
  let t : N := free; let a : N := free; let b : N := free
  atom!(5 * a + 5 * b + 1 ≤ 5 * t) &> atom!(5 * t ≤ 5 * a + 5 * b + 4) &> t
#guard_msgs (drop info) in #logic_graph strip
#guard_msgs (drop info) in #logic_neg_table strip rules [guardAtom, letFree]
def runS : RunReport strip.ctx strip.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- A parity, and the table doesn't have its rule. So the reply names the rule, and the whole record is read and checked. -/
@[logic] def odd : N :=
  let a : N := free; let b : N := free; atom!(2 * a = 2 * b + 1) &> a
#guard_msgs (drop info) in #logic_graph odd
#guard_msgs (drop info) in #logic_neg_table odd rules [guardAtom, letFree]
def runO : RunReport odd.ctx odd.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- An input, and a sum as the result. -/
@[logic] def pay : N :=
  let x : N := free; let a : N := free; let b : N := free
  atom!(a + 3 ≤ b) &> atom!(b ≤ x) &> Cleap.Std.add a b
#guard_msgs (drop info) in #logic_graph pay public x
#guard_msgs (drop info) in #logic_neg_table pay rules [guardAtom, letFree, guardsClash]
def runP : RunReport pay.ctx pay.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

section Data

open Lean Meta Elab

def asked (e : Term) : TermElabM NegShow.Asked := NegShow.ask e findCmd

/-- `x` as in the command, with a count of its own, Lean's usual heartbeat limit and this token. -/
def fresh {α : Type} (x : MetaM α) (token? : Option IO.CancelToken := none) : TermElabM α := do
  M128Verdict.countAnew
  let before ← IO.getNumHeartbeats
  let a ← withOptions NegShow.options <| withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth NegTableGen.showDepth, cancelTk? := token? <|> c.cancelTk? }) x
  -- What was used up for a test isn't the test's own.
  IO.setNumHeartbeats before
  return a

/-- The search may do nothing, so the table is asked. -/
def idle : M92Joint.Limits := { NegFind.limits with rounds := 0 }

/-! ## A reply that is complete has the same words -/

/-- info: 11 replies, 4 of them direct, each with the words of `#logic_neg_find` -/
#guard_msgs in
run_elab do
  let requests ← [`(far.replyAny (Request.any far.input) runFar), `(nested.replyAny (Request.any nested.input) runN), `(strip.replyAny (Request.any strip.input) runS),
    `(odd.replyAny (Request.any odd.input) runO), `(pay.replyAny (Request.any (pay.input 5)) runP), `(pay.reply (Request.value (pay.input 2) (.ofNat 5)) runP),
    `(pay.reply (Request.value (pay.input 5) (.ofNat 5) (listAll := true)) runP)].mapM id
  let mut (n, direct) := (0, 0)
  for (lim, es) in [(NegFind.limits, requests), (idle, requests.take 4)] do
    for e in es do
      let a ← asked e
      let (.done r, r') := (← fresh (reply a lim), ← fresh (NegFind.reply a lim)) | throwError "not complete: {e}"
      unless r.text = r'.text do throwError "other words: {r.text}\n{r'.text}"
      n := n + 1
      if r matches .direct _ then direct := direct + 1
  logInfo m!"{n} replies, {direct} of them direct, each with the words of `#logic_neg_find`"

/-! ## A stop, an interruption and another error in every stage -/

inductive Trouble where
  /-- The token is set, as the editor does. -/
  | interrupt
  /-- Four times the usual heartbeat limit is used up. -/
  | beats
  /-- Lean's error for the recursion depth. -/
  | depth
  /-- An error that is no limit. -/
  | other
  deriving Repr, BEq

/-- What becomes of a request if this happens at the start of the stage. -/
def outcome (e : Term) (lim : M92Joint.Limits) (at_ : Stage) (what : Trouble) (under : MetaM Reply → MetaM Reply) : TermElabM String := do
  let a ← asked e
  let token ← IO.CancelToken.new
  let seen ← IO.mkRef false
  let watch (s : Stage) : MetaM Unit := do
    if s = at_ then
      seen.set true
      match what with
      | .interrupt => token.set
      | .beats => IO.addHeartbeats 800000000
      | .depth => throwMaxRecDepthAt .missing
      | .other => throwError "a fault"
  let x : MetaM String := do
    match ← under (reply a lim (watch := watch)) with
    | .done (.direct _) => return "direct"
    | .done (.choice _) | .done (.cases ..) => return "an alternative's"
    | .done (.table w ..) => return s!"the table's reply, since {w.text}"
    | .both f s => return s!"both: {f.text} | {s.limit.text}, while {s.stage.text}, {if s.cuts.isSome then "with" else "without"} cuts"
  let said ← fresh (token? := token) fun c s => fun c' s' => do
    try x c s c' s' catch err => if err.isInterrupt then return "interrupted" else return s!"thrown: {← err.toMessageData.toString}"
  unless ← seen.get do return "not reached"
  return said

def outcomes (e : Term) (lim : M92Joint.Limits) (stages : List Stage) (under : MetaM Reply → MetaM Reply := id) : TermElabM Unit := do
  for s in stages do
    let lines ← [Trouble.interrupt, .beats, .depth, .other].mapM fun t => return s!"  {(repr t).pretty.replace "Cleap.Tests.M144Tests.Trouble." ""}: {← outcome e lim s t under}"
    logInfo m!"{(repr s).pretty.replace "Cleap.Bridge.M144Stops.Stage." ""}\n{"\n".intercalate lines}"

/-! The fast way. A stop there is a reason to ask the table, which has a budget of its own only if the limit isn't used up: here it is, by far. -/

/--
info: request
  interrupt: interrupted
  beats: both: the fast way used up its share of Lean's heartbeat limit, while the request was read | Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined, without cuts
  depth: the table's reply, since the fast way met Lean's recursion depth limit
  other: thrown: a fault
---
info: search
  interrupt: interrupted
  beats: both: the fast way used up its share of Lean's heartbeat limit, while the search ran | Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined, without cuts
  depth: the table's reply, since the fast way met Lean's recursion depth limit
  other: thrown: a fault
---
info: check
  interrupt: interrupted
  beats: both: the fast way used up its share of Lean's heartbeat limit, while what the search found was checked | Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined, without cuts
  depth: the table's reply, since the fast way met Lean's recursion depth limit
  other: thrown: a fault
-/
#guard_msgs in
run_elab do outcomes (← `(nested.replyAny (Request.any nested.input) runN)) NegFind.limits [.request, .search, .check]

/-! The table, after a search that stopped. -/

/--
info: settle
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while a proof was looked for that its inputs are defined, without cuts
  depth: the table's reply, since the fast search reached one of its own limits
  other: the table's reply, since the fast search reached one of its own limits
---
info: names
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while the names of the unknowns were read, without cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while the names of the unknowns were read, without cuts
  other: thrown: a fault
---
info: round
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while its search round was read, without cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while its search round was read, without cuts
  other: thrown: a fault
---
info: reply
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while its reply was read, with cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while its reply was read, with cuts
  other: thrown: a fault
---
info: evidence
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while the parts of its reply were checked, with cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while the parts of its reply were checked, with cuts
  other: thrown: a fault
-/
#guard_msgs in
run_elab do outcomes (← `(odd.replyAny (Request.any odd.input) runO)) idle [.settle, .names, .round, .reply, .evidence]

/-! The command goes on without what `seek` looks for if that fails or stops, and then reads the whole record. If the heartbeats are gone, this can't end well, and the stage that used them up is named. -/

/--
info: seek
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while a rule left out was looked for, with cuts
  depth: the table's reply, since the fast search reached one of its own limits
  other: the table's reply, since the fast search reached one of its own limits
-/
#guard_msgs in
run_elab do outcomes (← `(strip.replyAny (Request.any strip.input) runS)) idle [.seek]

/-! ## The kernel's own limit

The kernel gets a limit of one thousand heartbeats here, and `Meta` keeps the usual one. So the check of the first parts stops, the whole record is read, and its check stops too. Those are the last two stages. -/

/-- `x` with a limit for the kernel alone. -/
def tight {α : Type} (x : MetaM α) : MetaM α := withOptions (maxHeartbeats.set · 1) x

/--
info: whole
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | Lean's heartbeat limit (200000), while its reply was read with the rules beside the table, with cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while its reply was read with the rules beside the table, with cuts
  other: thrown: a fault
---
info: confirm
  interrupt: interrupted
  beats: both: the fast search reached one of its own limits (the number of rounds) | the heartbeat limit of the kernel, while the kernel checked its reply, with cuts
  depth: both: the fast search reached one of its own limits (the number of rounds) | Lean's recursion depth limit (16384), while the kernel checked its reply, with cuts
  other: thrown: a fault
-/
#guard_msgs in
run_elab do outcomes (← `(odd.replyAny (Request.any odd.input) runO)) idle [.whole, .confirm] tight

/--
info: undecided: the query's table was asked, since the kernel's check of what the fast search found stopped at the heartbeat limit,
and it stopped at the heartbeat limit of the kernel, while the kernel checked its reply.
cuts of the round, read but not checked by the kernel: none
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
---
info: undecided: the query's table was asked, since the fast search reached one of its own limits (the number of rounds),
and it stopped at the heartbeat limit of the kernel, while the kernel checked its reply.
cuts of the round, read but not checked by the kernel: none
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
run_elab do
  let a ← asked (← `(odd.replyAny (Request.any odd.input) runO))
  -- Without `withShare`, which would give `Meta` the kernel's limit.
  for lim in [NegFind.limits, idle] do logInfo (← fresh do return (← tight do after (fun _ => pure ()) a (← (.direct <$> direct (fun _ => pure ()) a lim).run)).text)

/-! `#logic_neg_show` in the same place. Before step M143A this looked like a refusal by the kernel, which hasn't decided anything. -/

/--
info: #logic_neg_show: undecided: the kernel's check of the reply read by reduction stopped at the heartbeat limit
Use `set_option maxHeartbeats <num>` to raise it.
-/
#guard_msgs in
run_elab do
  let a ← asked (← `(odd.replyAny (Request.any odd.input) runO))
  logInfo (← fresh do try return (← tight (a.record none)).text [] catch e => e.toMessageData.toString)

/-! ## A rejection by the kernel, and then a stop

The search makes no wrong evidence, so it is made here: the evidence for `nested` without its lines. The kernel's verdict on it is the real one. -/

/--
info: undecided: the query's table was asked, since the kernel refused what the fast search found, which is an error in the search,
and it stopped at Lean's heartbeat limit (200000), while its reply was read.
cuts of the round, read but not checked by the kernel: none
Use `set_option maxHeartbeats <num>` to raise the limit that stopped the table.
-/
#guard_msgs in
run_elab do
  let a ← asked (← `(nested.replyAny (Request.any nested.input) runN))
  let r ← fresh do
    let .ok (.no names gs m D) ← NegFind.direct a | throwError "no answer"
    let t ← NegFind.Target.of a
    let some w ← NegFind.confirms? (← (NegFind.Direct.no names gs m { D with lines := [] }).claim t (← t.known)) | throwError "accepted"
    after (fun s => if s = .reply then IO.addHeartbeats 800000000 else pure ()) a (.error ⟨w, .check, []⟩)
  logInfo r.text

/-! ## The message needs no heartbeats, and the error is one of Lean's kind -/

/-- info: nothing is left: true; the message: 344 characters; a limit's error for Lean: true; an interruption: false -/
#guard_msgs in
run_elab do
  let a ← asked (← `(strip.replyAny (Request.any strip.input) runS))
  let (left, text, runtime, interrupt) ← fresh do
    let r ← reply a idle (watch := fun s => if s = .reply then IO.addHeartbeats 800000000 else pure ())
    -- Everything from here on is over the limit.
    let left ← tryCatchRuntimeEx (do Core.checkSystem "test"; return true) fun _ => return false
    tryCatchRuntimeEx (do r.say; throwError "no error") fun e => return (left, (← e.toMessageData.toString), e.isRuntime, e.isInterrupt)
  logInfo m!"nothing is left: {!left}; the message: {text.length} characters; a limit's error for Lean: {runtime}; an interruption: {interrupt}"

/-! ## An interruption while the kernel checks the table's reply

It is thrown on. Before step M143A, `#logic_neg_show` turned it into an ordinary error, that the kernel doesn't confirm the reply. -/

/-- info: `NegShow.confirms`: interrupted -/
#guard_msgs in
run_elab do
  let token ← IO.CancelToken.new
  token.set
  let c : NegShow.Claim := { statement := ← mkEq (mkNatLit 2) (mkNatLit 2), proof := ← mkEqRefl (mkNatLit 2) }
  let said (x : MetaM String) : TermElabM String := fresh (token? := token) fun c s => fun c' s' => do
    try x c s c' s' catch e => return if e.isInterrupt then "interrupted" else "an error"
  logInfo m!"`NegShow.confirms`: {← said do return if (← NegShow.confirms c) matches .ok _ then "accepted" else "not accepted"}"

end Data

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M144Stops.look_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms look_search

end Cleap.Tests.M144Tests
