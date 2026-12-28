import Cleap.Bridge.M145Equal
import Cleap.Bridge.NegFind

/-!
# The disposable command of step M145, and what measures it beside `#logic_neg_find` (doc/TASK-LEAN-AFTER-1147.md, M145)

`#m145_find` is `#logic_neg_find` with one difference: a sum of the rounds may have 1,024 bits in place of 128, and the last sum 1,024 in place of 256. The library's command isn't changed. The search, the check, the shares of the heartbeats and
the texts are its own functions.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind
open Cleap.Bridge.M23Round (Derivation)

namespace M145

/-- **The one change.** -/
def equal : M92Joint.Limits := M145Equal.wider limits 1024 1024

/-- Both sides of the comparison. -/
def sides : List (String × M92Joint.Limits) := [("now", limits), ("equal", equal)]

/-- Every limit but the two is the command's own. -/
example : equal = { limits with caps := { table := 1024, rounds := 1024, final := 1024 } } := rfl
example : limits.caps = { table := 1024, rounds := 128, final := 256 } := rfl

end M145

/-- The body is that of `elabLogicNegFind`, except for the limits. -/
elab "#m145_find " e:term : command =>
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← liftTermElabM do return (← reply (← NegShow.ask e findCmd) M145.equal).text)

namespace M145

/-- Microseconds, and thousands of heartbeats. -/
structure Cost where
  micros : Nat
  beats : Nat
  deriving ToJson, Inhabited

def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (x : m α) : m (α × Cost) := do
  let (t0, h0) := (← (IO.monoNanosNow : BaseIO Nat), ← (IO.getNumHeartbeats : BaseIO Nat))
  let a ← x
  let (t1, h1) := (← (IO.monoNanosNow : BaseIO Nat), ← (IO.getNumHeartbeats : BaseIO Nat))
  return (a, ⟨(t1 - t0) / 1000, (h1 - h0) / 1000⟩)

@[noinline] def force {α : Type} (f : Unit → α) : MetaM α := pure (f ())

def bits (k : Int) : Nat := if k = 0 then 0 else k.natAbs.log2 + 1

/-- The longest number in a derivation's lines. -/
def longest (D : Derivation) : Nat := (D.lines.flatMap fun l => l.says.2 :: l.says.1).foldl (fun b k => max b (bits k)) 0

/-- The kernel's check as `confirms?` makes it, on a thread of its own, and what it costs there: the middle one of three times. -/
def kernel (c : NegShow.Claim) : MetaM (Bool × Cost) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_m145, levelParams := [], type := c.statement, value := c.proof }
  let (env, token?) := (← getEnv, (← readThe Core.Context).cancelTk?)
  let check : BaseIO (Bool × Cost) := timed do
    match ← M132Fresh.checkHere env (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl token? with
    | .ok _ => return true
    | .error _ => return false
  let runs ← (List.range 3).mapM fun _ => return ← IO.wait (← BaseIO.asTask check (prio := .dedicated))
  return (runs.all (·.1), ((runs.map (·.2)).mergeSort (fun a b => a.micros ≤ b.micros))[1]!)

structure Side where
  side : String
  /-- `yes`, `no`, or the reason to ask the table. -/
  outcome : String
  /-- No sum of the rounds was refused: then step M145's theorem applies. -/
  clear : Bool
  search : Cost
  claim : Cost
  kernel : Cost
  accepted : Bool
  lines : Nat
  bits : Nat
  deriving ToJson

structure Parts where
  read : Cost
  sides : List Side
  deriving ToJson

/-- The functions of `NegFind.direct`, one after another, for both sides. A request that the search isn't for has no sides. -/
def parts (a : NegShow.Asked) : MetaM Parts := do
  let (found?, read) ← timed do
    let t ← Target.of a
    let k ← t.known
    let total ← if k.written then pure (mkConst ``true) else mkDecide (← mkAppM ``NegTable.Inp.Total #[t.input])
    let some none ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, total, k.nums, t.body, t.ask, k.value]) | return none
    let some (n, gs) ← read? (Nat × List LeastPoint.Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return none
    return some (t, k, n, gs)
  let some (t, k, n, gs) := found? | return { read, sides := [] }
  let names := privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  let none : Cost := ⟨0, 0⟩
  let ways ← sides.mapM fun (side, lim) => do
    let (found, search) ← timed (force fun _ => NegFind.search n gs lim)
    let clear := M145Equal.clear (M113Look.run n gs lim)
    let judged (outcome : String) (D? : Option Derivation) (d : Direct) : MetaM Side := do
      let (c, claim) ← timed (d.claim t k)
      let (accepted, kernel) ← kernel c
      return { side, outcome, clear, search, claim, kernel, accepted, lines := D?.elim 0 (·.lines.length), bits := D?.elim 0 longest }
    match found with
    | .stopped why => return { side, outcome := s!"{repr why}", clear, search, claim := none, kernel := none, accepted := false, lines := 0, bits := 0 }
    | .no D =>
      let some m ← read? (Option Nat) k.value | throwError "the requested value"
      judged "no" (some D) (.no names gs m D)
    | .yes y =>
      let some (some r) ← read? (Option Nat) (← mkAppM ``numberOf #[toExpr y.reverse, k.nums, t.body]) | throwError "the result"
      judged "yes" .none (.yes names y.reverse r)
  return { read, sides := ways }

end M145

/-- `x` measured, or no line where the request itself has an error or needs more than one of Lean's limits: `m145_time` has those messages. -/
def M145.measured {α : Type} [ToJson α] (word : String) (x : TermElabM α) : CommandElabM Unit := do
  let before := (← get).messages
  let done ← liftTermElabM (tryCatchRuntimeEx (some <$> x) fun _ => return none)
  let ok := !(← get).messages.hasErrors
  modify fun s => { s with messages := before }
  let some a := done | return
  if ok then IO.println s!"{word}\t{(toJson a).compress}"

/-- `m145_fast KEY SIDE e`: one line with the cost of the fast way, reading the request included, as the command runs it, with its quarter of the usual heartbeats. What is more than the quarter is the overshoot. -/
elab "m145_fast " key:str side:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 200000 }) do
    let some lim := M145.sides.lookup side.getString | throwError "a side"
    M145.measured s!"FAST\t{key.getString}\t{side.getString}" do
      return (← M145.timed (do limited (withShare 4 (direct (← NegShow.ask e findCmd) lim)))).2

/-- `m145_parts KEY e`: one line with the parts of the fast way, without a heartbeat limit. -/
elab "m145_parts " key:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 0 }) do
    M145.measured s!"PARTS\t{key.getString}" do M145.parts (← NegShow.ask e findCmd)

/-- A line of `/proc/self/status`, in KB. -/
def M145.memory (key : String) : IO Nat := do
  for line in ← IO.FS.lines "/proc/self/status" do
    if line.startsWith key then
      if let some k := ((line.splitOn "\t").getLast!.trimAscii.toString.splitOn " ").head!.toNat? then return k
  throw (.userError key)

/-- `m145_time KEY LIMIT COMMAND`: the command as it is, with `LIMIT` for `maxHeartbeats`: one line with its microseconds, its thousands of heartbeats, its messages, and by how many KB the peak of the memory was above the memory at the start. What earlier
commands of the process have given back isn't seen, so only the first command of a process tells the whole. -/
elab "m145_time " key:str limit:num c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  IO.FS.writeFile "/proc/self/clear_refs" "5"  -- the peak starts anew
  let start ← M145.memory "VmRSS:"
  let (_, cost) ← M145.timed (withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit.getNat }) (elabCommand c))
  let peak ← M145.memory "VmHWM:"
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  IO.println s!"TIME\t{key.getString}\t{limit.getNat}\t{(Json.mkObj [("us", toJson cost.micros), ("beats", toJson cost.beats), ("kb", toJson (peak - start)), ("said", Json.arr texts.toArray)]).compress}"
