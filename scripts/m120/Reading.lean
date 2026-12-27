import Cleap.Bridge.M120Read

/-!
# What reading a reply costs, part by part and way by way (step M120, private to this directory)

`m120_read ROUND "KEY" ANSWER` elaborates an answer once and settles it as the command does (step M103). Then, each with `Meta`'s caches empty at its start:

* a line `READ` for each way of `M120Read.Way`, in an order that turns with the round;
* in round 0, lines `PART`: the parts of one reading, one after another with their caches kept, then what the literal becomes: data, and the message;
* in round 0, lines `KERNEL`: the kernel's replay of the whole displayed reply, by one equation for the parts (the command's) and by an equation for each part.

A cost is microseconds and heartbeats (`IO.getNumHeartbeats`: small allocations, also the kernel's).

`m120_each "KEY" ANSWER` reads every part for itself, also the rule left out, and says which can't be read. `m120_command ROUND "KEY" ANSWER` makes the command's whole message with each way of reading.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegShow
open Cleap.Bridge.NegTableGen
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown (Evidence)
open Cleap.Bridge.M120Read

namespace M120

/-- The argument is a function, so that nothing of it runs before the clock does. -/
@[noinline] def costed {α : Type} (act : Unit → MetaM α) : MetaM (α × String) := do
  let b ← (IO.getNumHeartbeats : BaseIO Nat)
  let t ← (IO.monoNanosNow : BaseIO Nat)
  let x ← act ()
  let t' ← (IO.monoNanosNow : BaseIO Nat)
  return (x, s!"{(t' - t) / 1000}\t{(← (IO.getNumHeartbeats : BaseIO Nat)) - b}")

def turned {α : Type} (k : Nat) (xs : List α) : List α := let k := k % xs.length; xs.drop k ++ xs.take k

/-- What the command reads: the settled answer's reply, or the answer's own; and the claim about the user's own answer. -/
structure Subject where
  asked : Asked
  own : Expr
  shown : Expr
  settled : Option (Expr × Expr)

def Subject.about (s : Subject) (c : Claim) : MetaM Claim := match s.settled with
  | some (_, same) => c.about s.own same
  | none => return c

def subject (e : Term) : TermElabM Subject := do
  let asked ← ask e
  let settled ← tryCatchRuntimeEx asked.settle? fun _ => return none
  let own ← asked.shown
  return { asked, own, settled, shown := match settled with | some (reply, _) => mkApp own.appFn! reply | none => own }

/-- As the command decodes. -/
def Subject.decode (s : Subject) (lit : Expr) : MetaM Record := do
  let unread {α : Type} : MetaM α := throwError m!"the reply isn't of the form that is read: {lit}"
  if s.asked.isValue then
    let some r := (from? readDepth lit : Option ValueReply) | unread
    return .value r
  let some b := (from? readDepth (← reduced (← whnf s.asked.type).getAppArgs[1]!) : Option Cleap.Source.Ty) | unread
  let some r := (from? readDepth lit : Option (AnyReply b)) | unread
  return .any r

/-- The command's claim, by an equation for each part. The statement is the same. -/
def partsClaim (a : Asked) (shown lit : Expr) : MetaM Claim := do
  let statement ← mkEq shown lit
  let thm ← mkConstWithFreshMVarLevels (if a.isValue then ``value_whole else ``any_whole)
  let (vars, _, concl) ← forallMetaTelescopeReducing (← inferType thm)
  unless ← isDefEq concl statement do throwError "the theorem isn't about this answer"
  return { statement, proof := mkAppN thm vars }

def fillParts (c : Claim) (w : Evidence) : MetaM Claim := do
  let vars := c.proof.getAppArgs
  let n := vars.size
  unless ← isDefEq vars[n - 7]! (toExpr w) do throwError "the evidence isn't the theorem's"
  for h in vars.extract (n - 6) n do
    let type ← instantiateMVars (← inferType h)
    let some (_, _, rhs) := type.eq? | throwError "not an equation: {type}"
    h.mvarId!.assign (← mkExpectedTypeHint (← mkEqRefl rhs) type)
  return { c with proof := ← instantiateMVars c.proof }

/-- The command's search for evidence; `none` where the whole record is read again. -/
def Subject.evidence (s : Subject) (r : Record) : MetaM (Option Evidence) :=
  if r.looks then tryCatchRuntimeEx (seek s.asked) fun _ => pure none else pure (some (.fractions []))

def measure (i : Nat) (key : String) (e : Term) : TermElabM Unit := do
  let (s, elaborated) ← costed fun _ => (subject e).run'
  let line (kind name cost : String) (more : String := "") : MetaM Unit := IO.println s!"{kind}\t{i}\t{key}\t{name}\t{cost}\t{more}"
  let mut lits : Array Expr := #[]
  for way in turned i Way.all do
    let (lit, c) ← fresh (costed fun _ => way.read s.shown)
    lits := lits.push lit
    line "READ" ((toString (repr way)).splitOn ".").getLast! c
  unless lits.all (· == lits[0]!) do throwError "{key}: the ways read different records"
  if i != 0 then return
  let lit := lits[0]!
  line "PART" "answer" elaborated
  fresh do
    let outcome ← mkAppM ``NegTable.AnswerG.outcome #[s.shown.appArg!]
    let (_, c) ← costed fun _ => withTransparency .all (whnf outcome)
    line "PART" "outcome" c
    let (_, c) ← costed fun _ => withTransparency .all (whnf s.shown)
    line "PART" "record" c
    for f in [``Reply.status, ``Reply.detail, ``Reply.cuts, ``Reply.names, ``Reply.round, ``Reply.leftOut] do
      let (_, c) ← costed fun _ => do reduced (← mkAppM f #[s.shown])
      line "PART" f.getString! c
  let (ops, c) ← costed fun _ => operandNames s.asked.type.getAppArgs
  line "PART" "operands" c
  let (r, c) ← fresh (costed fun _ => s.decode lit)
  line "PART" "decode" c
  let (text, c) ← costed fun _ => do
    let t := r.text ops
    if t.isEmpty then throwError "no message"
    return t
  let first := (text.takeWhile (· != '\n')).toString
  line "PART" "text" c s!"{hash text}\t{text.utf8ByteSize}\t{first}"
  let some w ← s.evidence r | return
  let one ← s.about (← evidenceClaim s.asked s.shown lit w)
  let parts ← s.about (← fillParts (← partsClaim s.asked s.shown lit) w)
  let (ok, c) ← costed fun _ => return (← confirms one) matches .ok _
  line "KERNEL" "one" c s!"{ok}"
  let (ok', c) ← costed fun _ => return (← confirms parts) matches .ok _
  line "KERNEL" "parts" c s!"{ok'}"
  unless ok == ok' do throwError "{key}: the kernel's verdicts differ"

/-- The command's `Asked.text`, with a way of reading in the place of `reduced (← coreOf shown)`. -/
def message (way : Way) (e : Term) : TermElabM String := do
  let s ← subject e
  let ops ← operandNames s.asked.type.getAppArgs
  let lit ← way.read s.shown
  let r ← s.decode lit
  if let some w ← s.evidence r then
    if (← confirms (← s.about (← evidenceClaim s.asked s.shown lit w))) matches .ok _ then return r.text ops
  let lit ← reduced s.shown
  let r ← s.decode lit
  match ← confirms (← s.about (← wholeClaim s.shown lit)) with
  | .ok _ => return r.text ops
  | .error x => throwError "the kernel does not confirm the reply: {x}"

local macro "in_options " t:term : term => `(Command.withScope (fun s => { s with opts := NegShow.options s.opts }) (liftTermElabM $t))

elab "m120_read " i:num key:str e:term : command => in_options (measure i.getNat key.getString e)

elab "m120_each " key:str e:term : command => in_options do
  let s ← subject e
  let got ← each s.shown
  let text := got.map fun (f, x) => s!"{f.getString!}: {match x with | .ok _ => "read" | .error m => (m.takeWhile (· != '\n')).toString}"
  IO.println s!"EACH\t{key.getString}\t{"\t".intercalate text}"

/-- `today` is the command itself. -/
elab "m120_command " i:num key:str e:term : command => do
  let arms : List (String × TermElabM String) := [("today", answerText e), ("record", message .record e), ("carry", message .carry e)]
  let mut texts : Array String := #[]
  for (name, arm) in turned i.getNat arms do
    let (t, c) ← in_options do
      let b ← (IO.getNumHeartbeats : BaseIO Nat)
      let t0 ← (IO.monoNanosNow : BaseIO Nat)
      let t ← arm
      return (t, s!"{((← (IO.monoNanosNow : BaseIO Nat)) - t0) / 1000}\t{(← (IO.getNumHeartbeats : BaseIO Nat)) - b}")
    texts := texts.push t
    IO.println s!"COMMAND\t{i.getNat}\t{key.getString}\t{name}\t{c}\t{hash t}"
  unless texts.all (· == texts[0]!) do throwError "{key.getString}: different messages"

end M120
