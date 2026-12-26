import Worker

/-!
# The parent (step M72), private to this directory

`m72_show e` shows for an answer `e` what `#logic_neg_show e` shows. The search runs as a program, but in **a process of its own**:

1. The term is elaborated here. If it or a number in it is over the limits, no process is started.
2. The definitions of this file, and `e` as one more, are written to a file `M72Job.olean` in a new temporary directory. Lean's own files are imported by the worker as
   they are.
3. `lean` starts on two lines there (`Worker.lean`), under limits on address space, processor time and file size, and in a process group of its own. This process waits
   until it ends, or ends it at the time limit or when the command is cancelled.
4. The reply is read as text by a total function (`Frame.lean`), and becomes a term of constructors.
5. **The kernel confirms that term against `e` as it stands here**, by step M65's equation and with the limits of the options. Only then is anything shown.

Where any step fails, the reason is shown, and `#logic_neg_show e` runs. The environment is left as it was, and the directory is removed.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply

namespace M72

structure Limits where
  /-- The largest number in the request. -/
  number : Nat := 1000000
  /-- Nodes of the request's term. -/
  term : Nat := 100000
  /-- Milliseconds from the start of the worker to its end. -/
  time : Nat := 20000
  /-- Address space of the worker in KB. Lean and the imported files alone reserve over 8 GB of it here, most of it never used. -/
  memory : Nat := 12000000
  /-- Bytes of any file that the worker writes. -/
  bytes : Nat := 4000000
  /-- Nodes of the reply. -/
  nodes : Nat := 400000

/-- The largest number that the term writes down. One inside a constant isn't seen. -/
def largest (e : Expr) : MetaM Nat := do
  let most ← IO.mkRef 0
  e.forEach fun x => do if let .lit (.natVal n) := x then most.modify (max n)
  most.get

/-- Microseconds of each step in this process, and the worker's own. -/
structure Times where
  elaborate : Nat := 0
  /-- Writing the job. -/
  job : Nat := 0
  /-- From the start of the worker to its end. -/
  worker : Nat := 0
  inside : Inside := {}
  /-- Reading the reply, the message and the statement. -/
  read : Nat := 0
  kernel : Nat := 0

def Times.text (t : Times) : String :=
  " ".intercalate ([t.elaborate, t.job, t.worker, t.inside.code, t.inside.run, t.inside.text, t.read, t.kernel].map toString)

inductive Result where
  | shown (text : String)
  | failed (why : Failure)
  /-- The kernel refuses the record. -/
  | refused (parts : List String)

/-- The shell sets the limits for the process that it becomes. -/
def script : String := "ulimit -c 0; ulimit -v $1; ulimit -t $2; ulimit -f $3; exec \"$4\" -j1 -Dbackward.match.sparseCases=false Work.lean > /dev/null 2>&1"

/-- Wait for the worker, and end its whole group if it is over the time or this command is cancelled. It is waited for in any case, so that nothing is left. -/
def wait {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) : CoreM (Option UInt32) := do
  let start ← IO.monoMsNow
  let rec go : Nat → CoreM (Option UInt32)
    | 0 => return none
    | fuel + 1 => do
      if let some code ← child.tryWait then return some code
      Core.checkInterrupted
      if (← IO.monoMsNow) - start > ms then return none
      IO.sleep 5
      go fuel
  let stop : IO Unit := do
    child.kill
    discard child.wait
  try
    let r ← go (ms + 1)
    if r.isNone then stop
    return r
  catch x => stop; throw x

/-- The file that the worker left, if it is within the limit. -/
def replyFile (path : System.FilePath) (limit : Nat) : IO (Except Failure String) := do
  unless ← path.pathExists do return .error (.malformed "no file")
  let size := (← path.metadata).byteSize.toNat
  if size ≥ limit then return .error (.tooLong size)
  match String.fromUTF8? (← IO.FS.readBinFile path) with
  | some s => return .ok s
  | none => return .error (.malformed "not text")

/-- **One run of the worker** on a term of this environment. -/
def ask (lim : Limits) (fault : String) (a ty : Expr) : MetaM (Except Failure (Expr × Inside) × Nat × Nat) := do
  let env ← getEnv
  let dir ← IO.FS.createTempDir
  try
    let nonce ← IO.rand 1 1000000000000
    let (_, job) ← M65.clocked fun _ => do
      addDecl (.defnDecl { name := `_m72.answer, levelParams := [], type := ty, value := a, hints := .abbrev, safety := .safe })
      writeModule (← getEnv) (dir / "M72Job.olean")
      IO.FS.writeFile (dir / "Work.lean") s!"import Worker\nimport M72Job\nm72_work {nonce} \"{fault}\"\n"
    let path := System.SearchPath.toString (dir :: (← searchPathRef.get))
    let (code, worker) ← M65.clocked fun _ => do
      let child ← IO.Process.spawn { cmd := "sh", cwd := some dir, setsid := true, stdin := .null, stdout := .null, stderr := .null, env := #[("LEAN_PATH", some path)]
                                     args := #["-c", script, "sh", toString lim.memory, toString (lim.time / 1000 + 1), toString (lim.bytes / 512 + 1), (← IO.appPath).toString] }
      wait child lim.time
    let got ← match code with
      | none => pure (.error (.timeout lim.time))
      | some code => match ← replyFile (dir / "reply") lim.bytes with
        | .ok s => pure (receive env nonce lim.nodes s)
        | .error (.malformed "no file") => pure (.error (.exit code))
        | .error x => pure (.error x)
    return (got, job, worker)
  finally
    setEnv env
    IO.FS.removeDirAll dir

/-- An error of this process's own reading, also one of depth or heartbeats, ends the reading and not the command. An interrupt goes on. -/
def reading {α : Type} (act : MetaM (Except Failure α)) : MetaM (Except Failure α) :=
  tryCatchRuntimeEx act fun x => do
    if x.isInterrupt then throw x
    return .error (.unread (← x.toMessageData.toString))

/-- **One request.** -/
def execute (e : Term) (lim : Limits := {}) (fault : String := "none") : TermElabM (Result × Times) := M65.reading do
  let ((a, ty, isValue), t1) ← M65.clocked fun _ => M65.answer e
  let ops ← NegTableGen.operandNames ty.getAppArgs
  let most ← largest a
  if most > lim.number then return (.failed (.tooLarge "a number of the request" most lim.number), { elaborate := t1 })
  if a.sizeWithoutSharing > lim.term then return (.failed (.tooLarge "the request's term" a.sizeWithoutSharing lim.term), { elaborate := t1 })
  let (got, job, worker) ← ask lim fault a ty
  let t : Times := { elaborate := t1, job, worker }
  match got with
  | .error why => return (.failed why, t)
  | .ok (e, inside) =>
    let (made, read) ← M65.clocked fun _ => reading do
      let lit ← withTransparency .all (M65.normal e)
      let r ← if isValue then pure ((M65.from? lit : Option ValueReply).map M65.AnyRecord.value) else do
        let ty ← withTransparency .all (M65.normal (← whnf ty).getAppArgs[1]!)
        let some b := (M65.from? ty : Option Cleap.Source.Ty) | throwError "the result's type isn't read: {ty}"
        pure ((M65.from? lit : Option (AnyReply b)).map (M65.AnyRecord.any b))
      match r with
      | none => return .error (.malformed "not a reply of this type")
      | some r => return .ok (r.text ops, ← M65.confirmation .core a lit isValue, lit)
    let t := { t with inside, read }
    let (text, (p, h), lit) ← match made with
      | .error why => return (.failed why, t)
      | .ok x => pure x
    let (verdict, kernel) ← M65.clocked fun _ => M65.kernelAccepts p h
    let t := { t with kernel }
    match verdict with
    | .ok _ => return (.shown text, t)
    | .error _ => return (.refused (← M65.wrongParts a lit isValue), t)

/-- What is shown. Where nothing is confirmed, today's command answers. -/
def report (e : Term) : Result → CommandElabM Unit
  | .shown text => logInfo text
  | .failed why => do logInfo m!"the search in a process of its own gave nothing: {why.text}"; elabCommand (← `(#logic_neg_show $e))
  | .refused parts => do logWarning m!"the kernel refuses the reply of the process: {", ".intercalate parts}"; elabCommand (← `(#logic_neg_show $e))

syntax "m72_show " term : command
/-- With a fault of `faults`, and a time limit in milliseconds: for the controls. -/
syntax "m72_fault " str num term : command
elab_rules : command
  | `(m72_show $e:term) => do report e (← liftTermElabM (execute e)).1
  | `(m72_fault $s:str $n:num $e:term) => do report e (← liftTermElabM (execute e { time := n.getNat } s.getString)).1

end M72
