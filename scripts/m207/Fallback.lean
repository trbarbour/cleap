
/-!
# Step M207: a second check after every stop, in a copy of the command's check

`run.sh` puts this after step M195's requests. `always` is for this comparison only. `PROTOCOL.md` says what is claimed.
-/

namespace M207After

open M176Runs

def one : M159Confirm.Check := M19Confirm.computed ``M203Fast.confirmFast ``M203Fast.confirmFastAny ``M203Fast.confirm_of_fast ``M203Fast.confirmAny_of_fast

/-- **The check before gets its turn after every stop**, at the depth, the heartbeats or the memory. A refusal stays one, and what is thrown goes on. -/
def always : M159Confirm.Check := fun r w => do
  match ← one r w with
  | .stopped .. => M19Confirm.rowsChecked r w
  | v => return v

def named : M128Verdict.Verdict Exception → String
  | .accepted _ => "accepted"
  | .rejected _ => "refused"
  | .stopped limit _ => s!"stopped at {limit.text}"

/-- What a check says, with this limit in thousands of heartbeats, and how many milliseconds it took. Nothing stays. An interruption is an answer here. `stopAfter?` interrupts it after so many milliseconds. -/
def said (D : Derivation) (check : M159Confirm.Check) (limit : Nat) (stopAfter? : Option Nat := none) : CommandElabM (String × Nat) := do
  let s ← get
  let stx ← parse (text (withZeros D))
  let out ← withScope (fun s => { s with opts := maxHeartbeats.set (Elab.async.set s.opts false) 0 }) <| liftTermElabM do
    let r ← M19Confirm.readAsked ⟨stx[1]⟩
    let w ← M176Written.elabEvidence ⟨stx[2][1]⟩
    -- The limit is the kernel's alone: `Meta` reads its own from the context. `try` doesn't catch an interruption, so this looks at the step's own result.
    let token ← IO.CancelToken.new
    let start ← IO.monoMsNow
    if let some ms := stopAfter? then discard <| BaseIO.asTask (do IO.sleep ms.toUInt32; token.set) (prio := .dedicated)
    let c ← readThe Core.Context
    let act : CoreM String := (do return named (← withOptions (maxHeartbeats.set · limit) (check r w)) : MetaM String).run'
    let st ← getThe Core.State
    match ← ((act { c with cancelTk? := some token }).run st).toBaseIO with
    | .ok (v, _) => return (v, (← IO.monoMsNow) - start)
    | .error e => do
      let text ← e.toMessageData.toString
      return (if e.isInterrupt then "interrupted" else s!"thrown: {text}", (← IO.monoMsNow) - start)
  set s
  return out

/-- The least limit at which this check accepts, to an eighth. The kernel doesn't show its count (REPORT-M128, section 4), so this tries. -/
partial def need (D : Derivation) (check : M159Confirm.Check) : CommandElabM Nat := do
  let rec up (limit : Nat) : CommandElabM Nat := do
    if (← said D check limit).1 == "accepted" then return limit
    if limit > 100000000 then throwError "no limit is enough"
    up (2 * limit)
  let rec between (no yes : Nat) : CommandElabM Nat := do
    if 8 * (yes - no) ≤ yes || yes ≤ no + 1 then return yes
    let limit := (no + yes) / 2
    if (← said D check limit).1 == "accepted" then between no limit else between limit yes
  let limit ← up 1
  between (limit / 2) limit

elab "#m207_after" : command => do
  let some file ← IO.getEnv "M207_FILE" | return
  let h ← IO.FS.Handle.mk (← env "M207_OUT") .write
  for line in ← IO.FS.lines file do
    let x ← ofExcept (Asked.read line)
    let s ← get
    withScope (fun s => { s with opts := unlimited s.opts }) do declare x
    let needed ← need x.D one
    h.putStrLn s!"{x.name}\tleast limit\tone\t{needed}"
    h.putStrLn s!"{x.name}\tleast limit\tbefore\t{← need x.D M19Confirm.rowsChecked}"
    for (way, run) in [("one", one), ("always", always)] do
      let put (what : String) (a : String × Nat) : CommandElabM Unit := h.putStrLn s!"{x.name}\t{what}\t{way}\t{a.1}\t{a.2}"
      let (v, ms) ← said x.D run needed
      put "enough" (v, ms)
      put "interrupted half way" (← said x.D run 0 (some (ms / 2)))
      let (v, ms) ← said x.D run (needed / 2)
      put "half" (v, ms)
      -- In the copy this falls in the second check.
      put "half, interrupted late" (← said x.D run (needed / 2) (some (ms * 4 / 5)))
      put "wrong" (← said (raised 0 x.D) run 0)
    h.flush
    set s

end M207After

open M207After
#m207_after
