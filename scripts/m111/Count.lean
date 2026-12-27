import Lean
import Cleap.Bridge.M111Share

/-!
# How often a search runs in the kernel and in `Meta` (step M111, private to this directory)

PROTOCOL.md says what is counted. `lake env lean scripts/m111/Count.lean` prints one line for each count: where, the way, the size, the steps of a search, the calls of the test, the heartbeats, the microseconds
(the median of five).
-/

open Lean Meta Elab Command
open Cleap.Bridge.M111Share

namespace M111

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def names : List Name := [``oneField, ``bound, ``matched, ``twoCalls, ``apart, ``continued, ``sameNumber, ``sameTest, ``wrapped, ``provedTest, ``underBinder, ``unused, ``branchArgument, ``branchBound]

def short (n : Name) : String := n.getString!

structure Count where
  /-- How often `step` was unfolded, and how often the test. -/
  steps : Nat
  calls : Nat
  beats : Nat
  micros : Nat
  deriving Inhabited

/-- The median of five for the time; the calls must be the same each time. -/
def five (act : MetaM (Option (Nat × Nat))) : MetaM (Option Count) := do
  let mut cs : Array Count := #[]
  for _ in [0:5] do
    let b0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    let some (steps, calls) ← act | return none
    let t1 ← IO.monoNanosNow
    let b1 ← IO.getNumHeartbeats
    cs := cs.push ⟨steps, calls, b1 - b0, (t1 - t0) / 1000⟩
  unless cs.all fun c => c.calls == cs[0]!.calls && c.steps == cs[0]!.steps do throwError "the counts differ"
  let mid (f : Count → Nat) := (cs.map f |>.qsort (· < ·))[2]!
  return some ⟨cs[0]!.steps, cs[0]!.calls, mid (·.beats), mid (·.micros)⟩

def say (place : String) (way : String) (n : Nat) (c : Option Count) : MetaM Unit :=
  IO.println <| match c with
    | some c => s!"{place}\t{way}\t{n}\t{c.steps}\t{c.calls}\t{c.beats}\t{c.micros}"
    | none => s!"{place}\t{way}\t{n}\tstuck"

def counted (m : PHashMap Name Nat) : Nat × Nat := (m.find? ``step |>.getD 0, m.find? ``none7 |>.getD 0)

/-- The kernel checks these declarations one after the other. Its own counter says how often a definition was unfolded. -/
def kernel (claims : List (Expr × Expr)) : MetaM (Option (Nat × Nat)) := do
  let mut env := Kernel.resetDiag (Kernel.enableDiag (← getEnv) true)
  for (type, value) in claims, i in [0:claims.length] do
    match env.addDeclCore 0 (maxRecDepth.get (← getOptions)).toUSize (.thmDecl { name := .num `_m111 i, levelParams := [], type, value }) none with
    | .ok e => env := e
    | .error x => throwError "refused: {x.toMessageData (← getOptions)}"
  return some (counted (Kernel.getDiagnostics env).unfoldCounter)

/-- `whnf`, with empty caches. `none` if it isn't a number then. -/
def elabWhnf (e : Expr) (n : Nat) : MetaM (Option (Nat × Nat)) := withOptions (diagnostics.set · true) do
  let s ← getThe Meta.State
  set { s with cache := {}, diag := {} }
  try
    let r ← whnf e
    unless r.rawNatLit? == some n || r.nat? == some n do return none
    return some (counted (← getThe Meta.State).diag.unfoldCounter)
  finally set s

def way (w : Name) (n : Nat) : Expr := mkApp (mkConst w) (mkRawNatLit n)
def byRfl (w : Name) (n : Nat) : MetaM (Expr × Expr) := return (← mkEq (way w n) (mkRawNatLit n), ← mkEqRefl (mkRawNatLit n))

def smart {α : Type} (on : Bool) : MetaM α → MetaM α := withOptions (smartUnfolding.set · on)

def statusOf (s : ReducibilityStatus) (act : MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  try
    for d in [``none7, ``step, ``search] do setReducibilityStatus d s
    act
  finally setEnv env

run_meta do
  for n in [200, 400] do
    for w in names do
      say "kernel" (short w) n (← five (do kernel [← byRfl w n]))
      say "meta, smart" (short w) n (← five (smart true (elabWhnf (way w n) n)))
      say "meta, plain" (short w) n (← five (smart false (elabWhnf (way w n) n)))
    let proved ← mkEqTrans (mkApp (mkConst ``provedTest_eq) (mkRawNatLit n)) (← mkEqRefl (mkRawNatLit n))
    say "kernel" "provedTest, by its theorem" n (← five (do kernel [((← byRfl ``provedTest n).1, proved)]))
    say "kernel" "twoCalls, two theorems" n (← five (do kernel [← byRfl ``twoCalls n, ← byRfl ``twoCalls n]))
    for (s, name) in [(ReducibilityStatus.reducible, "reducible"), (.irreducible, "irreducible")] do statusOf s do
      say "kernel" s!"twoCalls, {name}" n (← five (do kernel [← byRfl ``twoCalls n]))
      say "meta, plain" s!"twoCalls, {name}" n (← five (smart false (elabWhnf (way ``twoCalls n) n)))
      say "meta, plain" s!"twoCalls, {name}, all open" n (← five (smart false (withTransparency .all (elabWhnf (way ``twoCalls n) n))))

end M111
