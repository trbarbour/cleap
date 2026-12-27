import Cleap.Bridge.M127Boundary
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.AddRefRec

/-!
Step M127: commands of the tree, interrupted at moments spread over the time that each takes, with the boundary and without it. PROTOCOL.md says what is claimed. A line for each run, separated by tabs, then the summary. It fails if the claim does.
-/
open Lean Elab Command
open Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M127Boundary
open Cleap.Bridge.E8Rollback (exported gained)

namespace Cleap.M127Runs

/-- Runs `x` and drops all it did. -/
def scratch {α : Type} (x : CommandElabM α) : CommandElabM α := fun c s => do x c (← ST.mkRef (← s.get))

/-- The module as a caller sees it: each declaration with its type and value and each extension's number of entries, and then the counters for fresh names. Hashes are compared, so an equality here is one up to a clash of 64 bits. -/
def print : CommandElabM (UInt64 × UInt64) := do
  let env ← getEnv
  let e ← exported
  let decls := (e.decls.qsort Name.lt).map fun n => match env.find? n with
    | some c => mixHash n.hash (mixHash c.type.hash ((Cleap.Meta.valueOrProof? c).elim 0 (·.hash)))
    | none => n.hash
  return (hash (decls, e.entries.map (·.2)), hash ((← get).ngen.idx, (← get).nextMacroScope))

/-- What an undisturbed run gives: the names, and the module after it. -/
structure Undisturbed where
  names : List Name
  after : UInt64 × UInt64

/-- One run: how it ended, its microseconds, the constants and the extensions with entries left, the names that only the elaborator has, and what the same request gives then: `same` as undisturbed, the same but for the `counters` of fresh names, something `else`, or `fails` if it throws or logs an error, whatever it leaves. -/
structure Seen where
  how : String
  us : Nat
  names : Nat
  records : Nat
  listed : Nat
  again : String

/-- The errors logged so far. -/
def errors : CommandElabM Nat := return ((← get).messages.toList.filter (·.severity == .error)).length

/-- `cmd` in this state, interrupted after `ms` milliseconds if that is given. -/
def once (cmd : Syntax) (guarded : Bool) (ms? : Option Nat) (expected : Undisturbed) : CommandElabM Seen := scratch do
  let before ← exported
  let t ← IO.CancelToken.new
  let x : CommandElabM Unit := withReader ({ · with cancelTk? := some t }) (elabCommand cmd)
  if let some ms := ms? then discard <| IO.asTask (prio := .dedicated) (do IO.sleep ms.toUInt32; t.set)
  let start ← IO.monoNanosNow
  let o ← caught (if guarded then isolated x else x)
  let took := ((← IO.monoNanosNow) - start) / 1000
  let how := match o with | .ok () => "finished" | .error e => if e.isInterrupt then "interrupted" else "other"
  let (ds, es) := gained before (← exported)
  let env ← getEnv
  let listed := (expected.names.filter fun n => (env.find? n).isSome && (env.toKernelEnv.find? n).isNone).length
  let logged ← errors
  let retry ← if how != "finished" then caught (elabCommand cmd) else pure (.ok ())
  let failed := retry matches .error _ || (← errors) > logged
  let now ← print
  let again := if failed then "fails" else if now == expected.after then "same" else if now.1 == expected.after.1 then "counters" else "else"
  return ⟨how, took, ds.length, es.length, listed, again⟩

def median (xs : List Nat) : Nat := (xs.mergeSort (· ≤ ·))[xs.length / 2]!

/-- The runs of one command. Afterwards it is run once more and kept. -/
def study (tag : String) (cmd : Syntax) (moments : Nat) : CommandElabM (Nat × Nat) := do
  let expected ← scratch do
    let before ← exported
    elabCommand cmd
    return Undisturbed.mk (gained before (← exported)).1 (← print)
  let mut bare := []
  let mut boxed := []
  for i in [0:5] do
    for guarded in (if i % 2 = 0 then [false, true] else [true, false]) do
      let r ← once cmd guarded none expected
      unless r.how == "finished" && r.again == "same" do throwError "{tag}: an undisturbed run differs"
      if guarded then boxed := r.us :: boxed else bare := r.us :: bare
  let (a, b) := (median bare, median boxed)
  IO.println s!"time\t{tag}\t{a}\t{b}"
  let mut bad := 0
  if b * 100 ≥ a * 105 then
    IO.println s!"cost\t{tag}\tthe boundary costs 5% or more"
    bad := bad + 1
  let mut stays := 0
  for i in [0:moments] do
    let ms := a * (i + 1) / (moments + 1) / 1000
    for guarded in [false, true] do
      let r ← once cmd guarded (some ms) expected
      IO.println s!"run\t{tag}\t{if guarded then "isolated" else "bare"}\t{ms}\t{r.how}\t{r.us}\t{r.names}\t{r.records}\t{r.listed}\t{r.again}"
      if r.how == "interrupted" && r.names + r.records + r.listed > 0 && !guarded then stays := stays + 1
      if guarded && (r.how == "other" || r.again != "same" || (r.how == "interrupted" && r.names + r.records + r.listed > 0)) then bad := bad + 1
      if r.how == "other" then bad := bad + 1
  let logged ← errors
  elabCommand cmd
  if (← errors) > logged then throwError "{tag}: the command fails"
  return (bad, stays)

/-- `#study n in cmd*`: every command in turn, interrupted at `n` moments. -/
elab "#study " n:num " in" cmds:(ppLine command)* ppLine "#study_end" : command => do
  let mut bad := 0
  for c in cmds do
    let tag := ((c.raw.getSubstring?.map (·.toString)).getD "" |>.splitOn " ").head!
    let (b, s) ← study tag c n.getNat
    IO.println s!"sum\t{tag}\tclaim failed {b} times\tleft something without the boundary {s} times"
    bad := bad + b
  if bad > 0 then throwError "the claim failed {bad} times"

end Cleap.M127Runs

/-! ## The commands: those of step M98's client, with small coefficients -/

namespace Cleap.M127Runs.Client

open Cleap.Std (N)
open Cleap.Bridge.M23Round (Derivation)

/-- Two copies of the second guard, and then its sum with the third. At `k = 1` there is no result. -/
def evidence : Derivation :=
  ⟨[⟨.div 2 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩

#study 20 in
@[logic] def pairs : N :=
  let p : N := free; let k : N := free
  let t : N := free; let b : N := free; let a : N := free
  atom!(p ≤ t) &> atom!(2 * a + 2 * b + k ≤ 2 * t) &> atom!(2 * t ≤ 2 * a + 2 * b + 1) &> a
#logic_graph pairs public p k
#logic_neg_table pairs rules [guardAtom, letFree, guardsClash, valueClash, freeN]
#logic_neg_confirm (pairs.replyAny (Request.any (pairs.input 5 1)) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport pairs.ctx pairs.L)) by (.guards evidence) as none
#study_end

end Cleap.M127Runs.Client
