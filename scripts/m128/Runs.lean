import Cleap.Bridge.M128Typed
import Cleap.Bridge.M98Client
import Cleap.Bridge.E8Rollback

/-!
Step M128: 112 checks by the command's route until step M128A (`byLean`) and by the adapter. PROTOCOL.md says what is claimed. A line for each check, separated by tabs, then the summary. It fails if the claim does.
-/
open Lean Meta Elab Command
open Cleap.Bridge.M98Client Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M128Typed Cleap.Bridge.M128Verdict
open Cleap.Bridge.M19Confirm (checked)

namespace Cleap.M128Runs

/-- As in `M128Tests`. -/
def lines (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩

/-- Runs `x` on a copy of the state, which is dropped. -/
def scratch {α : Type} (x : CommandElabM α) : CommandElabM α := fun c s => do x c (← ST.mkRef (← s.get))

/-- One check: how it ended (the constructor, for the adapter, or that it threw), the text of the exception if there is one, the microseconds, and what the environment has afterwards. -/
structure Seen where
  how : String
  text : String := ""
  us : Nat := 0
  after : String := ""

def once (ans : TermElabM Term) (c : Int) (opts : Options → Options) (typed : Bool) : CommandElabM Seen := scratch do
  let s : Seen ← liftTermElabM do
    let r ← Cleap.Bridge.M19Confirm.readAsked (← ans)
    let w ← mkAppM ``Evidence.guards #[← mkAppM ``lines #[toExpr c]]
    withOptions (fun o => Elab.async.set (opts o) false) do
      let start ← IO.monoNanosNow
      -- The command's route throws at every failure. The adapter must answer all of these requests.
      let thrown? ← IO.mkRef false
      let v ← tryCatchRuntimeEx (if typed then checked r w else .accepted <$> byLean r w) fun e => do
        thrown?.set true
        return .rejected e
      let us := ((← IO.monoNanosNow) - start) / 1000
      match v with
      | .accepted p =>
        let env ← getEnv
        let some c := env.find? p.constName! | throwError "no theorem"
        let some k := env.toKernelEnv.find? p.constName! | throwError "no theorem in the kernel"
        return { how := "accepted", us, after := s!"{c.name} {c.isTheorem} {k.isTheorem} {c.type.hash} {(Cleap.Meta.valueOrProof? c).elim 0 (·.hash)}" }
      | .rejected e => return { how := if ← thrown?.get then "threw" else "rejected", us, text := ← e.toMessageData.toString }
      | .stopped l e => return { how := l.text, us, text := ← e.toMessageData.toString }
  let e ← Cleap.Bridge.E8Rollback.exported
  return { s with after := if s.how == "accepted" then s!"{s.after} {e.decls.size} {e.entries.toList.map (·.2)}" else "" }

def median (xs : List Nat) : Nat := (xs.mergeSort (· ≤ ·))[xs.length / 2]!

#eval show CommandElabM Unit from do
  let limits : List (String × (Options → Options)) := [
    ("usual", id), ("depth 200", (maxRecDepth.set · 200)), ("depth 20000", (maxRecDepth.set · 20000)), ("beats 1", (maxHeartbeats.set · 1))]
  let mut bad := 0
  let mut ratios := []
  let mut counts : List (String × Nat) := []
  let mut first := true
  for k in [(1 : Nat), 100, 1000, 2001, 4000, 5001, 8000] do
    for right in [true, false] do
      let c : Int := ((k + 1999) / 2000 : Nat) + if right then 0 else 1
      for bare in [false, true] do
        let ans : TermElabM Term := if bare then `((boxesBare.replyAny (Request.any (boxesBare.input 5 $(quote k))) runBare)) else `((boxes.replyAny (Request.any (boxes.input 5 $(quote k))) runBoxes))
        for (l, opts) in limits do
          let (old, new) ← if first then do
              let old ← once ans c opts false
              pure (old, ← once ans c opts true)
            else do
            let new ← once ans c opts true
            pure (← once ans c opts false, new)
          first := !first
          -- The names of auxiliary theorems count up with what was elaborated before, so both routes have the same one.
          let same := new.how != "threw" && (old.how == "accepted") == (new.how == "accepted") && old.text == new.text && old.after == new.after
          unless same do bad := bad + 1
          ratios := new.us * 1000 / old.us :: ratios
          counts := match counts.lookup new.how with
            | some n => (new.how, n + 1) :: counts.filter (·.1 != new.how)
            | none => (new.how, 1) :: counts
          IO.println s!"check\t{k}\t{if right then "right" else "wrong"}\t{if bare then "bare" else "full"}\t{l}\t{old.how}\t{new.how}\t{old.us}\t{new.us}\t{same}"
  IO.println s!"sum\t{ratios.length} checks, claim failed {bad} times, {counts}, typed / untyped in thousandths at the median {median ratios}"
  if bad > 0 then throwError "the claim failed {bad} times"

end Cleap.M128Runs
