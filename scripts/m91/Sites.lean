import Requests
import Cleap.Bridge.M91Read

/-!
# Where a request reads its public inputs, and what each reading costs (step M91, private to this directory)

`m91_site "SITE" LO Z N` has the kernel evaluate one part of the command's work alone, on the request `sum` at `LO`, `Z`, so many times.
`m91_found "WAY" LO Z N` has it check that `2 LO` is a result, by the command's first search and its check. PROTOCOL.md has the sites and the ways.
`m91_wrong LO N` gives it a reading that is one too large. `m91_show "any" LO Z`, `"value"` and `"skipped"` run `#logic_neg_show`.
A line has the name, both inputs, what came of it, microseconds (the median), and how often `Val.num?` and `Val.ofNat` were unfolded.
-/

open Lean Meta Elab Command
open Cleap.Source (Val Env Tm Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M74Inputs (Supplied)
open Cleap.Bridge.M91Read
open Cleap.Bridge.NegSettled (settled settled_eq)

namespace M91

noncomputable abbrev env (lo z : Nat) : Env [.nat, .nat] := Inp.env (sum.input lo z)
noncomputable abbrev body : Tm [.nat, .nat] .nat := sum.negQuery.body
noncomputable abbrev value (lo : Nat) : Val .nat := .ofNat (2 * lo)
noncomputable abbrev known (lo z : Nat) : Supplied [.nat, .nat] := (Supplied.nil.add lo).add z

/-! ## The parts of the command, each as a test that holds

The generated declarations aren't compiled, so nor are these. -/

noncomputable def count (lo _z : Nat) : Bool := decide ((Val.ofNat lo).num? = some lo)
noncomputable def total (lo z : Nat) : Bool := decide (Inp.Total (sum.input lo z))
noncomputable def rules (lo z : Nat) : Bool := (sum.negChecker.check sum.negTable (env lo z) body (value lo)).isNone
noncomputable def exactness (lo z : Nat) : Bool := (fun b => b || !b) (sum.negChecker.exactAt sum.negTable (env lo z) body (value lo))
noncomputable def search (lo z : Nat) : Bool := (Cleap.Bridge.LeastPoint.leastOf (env lo z) body).isSome
noncomputable def replay (lo z : Nat) : Bool := (Cleap.Bridge.AnyWitness.valueBin [lo, lo] (env lo z) body).isSome
noncomputable def member (lo z : Nat) : Bool := (Cleap.Bridge.ValueAnswer.member? (env lo z) body (value lo)).isSome
noncomputable def leftOut (lo z : Nat) : Bool := (Cleap.Bridge.AnyWitness.leftOut? sum.negTable.names (env lo z) body).isNone
/-- What takes their place. -/
noncomputable def totalN (lo z : Nat) : Bool := numbers (known lo z).nums
noncomputable def searchN (lo z : Nat) : Bool := (leastFrom (ix (known lo z).nums) body).isSome
noncomputable def replayN (lo z : Nat) : Bool := (numberAt? [lo, lo] (known lo z).nums body).isSome

def sites : List (String × Name) := [("count", ``count), ("total", ``total), ("rules", ``rules), ("exactness", ``exactness), ("search", ``search), ("replay", ``replay), ("member", ``member),
  ("leftOut", ``leftOut), ("totalN", ``totalN), ("searchN", ``searchN), ("replayN", ``replayN)]

/-! ## Timing -/

def kernel (env : Environment) (type value : Expr) : MetaM (Except Kernel.Exception Environment) := do
  let opts ← getOptions
  return env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize (.thmDecl { name := `_m91, levelParams := [], type, value }) none

def measured (name : String) (lo z n : Nat) (type value : Expr) : MetaM Unit := do
  let mut all : Array Nat := #[]
  let mut how := "accepted"
  for _ in List.range n do
    let t0 ← IO.monoNanosNow
    let r ← kernel (← getEnv) type value
    if let .error x := r then how := ((← (x.toMessageData (← getOptions)).toString).takeWhile (· != '\n')).toString
    all := all.push ((← IO.monoNanosNow) - t0)
  let s := all.qsort (· < ·)
  let seen ← match ← kernel (Kernel.enableDiag (← getEnv) true) type value with
    | .ok env =>
      let d := Kernel.getDiagnostics env
      let of (c : Name) := (d.unfoldCounter.find? c).getD 0
      pure s!"{of ``Val.num?} {of ``Val.ofNat}"
    | .error _ => pure "-"
  IO.println s!"M91\t{name}\t{lo}\t{z}\t{how}\t{s[s.size / 2]! / 1000}\t{seen}"

elab "m91_site " site:str lo:num z:num n:num : command => liftTermElabM do
  let some (_, c) := sites.find? (·.1 == site.getString) | throwError "no such site"
  let yes := mkConst ``true
  let type ← mkEq (mkApp2 (mkConst c) (toExpr lo.getNat) (toExpr z.getNat)) yes
  measured site.getString lo.getNat z.getNat n.getNat type (← mkEqRefl yes)

theorem point (lo z : Nat) {pub : Nat → Int} {ns : Nums [.nat, .nat]} (h : Reads (env lo z) ns) (hf : found? pub ns body = some ⟨[lo, lo], 2 * lo⟩) :
    Derives (env lo z) body (.ofNat (2 * lo)) := found_derives h hf

theorem byToday (lo z : Nat) (h : found? (numIx (env lo z)) (read (env lo z)) body = some ⟨[lo, lo], 2 * lo⟩) : Derives (env lo z) body (.ofNat (2 * lo)) := point lo z (reads_read _) h
theorem bySearch (lo z : Nat) (h : found? (ix (known lo z).nums) (read (env lo z)) body = some ⟨[lo, lo], 2 * lo⟩) : Derives (env lo z) body (.ofNat (2 * lo)) := point lo z (reads_read _) h
theorem byReplay (lo z : Nat) (h : found? (numIx (env lo z)) (known lo z).nums body = some ⟨[lo, lo], 2 * lo⟩) : Derives (env lo z) body (.ofNat (2 * lo)) := point lo z (known lo z).reads h
theorem byBoundary (lo z : Nat) (h : found? (ix (known lo z).nums) (known lo z).nums body = some ⟨[lo, lo], 2 * lo⟩) : Derives (env lo z) body (.ofNat (2 * lo)) :=
  point lo z (known lo z).reads h

def ways : List (String × Name) := [("today", ``byToday), ("search only", ``bySearch), ("replay only", ``byReplay), ("boundary", ``byBoundary)]

elab "m91_found " way:str lo:num z:num n:num : command => liftTermElabM do
  let some (_, c) := ways.find? (·.1 == way.getString) | throwError "no such way"
  let args := #[toExpr lo.getNat, toExpr z.getNat]
  let f := mkAppN (mkConst c) args
  let .forallE _ h type _ ← instantiateForall (← inferType (mkConst c)) args | throwError "no premise"
  let some (_, _, known) := h.eq? | throwError "no equation"
  measured way.getString lo.getNat z.getNat n.getNat type (mkApp f (← mkEqRefl known))

/-- `Reads`, with its binder explicit, so that a term can be passed. -/
abbrev ReadsAll (ρ : Env [.nat, .nat]) (ns : Nums [.nat, .nat]) : Prop := Reads ρ ns

/-- A reading that is one too large, passed off as that of the environment. -/
elab "m91_wrong " lo:num n:num : command => liftTermElabM do
  let wrong := mkApp2 (mkConst ``known) (toExpr (lo.getNat + 1)) (toExpr 3)
  let value ← mkAppM ``Supplied.reads #[wrong]
  let type ← mkAppM ``ReadsAll #[mkApp2 (mkConst ``env) (toExpr lo.getNat) (toExpr 3), ← mkAppM ``Supplied.nums #[wrong]]
  measured "wrong reading" lo.getNat 3 n.getNat type value

/-- The generated reply without its test that the input is total (added after the first run). -/
noncomputable def skipped (lo z : Nat) : AnyAnswer sum.negChecker sum.negQuery sum.negTable (Request.any (sum.input lo z)) Cleap.Std.N sum.run :=
  settled (q := sum.negQuery) (input := sum.input lo z) (total_input (known lo z).reads rfl) (fun ρ _ => replyAnyAt sum.negChecker sum.negQuery sum.negTable (Request.any (sum.input lo z)) ρ sum.witness?) sum.run

theorem skipped_eq (lo z : Nat) : sum.replyAny (Request.any (sum.input lo z)) sum.run = skipped lo z :=
  settled_eq (q := sum.negQuery) (input := sum.input lo z) (E := AnyExplained sum.negChecker sum.negQuery sum.negTable (Request.any (sum.input lo z))) (total_input (known lo z).reads rfl)
    (fun ρ _ => replyAnyAt sum.negChecker sum.negQuery sum.negTable (Request.any (sum.input lo z)) ρ sum.witness?) sum.run

/-- The whole command: any result, the value `2 LO`, or any result by `skipped`. -/
elab "m91_show " what:str lo:num z:num : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  if what.getString == "value" then elabCommand (← `(#logic_neg_show sum.reply (Request.value (sum.input $lo $z) (.ofNat (2 * $lo))) sum.run))
  else if what.getString == "skipped" then elabCommand (← `(#logic_neg_show skipped $lo $z))
  else elabCommand (← `(#logic_neg_show sum.replyAny (Request.any (sum.input $lo $z)) sum.run))
  let t1 ← (IO.monoNanosNow : BaseIO Nat)
  let ms := (← get).messages.toList
  modify fun s => { s with messages := before }
  let text := "; ".intercalate (← ms.mapM fun m => return ((← m.data.toString).takeWhile (· != '\n')).toString)
  IO.println s!"M91\tshow {what.getString}\t{lo.getNat}\t{z.getNat}\t{text}\t{(t1 - t0) / 1000}\t-"

end M91
