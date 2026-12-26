import Frame
import Wrong

/-!
# The worker (step M72), private to this directory

`m72_work NONCE FAULT` stands in a file that imports the parent's definitions from `M72Job`. It runs the whole reply to `_m72.answer` in Lean's interpreter and
writes it, as a term, to the file `reply`. Nothing that it writes is trusted.

`compiled` is taken from step M47: Lean 4.36 has no code for definitions that `#logic_neg_table` made in another file, so copies get code here.

A **fault** makes the worker fail on purpose, for the controls. The parent never sends one from `m72_show`.
-/

open Lean Meta Elab Command
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply

namespace M72

/-! ## Code for the generated definitions (after step M47) -/

def withoutCode (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec visit : Nat → Name → NameSet × Array Name → MetaM (NameSet × Array Name)
    | 0, _, s => return s
    | fuel + 1, n, (seen, out) => do
      if seen.contains n then return (seen, out)
      let seen := seen.insert n
      let some (.defnInfo d) := env.find? n | return (seen, out)
      if (IR.findEnvDecl env n).isSome || env.isProjectionFn n || (Match.Extension.getMatcherInfo? env n).isSome || (← isProp d.type) then return (seen, out)
      if ← forallTelescope d.type fun _ b => return (← whnf b).isSort then return (seen, out)
      let (seen, out) ← d.value.getUsedConstants.foldlM (init := (seen, out)) fun s m => visit fuel m s
      return (seen, out.push n)
  return (← e.getUsedConstants.foldlM (init := ({}, #[])) fun s n => visit 10000 n s).2

def compiled (e : Expr) : MetaM Expr := do
  let ns ← withoutCode e
  let copy (n : Name) : Name := `_m72copy ++ n
  let names : NameSet := ns.foldl (·.insert ·) {}
  let over (x : Expr) : Expr := x.replace fun | .const n ls => if names.contains n then some (.const (copy n) ls) else none | _ => none
  for n in ns do
    let d ← getConstInfoDefn n
    addDecl (.defnDecl { d with name := copy n, type := over d.type, value := over d.value, all := [copy n] })
    compileDecls #[copy n]
  return over e

/-! ## The run -/

unsafe def runTerm (e : Expr) : MetaM Expr := evalExpr Expr (mkConst ``Expr) e

/-- The reply to the answer as a term, and the clock. -/
unsafe def propose (answer : Name) : MetaM (Expr × M72.Inside) := do
  let a := mkConst answer
  let isValue := (← instantiateMVars (← inferType a)).headBeta.isAppOf ``Answer
  let program ← mkAppM ``toExpr #[← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]]
  let (program, code) ← M65.clocked fun _ => compiled program
  let (lit, run) ← M65.clocked fun _ => runTerm program
  return (lit, { code, run })

/-! ## Faults -/

/-- A recursion that isn't a loop, so that it uses the stack. -/
def deep : Nat → Nat
  | 0 => 0
  | n + 1 => deep n + n % 3

def faults : List String :=
  ["garbage", "empty", "stale", "truncated", "checksum", "unlisted", "status", "source", "long", "sleep", "spin", "memory", "exit", "abort", "overflow"]

unsafe def work (nonce : Nat) (fault : String) : MetaM Unit := do
  let put (s : String) : IO Unit := IO.FS.writeFile "reply" s
  let honest : MetaM (Expr × M72.Inside) := propose `_m72.answer
  let send (nonce : Nat) (e : Expr) (t : Inside) : MetaM String := do
    let (r, text) ← M65.clocked fun _ => return write e
    match r with
    | .ok ws => return frame nonce { t with text } (" ".intercalate ws.toList)
    | .error why => throwError why
  match fault with
  | "none" => let (e, t) ← honest; put (← send nonce e t)
  | "garbage" => put "has a result: 5, believe me\n"
  | "empty" => put ""
  | "stale" => let (e, t) ← honest; put (← send (nonce + 1) e t)
  | "truncated" => let (e, t) ← honest; let s ← send nonce e t; put (s.take (s.length * 2 / 3)).toString
  | "checksum" => let (e, t) ← honest; put ((← send nonce e t).replace "Reply.mk" "Reply.km")
  | "unlisted" => put (frame nonce {} "c0:_m72.answer")
  | "status" | "source" =>
    let (e, t) ← honest
    let some r := ((M65.from? (← M65.normal e) : Option ValueReply).map M65.AnyRecord.value) | throwError "not for this request"
    put (← send nonce (r.spoiled (if fault == "status" then .status else .source)).1 t)
  | "long" => put (frame nonce {} (String.ofList (List.replicate 50000000 'a')))
  | "sleep" => IO.sleep 600000
  | "spin" => while true do if (← IO.monoNanosNow) == 0 then break
  | "memory" =>
    let mut all : Array (Array Nat) := #[]
    for i in [0:100000] do all := all.push (Array.replicate 1000000 i)
    put (toString all.size)
  | "exit" => IO.Process.exit 3
  | "abort" => discard <| IO.Process.output { cmd := "sh", args := #["-c", "kill -ABRT $PPID"] }
  | "overflow" => put (toString (deep (← IO.monoNanosNow)))
  | _ => throwError "unknown fault {fault}"

syntax "m72_work " num str : command
@[command_elab commandM72_work__] unsafe def elabWork : CommandElab := fun stx => liftTermElabM do
  let nonce := (stx[1].isNatLit?).get!
  try work nonce (stx[2].isStrLit?).get!
  catch x => IO.FS.writeFile "reply" (frameFailure nonce ((← x.toMessageData.toString).replace "\n" " " |>.take 500).toString)

end M72
