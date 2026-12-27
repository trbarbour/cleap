import Cleap.Bridge.M128Typed

/-!
Step M128: how Lean 4.36.0's kernel counts heartbeats. The same right proof is checked eight times in a row on one thread, with a limit that suffices for one check. Between two checks something happens. PROTOCOL.md, "After the first run". It fails if an answer isn't the expected one.
-/
open Lean Elab Command
open Cleap.Bridge.M128Typed

namespace Cleap.M128Beats

def slow : Nat → Nat → Nat
  | 0, a => a + 1
  | n + 1, a => slow n (slow n a)

/-- `slow 6 0 = 64`, and its proof by computation. -/
def type : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``slow) (mkRawNatLit 6) (mkRawNatLit 0)) (mkRawNatLit 64)
def proof : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 64)
def decl (n : Name) : Declaration := .thmDecl { name := n, levelParams := [], type, value := proof }

def say : Except Kernel.Exception Environment → String
  | .ok _ => "ok" | .error .deterministicTimeout => "stopped" | .error _ => "other"

def expect (what : String) (want got : List String) : CommandElabM Unit := do
  IO.println s!"beats\t{what}\t{" ".intercalate got}"
  unless got == want do throwError "{what}: expected {want}"

/-- Eight checks by `check`, with `between` before each but the first. -/
def eight (what : String) (want : List String) (between : CoreM Unit) (check : Environment → Declaration → Except Kernel.Exception Environment) : CommandElabM Unit := do
  let env ← getEnv
  let got ← liftCoreM do
    let mut got := []
    for i in [0:8] do
      if i > 0 then between
      got := got ++ [say (check env (decl `once))]
    return got
  expect what want got

/-- The kernel's function itself. The budget suffices for one check. -/
def bare (env : Environment) (d : Declaration) : Except Kernel.Exception Environment := env.addDeclCore 5000 5000 d none

/-- A failure once the budget is used up, and all eight. -/
def once : List String := "ok" :: List.replicate 7 "stopped"
def all : List String := List.replicate 8 "ok"

#eval eight "one after the other" once (pure ()) bare
#eval eight "IO.setNumHeartbeats 0 between them" once (IO.setNumHeartbeats 0) bare
#eval eight "withCurrHeartbeats between them" once (withCurrHeartbeats (pure ())) bare
#eval eight "a promise with a synchronous continuation, kept on this thread" all (do
  let p ← IO.Promise.new (α := Nat)
  let t := p.result?.map (sync := true) id
  p.resolve 1
  discard <| IO.wait t) bare
#eval eight "addConstAsync, thrown away" all (do discard <| (← getEnv).addConstAsync (reportExts := false) `once .thm) bare
#eval eight "each in a task (checkFresh)" all (pure ()) fun env d => checkFresh env 5000 5000 d none

/-- Lean's own `addDecl` again and again, with 8 thousand heartbeats: a theorem, and a block of two definitions, which `addDecl` doesn't register ahead. -/
def byLean (what : String) (want : List String) (d : Nat → Declaration) : CommandElabM Unit := do
  let got ← liftCoreM <| withOptions (fun o => Elab.async.set (maxHeartbeats.set o 8) false) do
    let mut got := []
    for i in [0:8] do
      let env ← getEnv
      got := got ++ [← try addDecl (d i); pure "ok" catch _ => pure "stopped"]
      setEnv env
    return got
  expect what want got

def two (i : Nat) : Declaration :=
  let d (n : Name) : DefinitionVal := { name := n, levelParams := [], type, value := proof, hints := .abbrev, safety := .partial, all := [.num `p i, .num `q i] }
  .mutualDefnDecl [d (.num `p i), d (.num `q i)]

#eval byLean "Lean.addDecl, a theorem" all fun i => decl (.num `once i)
#eval byLean "Lean.addDecl, a block of two" ("ok" :: "ok" :: List.replicate 6 "stopped") two

end Cleap.M128Beats
