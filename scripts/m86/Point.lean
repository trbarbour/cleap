import Cleap.Bridge.M21Client
import Cleap.Bridge.M86Point

/-!
# The kernel's time for a point under a limit (step M86, private to this directory)

`m86 "WAY" "SHAPE" DIGITS REPEATS` has the kernel check one equation of PROTOCOL.md by reflexivity, so many times, and prints microseconds: the median, the least and the most.
-/

open Lean Meta Elab Command
open Cleap.Source (Tm)
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M86Point

namespace M86

structure Point where
  term : Tm [] .nat
  numbers : List Nat

def chain (m : Nat) : Point := ⟨query 3 [([-1, 0, 0], m), ([1, -1, 0], 0), ([0, 2, -1], 0), ([0, 0, 1], -(2 * m : Nat))], [2 * m, m, m]⟩
def scale (m : Nat) : Point := ⟨query 1 [([(m : Int)], -(m * m : Nat)), ([-(m : Int)], (m * m : Nat))], [m]⟩

def plain (p : Point) : Option Nat := numberAt? p.numbers .nil p.term
def within (p : Point) : Reply := check 1000000000 p.numbers .nil p.term
def stops (p : Point) : Bool := match check 8 p.numbers .nil p.term with
  | .wide (.guard 1) _ => true
  | _ => false

def equation (way shape : String) (d : Nat) : MetaM (Expr × Expr) := do
  let m := toExpr (2 ^ d - 1)
  let p ← match shape with
    | "chain" => pure (mkApp (mkConst ``chain) m)
    | "scale" => pure (mkApp (mkConst ``scale) m)
    | _ => throwError "shape {shape}"
  match way with
  | "plain" => return (mkApp (mkConst ``plain) p, ← mkAppM ``Option.some #[m])
  | "within" => return (mkApp (mkConst ``within) p, ← mkAppM ``Reply.done #[← mkAppM ``Verdict.value #[m]])
  | "stopped" => return (mkApp (mkConst ``stops) p, mkConst ``true)
  | "log2" => return (mkApp (mkConst ``Cleap.Bridge.M66Width.size) m, toExpr d)
  | "bits" => return (mkApp (mkConst ``bits) m, toExpr d)
  | _ => throwError "way {way}"

elab "m86 " way:str shape:str d:num n:num : command => do
  let mut all : Array Nat := #[]
  let (lhs, rhs) ← liftTermElabM (equation way.getString shape.getString d.getNat)
  let decl ← liftTermElabM do
    return Declaration.thmDecl { name := `_m86, levelParams := [], type := ← mkEq lhs rhs, value := ← mkEqRefl rhs }
  for _ in List.range n.getNat do
    let t0 ← IO.monoNanosNow
    match (← getEnv).addDeclCore 0 (maxRecDepth.get (← getOptions)).toUSize decl none with
    | .error x => throwError x.toMessageData (← getOptions)
    | .ok _ => pure ()
    all := all.push ((← IO.monoNanosNow) - t0)
  let s := all.qsort (· < ·)
  IO.println s!"M86\t{way.getString}\t{shape.getString}\t{d.getNat}\t{s[s.size / 2]! / 1000}\t{s[0]! / 1000}\t{s[s.size - 1]! / 1000}"

end M86
