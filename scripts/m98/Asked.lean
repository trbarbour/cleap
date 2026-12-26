import Cleap.Bridge.M21Client
import Cleap.Bridge.M98Source

/-! What the kernel is asked in step M98's measurement. Each is `true` for a case. -/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (system system_length)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation checkGuards)

namespace M98Asked

/-- The check of a derivation about the term. -/
def checks (n : Nat) (s : Guards) (D : Derivation) : Bool := (checkGuards .nil (query n s) D).isNone

/-- No derivation: only the rows, built from the term and looked at. -/
def building (n : Nat) (s : Guards) : Bool := (system (numIx .nil) 0 (query n s)).2.all fun g => decide (g.cs.length = n ∧ g.k = g.k)

def chainOf (n : Nat) (s : Guards) : M53Mixed.Outcome (system (numIx .nil) 0 (query n s)).1 (M70Before.pairs (system (numIx .nil) 0 (query n s)).2) :=
  M53Mixed.run 100 _ ((List.range n).drop 1) _

/-- The same, with the chain and the translation made here from the derivation about the last rows. -/
def carrying (n : Nat) (s : Guards) (D : Derivation) : Bool := checks n s (M88Plan.translate true (chainOf n s).chain D)

/-- The finder's derivation, or why there is none. -/
def found {n : Nat} {gs : List LeastPoint.Con} : M46Allow.Found n gs → Except String Derivation
  | .replied (.excluded D _) => .ok D
  | .replied (.point ..) => .error "point"
  | .replied (.stopped _) => .error "stopped"
  | .short .. => .error "short"

def direct (n : Nat) (s : Guards) : Except String Derivation := found (M46Allow.seek {} .nil (query n s)).1
def after (n : Nat) (s : Guards) : Except String Derivation := let o := chainOf n s; found (M46Allow.find {} o.m (M29Range.consOf o.out)).1

/-- The finder on the original rows. -/
def searching (n : Nat) (s : Guards) : Bool := match direct n s with
  | .ok _ => true
  | .error _ => false

end M98Asked
