import Cleap.Bridge.M95Tests

/-!
Step M95: how far the numbers of simplex tables stay below the proved bound. `lake env lean --run scripts/m95/Sample.lean`, a few seconds.
Fixed seed. Each run takes 40 pivots at random equations and columns, also where the simplex method would not. It stops with an error at a number above the bound.
-/

open Cleap.Bridge.M30Bound (Tab start)
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M95Minors (factorial)
open Cleap.Bridge.M95Reach Cleap.Bridge.M95Tests

def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

/-- A number from `-b` to `b`, from 192 random digits. -/
def draw (s : UInt64) (b : Nat) : Int :=
  let u := step (s ^^^ 0x9E3779B97F4A7C15)
  let v := step (u ^^^ 0xC2B2AE3D27D4EB4F)
  (((s.toNat * 2 ^ 64 + u.toNat) * 2 ^ 64 + v.toNat) % (2 * b + 1) : Nat) - (b : Int)

def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def main : IO Unit := do
  let mut s : UInt64 := 88172645463325252
  let mut tables := 0
  IO.println "n  bits | largest number, in bits: found, L^(j+1), (j+1)! B^(j+1) | same at j = n, mean share of L^(n+1)"
  for n in [2, 4, 6] do
    for b in [2, 32, 128] do
      let mut found := 0
      let mut sparse := 0
      let mut dense := 0
      let mut share := 0
      let mut full := 0
      for _ in [0:60] do
        let mut facts : List (Src × Row) := []
        for i in [0:n + 2] do
          let mut cs : List Int := []
          for _ in [0:n] do s := step s; cs := draw s (2 ^ b - 1) :: cs
          s := step s
          facts := (.row i, (cs, draw s (2 ^ b - 1))) :: facts
        let first := start n facts
        let L := facts.foldl (fun m f => max m (total f.2)) 1
        let B := facts.foldl (fun m f => f.2.1.foldl (fun m c => max m c.natAbs) (max m f.2.2.natAbs)) 1
        let mut t : Tab := first
        for _ in [0:40] do
          s := step s
          let i := (s >>> 5).toNat % (n + 2)
          s := step s
          match run t [(i, (s >>> 5).toNat % n)] with
          | none => continue
          | some u =>
            t := u
            tables := tables + 1
            let j := solved first u
            let m := most u
            if L ^ (j + 1) < m || factorial (j + 1) * B ^ (j + 1) < m then throw <| IO.userError s!"above the bound: {facts.map (·.2)}"
            found := max found (bits m)
            sparse := max sparse (bits (L ^ (j + 1)))
            dense := max dense (bits (factorial (j + 1) * B ^ (j + 1)))
            if j = n then
              share := share + 1000 * bits m / bits (L ^ (j + 1))
              full := full + 1
      IO.println s!"{n}  {b} | {found}, {sparse}, {dense} | {share / (max full 1)} per thousand of {full}"
  IO.println s!"{tables} tables, none above the bound"
