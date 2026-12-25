import Cleap.Bridge.M31Partition

/-!
# The systems of `M31Partition` beside those of step M17's program (step M31)

`lake lean scripts/m31/Compare.lean`, after `lake build`. `draw` and `drawn` are copied from `scripts/m17/Measure.lean`, and use Lean's own `StdGen` and
`randNat`. `systemAt` has a generator of its own that the kernel can compute with. This compares 10,000 systems for each of four seeds. It is a finite
check: that the two generators agree for every seed isn't proved.
-/

open Cleap.Bridge.M31Partition

def rnd (g : StdGen) (lo hi : Int) : Int × StdGen := let (a, g) := randNat g 0 (hi - lo).toNat; (lo + a, g)

def draw (g : StdGen) (n m : Nat) : List (List Int × Int) × StdGen := Id.run do
  let mut g := g; let mut out := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      let (c, g') := rnd g (-2) 2; g := g'; cs := c :: cs
    let (k, g') := rnd g (-3) 3; g := g'
    out := (cs, k) :: out
  return (out, g)

def compareSets (seed count : Nat) : IO Unit := do
  let mut g := mkStdGen seed; let mut s := start seed
  for i in List.range count do
    let (n, g1) := randNat g 3 5; let (m, g2) := randNat g1 4 7
    let (gs, g3) := draw g2 n m; g := g3
    unless system₁ s = (n, gs) do throw (.userError s!"seed {seed}, place {i}: another system")
    s := jump s
  IO.println s!"seed {seed}: the same {count} systems"

#eval compareSets 17 10000
#eval compareSets 18 10000
#eval compareSets 0 10000
#eval compareSets 9007199254740993 10000
