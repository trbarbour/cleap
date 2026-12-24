import Cleap.Bridge.M8Split
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M11Trial: which raised points are tried for a witness (steps M10.2 and M11.2)

doc/TASK-M10.md D4 and doc/TASK-M11.md D4 to D6. These are lists of points and nothing else. **No theorem says that they
cover the solutions, and nothing is concluded from them**: the search looks at each point, and takes numbers only
where every guard accepts them (`trial_found`, `Cleap/Bridge/M9Cases.lean`).

* `tries`, `Con.tries`: a guard that pushes up two unknowns, where the ways to share out what it lacks are too many.
* `Con.many`: a guard that pushes up three or more. First each unknown raised alone, and two at a time (`sparse`); then
  the least raises of any number of them, by growing total (`covers`), which find `3 ≤ a + b + c` with each at most 1.
  The comparison that chose this order is in `doc/reports/REPORT-M11.md`.
-/

namespace Cleap.Bridge.LeastPoint

/-! ## Two unknowns pushed up (M10.2) -/

/-- **Which of `n` ways are tried** where they are too many (step M10.2, D4), at most 64: in turn one from the first, one
from the last, and one of those spread evenly between, where there are any. Only the places are listed, not the ways. -/
def tries (n : Nat) : List Nat :=
  if n ≤ wide then List.range n else
    (List.range 21).flatMap (fun i => [i, n - 1 - i, 21 + i * (n - 43) / 21]) ++ [n - 22]

/-- The two unknowns, the one with fewer ways first. -/
def fewer (s : Int) (p : (Nat × Int) × (Nat × Int)) : (Nat × Int) × (Nat × Int) :=
  if ways s p.2.2 < ways s p.1.2 then (p.2, p.1) else p

/-- **The trial of a constraint with too many ways**: the points of those ways, by the unknown that has fewer. Nothing for
a constraint that doesn't push up exactly two. -/
def Con.tries (c : Con) (y : List Nat) : List (List Nat) :=
  match pairs? c.cs with
  | none => []
  | some p =>
    let s := dot c.cs y + c.k
    let q := fewer s p
    (LeastPoint.tries (ways s q.1.2)).map (shareAt s y q)

/-! ## Three or more pushed up (M11.2) -/

/-- The positions and sizes of the negative coefficients, the first of the list at position `i`. -/
def pushed : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | i, c :: cs => if c < 0 then (i, -c) :: pushed (i + 1) cs else pushed (i + 1) cs

/-- Whether a constraint pushes up three unknowns or more. -/
def Con.pushesMany (c : Con) : Bool := 3 ≤ (pushed 0 c.cs).length

/-- Every two of a list, in order. -/
def twos {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ twos as

/-- The lists taking turns, one of each, for at most `n` rounds. -/
def inTurn {α : Type} : Nat → List (List α) → List α
  | 0, _ => []
  | n + 1, ls => ls.filterMap List.head? ++ inTurn n (ls.map List.tail)

/-- **What `s` is made up by one unknown alone, or by two together.** The ways of the pairs take turns; those that raise
only one of the two are left out. -/
def sparse (s : Int) (y : List Nat) (ps : List (Nat × Int)) : List (List Nat) :=
  ps.map (fun p => raiseAt p.1 (up s p.2) y) ++
    inTurn wide ((twos ps).map fun p =>
      let q := fewer s p
      let n := ways s q.1.2
      ((tries n).filter fun t => t ≠ 0 ∧ t + 1 ≠ n).map (shareAt s y q))

/-- **The next vector by growing total**, and among those with one total, the next in a fixed order; `z` zeros before the
number `v`. From zeros, every vector comes once. -/
def nextFrom (z v : Nat) : List Nat → List Nat
  | [] => (v + 1) :: List.replicate z 0
  | w :: ws => if v = 0 then nextFrom (z + 1) w ws else (v - 1) :: (List.replicate z 0 ++ (w + 1) :: ws)

def nextVector : List Nat → List Nat
  | [] => []
  | v :: vs => nextFrom 0 v vs

/-- What a vector of raises adds to a constraint's negative side. -/
def gain : List (Nat × Int) → List Nat → Int
  | p :: ps, d :: ds => p.2 * d + gain ps ds
  | _, _ => 0

/-- Whether the raises make up `s`, and none of them could be one less. -/
def least (s : Int) (ps : List (Nat × Int)) (ds : List Nat) : Bool :=
  let g := gain ps ds
  s ≤ g && (ps.zip ds).all fun p => p.2 = 0 || g - p.1.2 < s

def raiseEach : List (Nat × Int) → List Nat → List Nat → List Nat
  | p :: ps, d :: ds, y => raiseEach ps ds (raiseAt p.1 d y)
  | _, _, y => y

/-- The vectors that `covers` goes through. -/
def window : Nat := 400

/-- **The least raises that make up `s`**, by growing total: those among the `n` vectors from `ds` on. -/
def coversFrom (s : Int) (y : List Nat) (ps : List (Nat × Int)) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, ds =>
    if least s ps ds then raiseEach ps ds y :: coversFrom s y ps n (nextVector ds) else coversFrom s y ps n (nextVector ds)

/-- The same from the least total that can do, all of it for the first unknown. -/
def covers (s : Int) (y : List Nat) (ps : List (Nat × Int)) : List (List Nat) :=
  coversFrom s y ps window (up s (ps.foldl (fun m p => max m p.2) 1) :: List.replicate (ps.length - 1) 0)

/-- **The trial of a constraint that pushes up three unknowns or more** (D4, D5). -/
def Con.many (c : Con) (y : List Nat) : List (List Nat) :=
  if c.pushesMany then
    let s := dot c.cs y + c.k
    let ps := pushed 0 c.cs
    sparse s y ps ++ covers s y ps
  else []

end Cleap.Bridge.LeastPoint
