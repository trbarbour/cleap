import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M21Client: the requests of step M21

doc/TASK-LEAN-PARALLEL-478.md M21. `query` is a generated system as a term, as `scripts/m15` writes it. `priced` is one of those systems with two
of its constants public, through the public commands.
-/

open Cleap.Source (Tm Var)
open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.AbsCases (natCtx lets)

namespace Cleap.Bridge.M21Client

/-- The guards of a system as text: the coefficients, innermost unknown first, and the constant. -/
abbrev Guards : Type := List (List Int × Int)

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

def terms (n : Nat) (cs : List Int) : List (Int × Var (natCtx n []) .nat) :=
  (cs.zipIdx).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·)

/-- `let …; atom &> … &> x`: the unknowns, the guards in their order, and the innermost unknown as the result. -/
def query (n : Nat) (s : Guards) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

/-- The rows of a request for `v`, from the text alone: the guards, then the result at most and at least `v`. -/
def textRows (n : Nat) (s : Guards) (v : Nat) : List Con :=
  let one := (List.range n).map fun j => if j == 0 then (1 : Int) else 0
  s.zipIdx.map (fun ((cs, k), i) => ⟨i + 1, cs, k⟩) ++ [⟨0, one, -v⟩, ⟨0, one.map (-·), v⟩]

/-- The guards of the generated system `A:17055`, with its constants 2 and 3 as `p` and `q`. -/
@[logic] def priced : N :=
  let p : N := free; let q : N := free
  let d : N := free; let c : N := free; let b : N := free; let a : N := free
  atom!(a + a + b + c + c + p ≤ d) &> atom!(a + d ≤ b + b + b + c + q) &> a
#logic_graph priced public p q
#logic_neg_table priced rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run. -/
def run : RunReport priced.ctx priced.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M21Client
