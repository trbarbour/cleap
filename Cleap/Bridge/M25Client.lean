import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M25Client: requests for the finite box of step M25

doc/TASK-LEAN-PARALLEL-501.md M25. `query` is a generated system as a term, as the landed `scripts/m15/Measure.lean` writes it. `halves` is a
query through the public commands.
-/

open Cleap.Source (Tm Var)
open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets)

namespace Cleap.Bridge.M25Client

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

def terms (n : Nat) (cs : List Int) : List (Int × Var (natCtx n []) .nat) :=
  (cs.zipIdx).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·)

/-- `let …; atom &> … &> x`: the unknowns, the guards in their order (coefficients, innermost unknown first, and constant), and the
innermost unknown as the result. -/
def query (n : Nat) (s : List (List Int × Int)) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

/-- `a + 2b + 2c = p`, with the result `a`. So the result is odd exactly where `p` is, and one half more for `b` satisfies the guards where
it isn't. -/
@[logic] def halves : N :=
  let p : N := free
  let c : N := free; let b : N := free; let a : N := free
  atom!(a + b + b + c + c ≤ p) &> atom!(p ≤ a + b + b + c + c) &> a
#logic_graph halves public p
#logic_neg_table halves rules [guardAtom, letFree, guardsClash, valueClash, freeN]

/-- The default run. -/
def run : RunReport halves.ctx halves.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M25Client
