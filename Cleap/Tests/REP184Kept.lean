import Cleap.Bridge.REP176Bids
import Cleap.Tests.REP163Data
import Cleap.Tests.REP184Last

/-!
# Cleap.Tests.REP184Kept: the walk of step REP176 in eight parts (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. The walk goes over all 13,700
tails for seven fields. In one proof that takes the kernel too much memory. So here each part has the tails that
begin with one field.

* `kept`: the tails that are there in the last case, three tight faces and the one table of `Cleap.Tests.REP184Last`.
* `trie`: the weights by their demands, from rows of 28.
* `front`, `part`: the empty tail, and the tails that begin with `x`. **`walk_parts`**: together they are the walk.
-/

namespace Cleap.Tests.REP184

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse
open Cleap.Tests.REP163 (fields)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The tails of the three tight faces without 0, 1 and 2, and those of `more` that have these three fields. -/
def kept : List (List Nat) :=
  REP94.words [] [(0, 2), (1, 2), (2, 2)] ++ more.filter fun w => [0, 1, 2].all fun x => w.any (Nat.beq x)

/-- The weight with the number `c`. Each row has 28 of them, with 16 bits for one, after a leading 1. -/
def weight (rows : Tree Nat) (c : Nat) : Nat :=
  match rows.get (Nat.div c 28) with
  | some r => Nat.land (Nat.shiftRight r (Nat.mul 16 (Nat.sub 27 (Nat.mod c 28)))) 65535
  | none => 0

/-- Step REP163's `grow` with these rows. A tree of all 13,700 weights would take most of the
time of a part. -/
noncomputable def grow (rows : Tree Nat) (sizes : List Nat) : Nat → List Nat → Trie :=
  List.rec (motive := fun _ => Nat → List Nat → Trie) (fun _ _ => .nil) (fun size _ next c l =>
    List.rec (motive := fun _ => List Nat → Nat → Trie) (fun _ _ => .nil) (fun x l more seen c =>
      .cons x (weight rows c) (next (Nat.succ c)
          (List.rec (motive := fun _ => List Nat → List Nat) (fun r => r) (fun y _ back r => back (y :: r)) seen l))
        (more (x :: seen) (Nat.add c size))) l [] c) sizes

/-- The weights by their demands. Nothing relies on how this is made. -/
noncomputable def trie (rows : List Nat) : Place :=
  ⟨0, grow (Tree.build 9 rows) [1957, 326, 65, 16, 5, 2, 1] 1 fields⟩

/-- The walk at the empty tail. -/
noncomputable def front (D : Nat) (N : Place) (K : List (List Nat)) : Nat :=
  bif fits D (Nat.add (heavy []) (spare (start N fields))) [] K then Nat.succ (spare (start N fields)) else 0

/-- The walk over the tails that begin with `x`. The other fields are in the order in which the walk has them. -/
noncomputable def part (D : Nat) (N : Place) (K : List (List Nat)) (x : Nat) (seen rest : List Nat) : Nat :=
  walk D 6 [step N x] (off x (start N seen) (off x (start N rest) [])) [] (after x K)

theorem walk_parts {D : Nat} {N : Place} {K : List (List Nat)} {k a b c d e f g : Nat} (h : front D N K = k + 1)
    (h₀ : part D N K 0 [] [1, 2, 3, 4, 5, 6] = a + 1) (h₁ : part D N K 1 [0] [2, 3, 4, 5, 6] = b + 1)
    (h₂ : part D N K 2 [1, 0] [3, 4, 5, 6] = c + 1) (h₃ : part D N K 3 [2, 1, 0] [4, 5, 6] = d + 1)
    (h₄ : part D N K 4 [3, 2, 1, 0] [5, 6] = e + 1) (h₅ : part D N K 5 [4, 3, 2, 1, 0] [6] = f + 1)
    (h₆ : part D N K 6 [5, 4, 3, 2, 1, 0] [] = g + 1) :
    walk D 7 [] (start N fields) [] K = (k + (a + (b + (c + (d + (e + (f + (g + 0)))))))) + 1 := by
  unfold front at h
  cases r : fits D (Nat.add (heavy []) (spare (start N fields))) [] K with
  | false => rw [r] at h; cases h
  | true =>
    rw [r] at h
    have e₁ : walk D 7 [] (start N fields) [] K =
        Bool.rec (motive := fun _ => Nat) 0 (join (Nat.succ (spare (start N fields)))
          (join (part D N K 0 [] [1, 2, 3, 4, 5, 6]) (join (part D N K 1 [0] [2, 3, 4, 5, 6])
              (join (part D N K 2 [1, 0] [3, 4, 5, 6])
            (join (part D N K 3 [2, 1, 0] [4, 5, 6]) (join (part D N K 4 [3, 2, 1, 0] [5, 6])
                (join (part D N K 5 [4, 3, 2, 1, 0] [6])
              (join (part D N K 6 [5, 4, 3, 2, 1, 0] []) 1))))))))
          (fits D (Nat.add (heavy []) (spare (start N fields))) [] K) := rfl
    rw [e₁, r, h₀, h₁, h₂, h₃, h₄, h₅, h₆, show Nat.succ (spare (start N fields)) = k + 1 from h]
    rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP184.walk_parts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms walk_parts

end Cleap.Tests.REP184
