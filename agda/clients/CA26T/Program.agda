{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   n    how many prefixes are possible, how many names each leaves open, and CA25D's count
--   c    CA25E's count of feasible prefixes at the block stopped with this fuel
--   q    the k-th assignment by skipping: its solution and its place among those of the solution
--   a    q for each k from 0 to the number of assignments
--   l    the solution of the k-th assignment, by CA19B's list
--   d    the same by CA26F's numbers
--   x    wrong on purpose: as a, but impossible prefixes are skipped as if they had solutions
-- The numbers: the fuel, how many assignments a solution stands for, k, and then as in CA23F's
-- program: how many keys are decided, each with its key and 0 or 1, how many positions, their
-- keys, how many guards, and the guards.
module CA26T.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; div-helper)
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA19B.Plan using (block)
open import CA19B.Told using (solved)
open import CA21E.Fates using (two^)
open import CA23F.Program using (Reader ; one ; word ; several ; decision ; guard ; numbers ; _>>=_)
open import CA25D.Direct using (solutions)
open import CA25E.Prefixes using (walk ; feasible-prefixes)
import CA26F.Block as F
open import CA15C.Finite using (size)
open import CA26T.Exact using (nth)
open import CA26T.Prefixes
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    fuel weight place : Nat
    given  : Decisions
    width  : Nat
    keys   : Keys width
    guards : Guards width

whole : List Nat → Maybe Request
whole ns = one ns >>= λ (f , ns) → one ns >>= λ (w , ns) → one ns >>= λ (k , ns) → one ns >>= λ (d , ns) → several decision d ns >>= λ (δ , ns) →
  one ns >>= λ (n , ns) → word n ns >>= λ (ks , ns) → one ns >>= λ (g , ns) → several (guard n) g ns >>= λ (gs , ns) → done ns (request f w k δ n ks gs)
  where
  done : List Nat → Request → Maybe Request
  done []      r = just r
  done (_ ∷ _) r = nothing

row-shown : (n : Nat) → Bits n → String
row-shown zero    _       = ""
row-shown (suc n) (b , ρ) = digit b & row-shown n ρ
  where
  digit : Bool → String
  digit true  = "1"
  digit false = "0"

place-shown : (n : Nat) → Maybe (Bits n × Nat) → String
place-shown n nothing        = "none"
place-shown n (just (ρ , j)) = row-shown n ρ & ":" & primShowNat j

only-row : (n : Nat) → Maybe (Bits n) → String
only-row n nothing  = "none\n"
only-row n (just ρ) = row-shown n ρ & "\n"

-- The prefixes and the number of solutions are arguments, so that compiled code makes them once.
from-list : (n : Nat) → Keys n → Guards n → (w each : Nat) → List Decisions → Nat → Maybe (Bits n × Nat)
from-list n ks gs w each εs k = in-it (prefix-of each εs k) λ ε r → prefix-of w (solved n ε ks gs) r

up-to : (n : Nat) → Keys n → Guards n → (w each : Nat) → List Decisions → (left k : Nat) → String
up-to n ks gs w each εs zero    k = place-shown n (from-list n ks gs w each εs k) & "\n"
up-to n ks gs w each εs (suc l) k = place-shown n (from-list n ks gs w each εs k) & " " & up-to n ks gs w each εs l (suc k)

-- The solution that has the k-th assignment. Weight zero leaves no assignment.
solution-of : (k w : Nat) → Maybe Nat
solution-of k zero    = nothing
solution-of k (suc w) = just (div-helper 0 w k w)

counts : Nat → Nat → Nat → String
counts zero    _ _ = "0 - 0\n"
counts (suc h) e s = primShowNat (suc h) & " " & primShowNat e & " " & primShowNat s & "\n"

served : Char → Request → String
served 'n' (request f w k δ n ks gs) = counts (size (possible n ks gs f δ)) (open-after n ks gs f δ) (solutions n δ ks gs)
served 'c' (request f w k δ n ks gs) = primShowNat (feasible-prefixes n ks (walk n ks f δ (block n ks gs λ ρ → ρ))) & "\n"
served 'q' (request f w k δ n ks gs) = place-shown n (selected n ks gs w f δ k) & "\n"
served 'a' (request f w k δ n ks gs) = up-to n ks gs w (two^ (open-after n ks gs f δ) * w) (possible n ks gs f δ) (solutions n δ ks gs * w) 0
served 'l' (request f w k δ n ks gs) = only-row n (solution-of k w >>= nth (solved n δ ks gs))
served 'd' (request f w k δ n ks gs) = only-row n (solution-of k w >>= F.row-of n (F.solutions n ks δ n ks gs))
served 'x' (request f w k δ n ks gs) = up-to n ks gs w (two^ (open-after n ks gs f δ) * w) (paid n f δ ks) (solutions n δ ks gs * w) 0
served _   _                         = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs >>= whole)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
