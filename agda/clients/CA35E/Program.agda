{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A request is a letter and then numbers:
--   r    the blocks are read and joined, and only the number of conditions is printed
--   n    how many tuples, by CA27F's number of the joint block
--   s    0 or 1: does CA13H's store say that there is a row?
--   f    the search: 0 and the certificate, or 1 and the tuple
--   u    the walk of the search before its ends are compared: 0 and the walk, or 1
--   c    0 or 1: does the checker accept the given certificate?
--   t    the search with a limit, which is the certificate's first number: 0 and the certificate, or 2
-- First comes a certificate with its length first, which only `c` and `t` look at. Then the number of
-- positions, how many more blocks there are than one, and the blocks: the number of names, a name for
-- each position (the last one first), the number of conditions, and the conditions. 0 x and 1 x give a
-- bit, 2 x y says equal and 3 x y different. The newest name is 0.
module CA35E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Val ; Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Store ; solve)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA30R.Program using (shown)
open import CA35E.Cycle hiding (_then_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private
  infixl 4 _then_
  _then_ : {A B : Set} → Maybe (A × List Nat) → (A → List Nat → Maybe B) → Maybe B
  nothing       then f = nothing
  just (x , ns) then f = f x ns

  a-number : List Nat → Maybe (Nat × List Nat)
  a-number []       = nothing
  a-number (n ∷ ns) = just (n , ns)

  name : (w : Nat) → List Nat → Maybe (Var w × List Nat)
  name w ns = a-number ns then λ x ns → found w x ns
    where
    found : (w : Nat) → Nat → List Nat → Maybe (Var w × List Nat)
    found zero    _       ns = nothing
    found (suc w) zero    ns = just (inl tt , ns)
    found (suc w) (suc x) ns = found w x ns then λ y ns → just (inr y , ns)

  -- The last position is read first.
  selection : (w j : Nat) → List Nat → Maybe (Selection w j × List Nat)
  selection w zero    ns = just (tt , ns)
  selection w (suc j) ns = name w ns then λ x ns → selection w j ns then λ s ns → just ((s , x) , ns)

  condition : (w : Nat) → Nat → List Nat → Maybe (Atom w × List Nat)
  condition w 0 ns = name w ns then λ x ns → just (x is false , ns)
  condition w 1 ns = name w ns then λ x ns → just (x is true , ns)
  condition w 2 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≐ y , ns)
  condition w 3 ns = name w ns then λ x ns → name w ns then λ y ns → just (x ≢ y , ns)
  condition w _ ns = nothing

  conditions : (w k : Nat) → List Nat → Maybe (Problem w × List Nat)
  conditions w zero    ns = just ([] , ns)
  conditions w (suc k) ns = a-number ns then λ r ns → condition w r ns then λ c ns → conditions w k ns then λ cs ns → just (c ∷ cs , ns)

  a-block : (j : Nat) → List Nat → Maybe (Block j × List Nat)
  a-block j ns = a-number ns then λ w ns → selection w j ns then λ s ns → a-number ns then λ k ns → conditions w k ns then λ cs ns → just (block w s cs , ns)

  -- CA27F's joint block, one block after the other
  more-blocks : (j n : Nat) → Block j → List Nat → Maybe (Block j × List Nat)
  more-blocks j zero    a ns = just (a , ns)
  more-blocks j (suc n) a ns = a-block j ns then λ b ns → more-blocks j n (joint a b) ns

  -- A certificate, with its length first
  places : (k : Nat) → List Nat → Maybe (List Nat × List Nat)
  places zero    ns = just ([] , ns)
  places (suc k) ns = a-number ns then λ a ns → places k ns then λ as ns → just (a ∷ as , ns)

  record Asked : Set where
    constructor asked
    field
      {positions} : Nat
      certificate : List Nat
      a-joint     : Block positions

  read-all : List Nat → Maybe Asked
  read-all ns = a-number ns then λ k ns → places k ns then λ ps ns → a-number ns then λ j ns → a-number ns then λ n ns → a-block j ns then λ a ns → more-blocks j n a ns then finished ps
    where
    finished : {j : Nat} → List Nat → Block j → List Nat → Maybe Asked
    finished ps b []      = just (asked ps b)
    finished ps b (_ ∷ _) = nothing

  bit-of : Bool → Nat
  bit-of true  = 1
  bit-of false = 0

  bits : (j : Nat) → Val j → List Nat → List Nat
  bits zero    v       ns = ns
  bits (suc j) (v , b) ns = bits j v (bit-of b ∷ ns)

  one-or-none : {A : Set} → Maybe A → List Nat
  one-or-none nothing  = 0 ∷ []
  one-or-none (just _) = 1 ∷ []

  the-verdict : {j : Nat} → Verdict j → List Nat
  the-verdict (empty ns) = 0 ∷ ns
  the-verdict (shows v)  = 1 ∷ bits _ v []

  the-walk : {n : Nat} → Found n → List Nat
  the-walk (cycle ns)  = 0 ∷ ns
  the-walk (store _ _) = 1 ∷ []

  the-try : Maybe Certificate → List Nat
  the-try (just ns) = 0 ∷ ns
  the-try nothing   = 2 ∷ []

  limit : List Nat → Nat
  limit []      = 0
  limit (k ∷ _) = k

served : Char → Maybe Asked → String
served 'r' (just (asked ps b)) = shown (size (Block.says b) ∷ [])
served 'n' (just (asked ps b)) = shown (tuples b ∷ [])
served 's' (just (asked ps b)) = shown (one-or-none (solve (Block.names b) (Block.says b)))
served 'f' (just (asked ps b)) = shown (the-verdict (decide b))
served 'u' (just (asked ps b)) = shown (the-walk (seek (Block.names b) (Block.says b)))
served 'c' (just (asked ps b)) = shown (bit-of (refutes b ps) ∷ [])
served 't' (just (asked ps b)) = shown (the-try (try (limit ps) b))
served _   _                   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = served e (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
