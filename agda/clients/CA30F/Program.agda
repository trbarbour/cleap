{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   u    CA28P's seven numbers and the union, all seven solved
--   v    the same numbers, with the empty ones skipped (CA29E)
--   n    the same numbers, with those skipped as well that follow from containment
--   w    how many are solved then
--   x    wrong on purpose: two blocks of the same size are taken for the same
--   t    only the triple, solved at once
--   c    only the triple, but containment of the first block in the second is looked for first
-- the number of positions, and then for each block how many names it has, the name at each
-- position, how many conditions it has, and each condition: 0 or 1 and a name for "is 0" or
-- "is 1", 2 or 3 and two names for "equal" or "different". Name 0 is the newest one.
module CA30F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block ; tuples)
open import CA28P.Three using (Numbers ; numbers-of ; any-of ; triple)
open import CA29E.Short using (short)
open import CA30F.Controls using (by-size)
open import CA30F.Plan using (nested ; solves ; triple-by-pairs)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    positions : Nat
    a b c     : Block positions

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

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-block j ns then λ a ns → a-block j ns then λ b ns → a-block j ns then λ c ns → finished (request j a b c) ns

shown : List Nat → String
shown []       = "\n"
shown (n ∷ []) = primShowNat n & "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

all-numbers : Numbers → String
all-numbers n = shown (first n ∷ second n ∷ third n ∷ first-second n ∷ first-third n ∷ second-third n ∷ all-three n ∷ any-of n ∷ [])
  where open Numbers

served : Char → Request → String
served 'u' (request j a b c) = all-numbers (numbers-of a b c)
served 'v' (request j a b c) = all-numbers (short a b c)
served 'n' (request j a b c) = all-numbers (nested a b c)
served 'w' (request j a b c) = shown (solves (nested a b c) ∷ [])
served 'x' (request j a b c) = shown (by-size a b c ∷ [])
served 't' (request j a b c) = shown (tuples (triple a b c) ∷ [])
served 'c' (request j a b c) = shown (triple-by-pairs a b c ∷ [])
served _   _                 = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) with numbers (suc (length cs)) cs
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
... | nothing = "not a request\n"
... | just ns with read ns
...   | nothing = "not a request\n"
...   | just q  = served e q

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
