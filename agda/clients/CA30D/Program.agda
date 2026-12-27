{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   s    the sums: of the single blocks, of all pairs, and of the triples of the plan
--   u    CA29D's upper limit, from the forest
--   l    CA29D's lower limit, from all pairs
--   c    the corrected lower limit, with the plan
--   p    the corrected lower limit, with the parts of the forest
--   e    the exact number, from all choices of blocks
-- the number of positions and the number of blocks. Then for each block its parent in the forest,
-- 0 for none and k for the k-th block before it, the parents that the block's own forest gives to
-- the blocks before it, the oldest first, how many names it has, the name at each position, how
-- many conditions it has, and each condition: 0 or 1 and a name for "is 0" or "is 1", 2 or 3 and
-- two names for "equal" or "different". Name 0 is the newest one.
module CA30D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family ; Forest ; module Sums) renaming (module Blocks to Pairs)
open import CA30D.Triples
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

record Request : Set where
  constructor request
  field
    positions blocks : Nat
    forest : Forest blocks
    plan   : Plan blocks
    family : Family (Block positions) blocks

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

  parent : (n : Nat) → List Nat → Maybe (Maybe (Var n) × List Nat)
  parent n ns = a-number ns then λ
    { zero    ns → just (nothing , ns)
    ; (suc k) ns → name n (k ∷ ns) then λ i ns → just (just i , ns) }

  a-forest : (n : Nat) → List Nat → Maybe (Forest n × List Nat)
  a-forest zero    ns = just (tt , ns)
  a-forest (suc n) ns = a-forest n ns then λ F ns → parent n ns then λ o ns → just ((F , o) , ns)

  a-family : (j n : Nat) → List Nat → Maybe (((Forest n × Plan n) × Family (Block j) n) × List Nat)
  a-family j zero    ns = just (((tt , tt) , tt) , ns)
  a-family j (suc n) ns = a-family j n ns then λ ((F , P) , as) ns → parent n ns then λ o ns → a-forest n ns then λ G ns → a-block j ns then λ a ns → just ((((F , o) , (P , G)) , (as , a)) , ns)

  finished : Request → List Nat → Maybe Request
  finished q []      = just q
  finished q (_ ∷ _) = nothing

  read : List Nat → Maybe Request
  read ns = a-number ns then λ j ns → a-number ns then λ n ns → a-family j n ns then λ ((F , P) , as) ns → finished (request j n F P as) ns

shown : List Nat → String
shown []       = "\n"
shown (n ∷ []) = primShowNat n & "\n"
shown (n ∷ ns) = primShowNat n & " " & shown ns

served : Char → Request → String
served 's' (request j n F P as) = shown (Pairs.singles as ∷ Pairs.pairs as ∷ Blocks.triples P as ∷ [])
served 'u' (request j n F P as) = shown (Pairs.at-most F as ∷ [])
served 'l' (request j n F P as) = shown (Pairs.at-least as ∷ [])
served 'c' (request j n F P as) = shown (Blocks.corrected P as ∷ [])
served 'p' (request j n F P as) = shown (Blocks.corrected (prefixes F) as ∷ [])
served 'e' (request j n F P as) = shown (Pairs.exactly as ∷ [])
served _   _                    = "not a request\n"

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
