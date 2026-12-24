{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10D, the part that runs: a persistent binary trie whose keys are lists of
-- bits, and the search that keeps its decisions in one. No proof is here.
module CA10D.Trie where

open import Kics.Base
open import Kics.Runtime

-- The value of a key is at the node that its bits lead to, so the empty key has the
-- root, and a key that begins another one has a node above it.
data Trie (V : Set) : Set where
  leaf : Trie V
  node : Maybe V → Trie V → Trie V → Trie V     -- value, below `false`, below `true`

at : {V : Set} → Trie V → List Bool → Maybe V
at leaf         _           = nothing
at (node m l r) []          = m
at (node m l r) (false ∷ i) = at l i
at (node m l r) (true ∷ i)  = at r i

-- Copies the nodes on the way to the key and shares all others. What was below the
-- key stays below it.
put : {V : Set} → List Bool → V → Trie V → Trie V
put []          v leaf         = node (just v) leaf leaf
put []          v (node _ l r) = node (just v) l r
put (false ∷ i) v leaf         = node nothing (put i v leaf) leaf
put (false ∷ i) v (node m l r) = node m (put i v l) r
put (true ∷ i)  v leaf         = node nothing leaf (put i v leaf)
put (true ∷ i)  v (node m l r) = node m l (put i v r)

------------------------------------------------------------------------
-- `Kics.Runtime.search`, with the decisions in a trie. Both sides of a choice get
-- a trie made from the one of their parent.

searchFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
searchFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A
searchFrom n δ (ret v)        = outcome (v ∷ []) exhausted
searchFrom n δ (choice i l r) = searchFromC (at δ i) n δ i l r
searchFrom n δ fail           = outcome [] exhausted
searchFromC (just false) n       δ i l r = searchFrom n δ l
searchFromC (just true)  n       δ i l r = searchFrom n δ r
searchFromC nothing      zero    δ i l r = outcome [] cut
searchFromC nothing      (suc n) δ i l r =
  join (searchFrom n (put i false δ) l) (searchFrom n (put i true δ) r)

-- To be used where `search n []` is: CA10D.Agreement.same-outcome.
searchᵗ : {A : Set} → Nat → Tree A → Outcome A
searchᵗ n = searchFrom n leaf
