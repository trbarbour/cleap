{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11C, the part that runs: a persistent trie with compressed paths, and the
-- search that keeps its decisions in one. No proof is here.
module CA11C.Compressed where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Postponed using (postpone)
open import CA11B.Strict using (strictly)

-- An edge and the node at its end are one constructor. The label holds all bits up to
-- the node, so a key ends at a node, inside a label, or beyond both. Below a node the
-- next bit chooses the side, and isn't repeated in the label there.
data Trie (V : Set) : Set where
  leaf : Trie V
  node : ID → Maybe V → Trie V → Trie V → Trie V     -- label, value, below `false`, below `true`

-- How a label and a key meet. The remainders are the ends of the two words themselves:
-- nothing is copied.
data Meet : Set where
  same   : Meet                    -- they are equal
  beyond : Bool → ID → Meet        -- the label is a proper prefix: the key's next bit, and its rest
  inside : Bool → ID → Meet        -- the key is a proper prefix: the label's next bit, and its rest
  apart  : Bool → ID → ID → Meet   -- first disagreement: the LABEL's bit there, its rest, and the key's

meet : ID → ID → Meet              -- label, key
meet []          []          = same
meet []          (b ∷ i)     = beyond b i
meet (b ∷ w)     []          = inside b w
meet (false ∷ w) (false ∷ i) = meet w i
meet (true ∷ w)  (true ∷ i)  = meet w i
meet (false ∷ w) (true ∷ i)  = apart false w i
meet (true ∷ w)  (false ∷ i) = apart true w i

-- The bits before the first disagreement. Only a split there needs them, and it makes
-- the only copy of a label.
common : ID → ID → ID
common (false ∷ w) (false ∷ i) = false ∷ common w i
common (true ∷ w)  (true ∷ i)  = true ∷ common w i
common _           _           = []

at  : {V : Set} → Trie V → ID → Maybe V
atM : {V : Set} → Meet → Maybe V → Trie V → Trie V → Maybe V
at leaf           _ = nothing
at (node w m l r) i = atM (meet w i) m l r
atM same             m l r = m
atM (beyond false i) m l r = at l i
atM (beyond true i)  m l r = at r i
atM (inside _ _)     m l r = nothing
atM (apart _ _ _)    m l r = nothing

-- A node with one side, or with two that aren't leaves.
one-side : {V : Set} → ID → V → Bool → Trie V → Trie V
one-side i v false t = node i (just v) t leaf
one-side i v true  t = node i (just v) leaf t

fork : {V : Set} → ID → Bool → Trie V → Trie V → Trie V       -- `t` on the side of the bit, `u` on the other
fork w false t u = node w nothing t u
fork w true  t u = node w nothing u t

-- The key goes into an empty trie as it is. An exact prefix takes the key itself as the
-- upper label. What was below a key stays below it.
put  : {V : Set} → ID → V → Trie V → Trie V
putM : {V : Set} → Meet → ID → V → ID → Maybe V → Trie V → Trie V → Trie V
put i v leaf           = node i (just v) leaf leaf
put i v (node w m l r) = putM (meet w i) i v w m l r
putM same             i v w m l r = node w (just v) l r
putM (beyond false j) i v w m l r = node w m (put j v l) r
putM (beyond true j)  i v w m l r = node w m l (put j v r)
putM (inside b u)     i v w m l r = one-side i v b (node u m l r)
putM (apart b u j)    i v w m l r = fork (common w i) b (node u m l r) (node j (just v) leaf leaf)

------------------------------------------------------------------------
-- `Kics.Runtime.search` with these states: once with CA11B's `join`, which stays strict
-- whatever the runtime's does, and once with CA10C's, which waits.
-- Each side of a choice gets a trie made from the one of their parent.

searchFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
searchFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A
searchFrom n δ (ret v)        = outcome (v ∷ []) exhausted
searchFrom n δ (choice i l r) = searchFromC (at δ i) n δ i l r
searchFrom n δ fail           = outcome [] exhausted
searchFromC (just false) n       δ i l r = searchFrom n δ l
searchFromC (just true)  n       δ i l r = searchFrom n δ r
searchFromC nothing      zero    δ i l r = outcome [] cut
searchFromC nothing      (suc n) δ i l r =
  strictly (searchFrom n (put i false δ) l) (searchFrom n (put i true δ) r)

waitingFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
waitingFromC : {A : Set} → Maybe Bool → Nat → Trie Bool → ID → Tree A → Tree A → Outcome A
waitingFrom n δ (ret v)        = outcome (v ∷ []) exhausted
waitingFrom n δ (choice i l r) = waitingFromC (at δ i) n δ i l r
waitingFrom n δ fail           = outcome [] exhausted
waitingFromC (just false) n       δ i l r = waitingFrom n δ l
waitingFromC (just true)  n       δ i l r = waitingFrom n δ r
waitingFromC nothing      zero    δ i l r = outcome [] cut
waitingFromC nothing      (suc n) δ i l r =
  postpone (waitingFrom n (put i false δ) l) (waitingFrom n (put i true δ) r)

-- To be used where `search n []` is: CA11C.Agreement.same-outcome.
searchᶜ waitingᶜ : {A : Set} → Nat → Tree A → Outcome A
searchᶜ  n = searchFrom n leaf
waitingᶜ n = waitingFrom n leaf
