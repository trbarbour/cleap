{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, what a tree is made of, to count it. The limits are in `CA32H.Exact`.
module CA32H.Size where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA32H.Levels

-- `k` doubled `d` times
times : Nat → Nat → Nat
times zero    k = k
times (suc d) k = times d k + times d k

module _ {X : Set} where

  -- Levels with both halves, levels with one, and an entry for each block that is left at
  -- an end or at a level with both halves
  halvings passed entries : {d n r : Nat} → Halves X d n r → Nat
  halvings (end _)       = 0
  halvings (pass _ _ t)  = halvings t
  halvings (halve _ _ l h) = suc (halvings l + halvings h)
  passed (end _)       = 0
  passed (pass _ _ t)  = suc (passed t)
  passed (halve _ _ l h) = passed l + passed h
  entries (end xs)      = size xs
  entries (pass _ _ t)  = entries t
  entries (halve _ xs l h) = size xs + (entries l + entries h)

  -- For the whole tree
  measured : ({n r : Nat} → {d : Nat} → Halves X d n r → Nat) → (d n r : Nat) → Tree {X} d n r → Nat
  measured g d zero    r t = g t
  measured g d (suc n) r t = measured g d n (suc r) t
