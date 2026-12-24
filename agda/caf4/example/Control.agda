{-# OPTIONS --safe --erased-cubical --erasure #-}

-- Control: the same claim for a program that uses an explicit map. No match on a box.

module Control where

open import Agda.Primitive.Cubical using (i0) renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Bool

open import Swap using (False; not; swap)

-- The explicit map agrees with transport along the path.
@0 agrees : ∀ b → Path (not b) (transp (λ i → swap i) i0 b)
agrees true  _ = false
agrees false _ = true

answer : False
answer = record { value = not true ; proof = agrees true }
