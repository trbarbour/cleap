{-# OPTIONS --safe --erased-cubical --erasure #-}
-- Control for issue 6990: the same answer through an explicit map, with an erased proof that it agrees with transport.
module Explicit where

open import Agda.Primitive.Cubical using (i0) renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
open import Agda.Builtin.Bool
import Univalence

swapped : Bool → Bool
swapped true  = false
swapped false = true

@0 agrees : (b : Bool) → Path (swapped b) (transp (λ i → Univalence.swap i) i0 b)
agrees true  _ = false
agrees false _ = true

record Answer : Set where
  field
    value : Bool
    @0 is : Path value false

answer : Answer
answer = record { value = swapped true ; is = λ _ → false }
