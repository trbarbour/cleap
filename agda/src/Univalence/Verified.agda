{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Step CA7, the interface that carries both: maps that run, and erased theorems
-- about them. In this mode every name of a full Cubical module may be used only
-- where it is erased, so the maps must come from the core.
module Univalence.Verified where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)

import Kics.Bag as K
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Univalence.Choice using (forward; backward)

record Verified (@0 c : Side K.≅ Code) : Set where
  constructor verified
  field
    convert         : Side → Code
    back            : Code → Side
    @0 is-transport : (s : Side) → transport (ua (asEquiv c)) s ≡ convert s
    @0 is-back      : (d : Code) → transport (sym (ua (asEquiv c))) d ≡ back d

straight-verified : Verified straight
straight-verified = verified straightTo straightFrom (forward straight) (backward straight)

-- The crossed map is just as well verified: it is transport along its own path.
-- That it is the wrong one is said by the branch law alone (`crossed-breaks`).
crossed-verified : Verified crossed
crossed-verified = verified crossedTo crossedFrom (forward crossed) (backward crossed)
