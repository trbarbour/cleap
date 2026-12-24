{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Erased evidence can't decide what runs. The same choice from a run-time route is
-- accepted, and is what the clients do.
-- expect: VariableIsErased
-- because: r is declared erased
module ErasedChoosesRoute where

open import Interface.Choice
open import Reading

choose : Route → Side → Code
choose by-straight = straightTo
choose by-crossed  = crossedTo

chosen-by-evidence : @0 Route → Side → Code
chosen-by-evidence r = choose r
