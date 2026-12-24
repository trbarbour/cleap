{-# OPTIONS --safe --erased-cubical --erasure --guardedness #-}

-- Transport may run in this mode, along a path without Glue. Along a path made by
-- univalence it may not.
-- expect: DefinitionIsErased
-- because: ua is declared erased
module RuntimeTransport where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)
open import Cubical.Foundations.Univalence using (ua)
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)

along : {A B : Set} → A ≡ B → A → B
along p a = primTransp (λ i → p i) i0 a

still : Side → Side
still = along (λ _ → Side)

moved : Side → Code
moved = along (ua (asEquiv straight))
