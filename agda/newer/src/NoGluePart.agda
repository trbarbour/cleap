{-# OPTIONS --safe --cubical=no-glue #-}

module NoGluePart where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (primTransp; i0)

along : {A B : Set} → A ≡ B → A → B
along p a = primTransp (λ i → p i) i0 a
