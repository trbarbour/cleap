{-# OPTIONS --safe --cubical #-}
-- What the probes share, from Agda's own builtin modules. No library.
module Prelude where

open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming (primIMin to infixr 20 _∧_; primIMax to infixr 20 _∨_; primINeg to infix 30 ~_; primHComp to hcomp; primTransp to transp)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Unit public

data Empty : Set where

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

not : Bool → Bool
not true  = false
not false = true

transport : {A B : Set} → A ≡ B → A → B
transport p = transp (λ i → p i) i0
