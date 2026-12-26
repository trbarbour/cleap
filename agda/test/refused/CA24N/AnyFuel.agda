{-# OPTIONS --safe --cubical-compatible #-}

-- A record that was made with no fuel serves a success that has some.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA24N.AnyFuel where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Product using (pair)
open import CA24N.Reuse
open import CA24N.Controls

accepted : size (answers (fst (stored (its-keys five-six) less-fuel 2 dear-first five-six))) ≡ size (answers (search 2 [] (pair dear-first five-six)))
accepted = refl

refused : size (answers (fst (stored (its-keys five-six) always 2 dear-first five-six))) ≡ size (answers (search 2 [] (pair dear-first five-six)))
refused = refl
