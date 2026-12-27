{-# OPTIONS --safe --cubical-compatible #-}

-- A run ends with a record that is still alive, and its places are called kept.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA27M.NeverReleased where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Account
open import CA27M.Controls
open import CA27M.Live hiding (refused)

accepted : Kept {⊥} 0 5 (yield (made 3) (yield (released 3) (done exhausted)))
accepted = 2 , refl , 0 , refl , refl

refused : Kept {⊥} 0 5 (yield (made 3) (done exhausted))
refused = 2 , refl , refl
