{-# OPTIONS --safe --cubical-compatible #-}

-- An entry of a record that is given up is said to cost nothing.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA26N.AbandonedIsFree where

open import Kics.Base
open import Kics.Runtime
open import CA26N.Controls
open import CA26N.Scoped

accepted : priced-pairs 1 3 [] one-two five-six ≡ (four , 1)
accepted = refl

refused : priced-pairs 1 3 [] one-two five-six ≡ (four , 0)
refused = refl
