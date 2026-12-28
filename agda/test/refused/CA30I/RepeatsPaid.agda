{-# OPTIONS --safe --cubical-compatible #-}

-- One draw for each position. A name that comes again in the block costs nothing.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA30I.RepeatsPaid where

open import Kics.Base
open import CA29C.Controls using (one ; two ; three)
open import CA30I.Controls
open import CA30I.Known

accepted : price (known []) (one , two , three , tt) ≡ 3
accepted = refl

refused : price (known []) (one , two , one , tt) ≡ 3
refused = refl
