{-# OPTIONS --safe --cubical-compatible #-}

-- The same without the types. The price is right by chance, but the row isn't.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30I.StaleRows where

open import Kics.Base
open import CA29C.Controls using (one)
open import CA30I.Controls
open import CA30I.Known

accepted : price (known ((one , false) ∷ [])) (one , tt) ≡ price (known ((one , true) ∷ [])) (one , tt)
accepted = refl

refused : rows-by (known ((one , false) ∷ [])) ≡ rows-by (known ((one , true) ∷ []))
refused = refl
