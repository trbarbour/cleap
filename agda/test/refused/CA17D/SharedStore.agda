{-# OPTIONS --safe --cubical-compatible #-}

-- One store for all choices that wait: the left side reads what the right side decided.
-- expect: UnequalTerms
-- because: 1 != 0
module CA17D.SharedStore where

open import Kics.Base
open import CA17D.Controls

accepted : with-fault (λ σ → σ) late ≡ 0 ∷ 3 ∷ 4 ∷ []
accepted = refl

refused : with-fault one-store late ≡ 0 ∷ 3 ∷ 4 ∷ []
refused = refl
