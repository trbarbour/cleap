{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: the same three planes in another order aren't paid again: the second group brings three new triples, not four.
-- expect: UnequalTerms
-- because: 7 != 8 of type Nat
module CA35K.AgainInOtherOrder where

open import Kics.Base
open import CA34H.Cliques using (four)
open import CA35K.Controls

accepted : Seen.queued (P.after-turns (P.all-of (four p₀ p₃ p₅ p₂ ∷ four p₄ p₅ p₃ p₀ ∷ []) ∷ P.second 9 ∷ [])) ≡ 7
accepted = refl

refused : Seen.queued (P.after-turns (P.all-of (four p₀ p₃ p₅ p₂ ∷ four p₄ p₅ p₃ p₀ ∷ []) ∷ P.second 9 ∷ [])) ≡ 8
refused = refl
