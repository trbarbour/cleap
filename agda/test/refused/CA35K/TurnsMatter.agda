{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: whose turn comes first matters for how many are paid, though nothing is paid twice.
-- expect: UnequalTerms
-- because: 41 != 43 of type Nat
module CA35K.TurnsMatter where

open import Kics.Base
open import CA34H.Cliques using (four)
open import CA35K.Controls

accepted : Seen.back (P.after-turns (P.all-of (four p₀ p₃ p₅ p₁ ∷ []) ∷ P.first 15 ∷ P.second 9 ∷ P.first 40 ∷ [])) ≡ 43
accepted = refl

refused : Seen.back (P.after-turns (P.all-of (four p₀ p₃ p₅ p₁ ∷ []) ∷ P.second 9 ∷ P.first 55 ∷ [])) ≡ 43
refused = refl
