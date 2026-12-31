{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L: an older ledger with two counts for one triple is not imported.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA36L.TwoCounts where

open import Kics.Base
open import CA36L.Controls
open import CA36L.Import using (import-ledger)

accepted : how-many (shown (import-ledger (with-these ((2 , (b₀ , b₃ , b₂) ∷ []) ∷ (2 , (b₂ , b₀ , b₃) ∷ []) ∷ [])) 0 0)) ≡ 1
accepted = refl

refused : how-many (shown (import-ledger (with-these ((2 , (b₀ , b₃ , b₂) ∷ []) ∷ (1 , (b₂ , b₀ , b₃) ∷ []) ∷ [])) 0 0)) ≡ 1
refused = refl
