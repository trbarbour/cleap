{-# OPTIONS --safe --cubical-compatible #-}

-- Finding the representatives isn't cheaper for every row. With all keys different each pair is compared, as in CA19B.
-- expect: UnequalTerms
-- because: 15 != 5 of type Nat
module CA26E.ComparisonsSaved where

open import Kics.Base
open import CA26E.Controls
open import CA26E.Linked

accepted : compared 6 [] one-key ≡ 5
accepted = refl

refused : compared 6 [] different-keys ≡ 5
refused = refl
