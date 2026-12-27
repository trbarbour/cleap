{-# OPTIONS --safe --cubical-compatible #-}

-- An empty pair makes the triple empty, but not another pair. The first block shares nothing with the second here, and one tuple with the third. If the first block is empty, both of its pairs may be skipped.
-- expect: UnequalTerms
-- because: 5 != 4 of type Nat
module CA29E.SkippedPair where

open import Kics.Base
open import CA28P.Three
open import CA29E.Controls

accepted : skipped-too-much none unlike x-true ≡ in-any none unlike x-true
accepted = refl

refused : skipped-too-much alike unlike x-true ≡ in-any alike unlike x-true
refused = refl
