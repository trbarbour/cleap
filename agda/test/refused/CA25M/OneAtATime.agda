{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M: one more unit of fuel can admit two answers of the same price.
-- expect: UnequalTerms
-- because: 1 != 2
module CA25M.OneAtATime where

open import Kics.Base
open import CA13D.General using (size)
open import CA25M.Right using (news)

accepted : size (news 0 4 4 2 2 3) ≡ 1
accepted = refl

wrong : size (news 0 4 4 2 4 5) ≡ 1
wrong = refl
