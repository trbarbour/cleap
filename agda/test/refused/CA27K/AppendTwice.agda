{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K: a client that appends every reply has a row twice if the reply is repeated.
-- expect: UnequalTerms
-- because: 2 != 1
module CA27K.AppendTwice where

open import Kics.Base
open import CA13D.General using (size)
open import CA27K.Paid using (serve)
open import CA27K.Controls using (four; append-all)

accepted : size (append-all (serve four 0 3 ∷ [])) ≡ 1
accepted = refl

wrong : size (append-all (serve four 0 3 ∷ serve four 0 3 ∷ [])) ≡ 1
wrong = refl
