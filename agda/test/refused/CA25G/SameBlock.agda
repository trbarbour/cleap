{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G: the same block at two places is priced at each of them.
-- expect: UnequalTerms
-- because: 3 != 1
module CA25G.SameBlock where

open import Kics.Base
open import CA13D.General using (size)
open import CA24I.Session using (the-status)
open import CA25G.Right using (occurs ; priced-by)
open import CA25G.Controls using (three-places)

accepted : occurs 0 (priced-by 2 [] three-places (the-status ∷ [])) ≡ 1
accepted = refl

wrong : size (priced-by 2 [] three-places (the-status ∷ [])) ≡ 1
wrong = refl
