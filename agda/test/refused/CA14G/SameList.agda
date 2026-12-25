{-# OPTIONS --safe --cubical-compatible #-}

-- Two rounds don't give the depth-first list: the cheap answer on the right comes first.
-- expect: UnequalTerms
-- because: 2 != 1
module CA14G.SameList where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Controls using (deep)
open import CA14G.Bands

accepted : answers (search 1 [] deep) ++ band 1 1 [] deep ≡ 2 ∷ 1 ∷ []
accepted = refl

refused : answers (search 1 [] deep) ++ band 1 1 [] deep ≡ answers (search 3 [] deep)
refused = refl
