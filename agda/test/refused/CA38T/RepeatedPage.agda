{-# OPTIONS --safe --cubical-compatible #-}

-- The page with 0,1 came two times, so its number didn't grow. Once, it is accepted
-- (`CA38T.Controls.in-old`).
-- expect: UnequalTerms
-- because: stops-at (too-small 20 20) !=
module CA38T.RepeatedPage where

open import Kics.Base
open import CA38T.Controls using (of-1-4-1; page)
open import CA38T.Recover

accepted : of-1-4-1 "0,1 | 20 cut\n0,1 | 20 cut\n" ≡ goes-on (page ((0 , 1) ∷ []) 20 ∷ page ((0 , 1) ∷ []) 20 ∷ []) [] 20
accepted = refl
