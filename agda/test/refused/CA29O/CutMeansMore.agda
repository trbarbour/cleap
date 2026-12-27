{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O: the search is cut, and all three answers are on the page. So `cut` doesn't say
-- that a further row is there under this fuel.
-- expect: UnequalTerms
-- because: just wrong-more != nothing
module CA29O.CutMeansMore where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page

accepted : verdict (asks 0 4 4 2 5 0 3) (page (asks 0 4 4 2 5 0 3) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut) ≡ nothing
accepted = refl

wrong : verdict (asks 0 4 4 2 5 0 3) (page (asks 0 4 4 2 5 0 3) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 true cut) ≡ nothing
wrong = refl
