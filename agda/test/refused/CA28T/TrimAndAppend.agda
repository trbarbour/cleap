{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T: the rule of CA27K, which passes over the rows that are here and appends the
-- others, isn't right for answers that come in the middle.
-- expect: UnequalTerms
-- because: 0 != 2
module CA28T.TrimAndAppend where

open import Kics.Base
open import Kics.Runtime using (cut; answers)
open import CA23N.Query using (result)
open import CA27K.Accept

accepted : handed (heard (λ _ _ → true) trimming 0 nothing-yet (message 0 0 6 (answers (result 3 4 4 6)) cut ∷ message 0 0 7 (answers (result 3 4 4 7)) cut ∷ [])) ≡ answers (result 3 4 4 7)
accepted = refl
