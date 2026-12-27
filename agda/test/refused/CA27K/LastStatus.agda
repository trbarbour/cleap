{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K: the status that arrives last needn't be the newest. Both replies start after
-- three rows and bring none.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA27K.LastStatus where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA27K.Paid using (serve)
open import CA27K.Controls using (four; last-status)

accepted : last-status cut (serve four 3 5 ∷ serve four 3 6 ∷ []) ≡ exhausted
accepted = refl

wrong : last-status cut (serve four 3 6 ∷ serve four 3 5 ∷ []) ≡ exhausted
wrong = refl
