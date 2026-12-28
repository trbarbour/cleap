{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B: what was skipped is taken for ended, where it is cut.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA31B.RefusedIsEnded where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA30Q.Controls using (ended)
open import CA31B.Controls using (shorter)
open import CA31B.Desk using (settling-reply)

neighbour : settling-reply shorter ≡ outcome [] cut
neighbour = refl

claim : settling-reply shorter ≡ outcome [] exhausted
claim = refl
