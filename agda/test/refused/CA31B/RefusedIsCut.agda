{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B: a refused path is taken for "cut", where the search ends.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA31B.RefusedIsCut where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA30Q.Controls using (ended)
open import CA31B.Controls using (shorter)
open import CA31B.Desk using (settling-reply)

neighbour : settling-reply ended ≡ outcome [] exhausted
neighbour = refl

claim : settling-reply ended ≡ outcome [] cut
claim = refl
