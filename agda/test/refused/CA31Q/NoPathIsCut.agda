{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q: a hunt that found no path is taken for "cut", where the search ends.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA31Q.NoPathIsCut where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA31C.Controls using (opposite)
open import CA31Q.Desk using (joined-reply)

neighbour : (joined-reply 9 0 (opposite 2) ≡ outcome [] exhausted) × (joined-reply 9 0 (opposite 1) ≡ outcome [] cut)
neighbour = refl , refl

claim : joined-reply 9 0 (opposite 2) ≡ outcome [] cut
claim = refl
