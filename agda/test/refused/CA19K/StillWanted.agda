{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K: `harmless` needs its condition. After four microsteps with two answers
-- wanted, one is still wanted, and the search is not at its end.
-- expect: UnequalTerms
-- because: 1 != 0
module CA19K.StillWanted where

open import Kics.Base
open import CA17B.Controls using (constant)
open import CA18F.Machine using (ask)
open import CA18F.Atomic using (liftˢ)
open import CA19K.Controls using (pair)
open import CA19K.More using (harmless)

accepted : ask constant 1 6 (liftˢ pair) ≡ ask constant 1 4 (liftˢ pair)
accepted = harmless constant 1 4 2 (liftˢ pair) (inl refl)

wrong : ask constant 2 6 (liftˢ pair) ≡ ask constant 2 4 (liftˢ pair)
wrong = harmless constant 2 4 2 (liftˢ pair) (inl refl)
