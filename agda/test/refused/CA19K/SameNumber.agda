{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K: an older quota is not a number of microsteps. Three transitions reach the
-- first answer, and three microsteps don't.
-- expect: UnequalTerms
-- because: [] != 1 ∷ []
module CA19K.SameNumber where

open import Kics.Base
open import CA17B.Controls using (constant)
open import CA18F.Machine using (latest; now′)
import CA17D.Machine as C
open import CA18F.Machine using (ask)
open import CA18F.Atomic using (liftˢ)
open import CA19K.Controls using (pair)

accepted : latest (now′ (ask constant 2 4 (liftˢ pair))) ≡ C.latest (C.now′ (C.ask constant 2 3 pair))
accepted = refl

wrong : latest (now′ (ask constant 2 3 (liftˢ pair))) ≡ C.latest (C.now′ (C.ask constant 2 3 pair))
wrong = refl
