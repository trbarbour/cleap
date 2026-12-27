{-# OPTIONS --safe --cubical-compatible #-}

-- With two units of fuel no two successes lie below one shared draw, and one record is said to
-- serve both.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA26M.TwoUnitsAreEnough where

open import Kics.Base
open import CA21N.Programs using (capturedᴸ)
open import CA26M.Controls

accepted : counts 2 [] (at capturedᴸ 2) ≡ (2 , 2)
accepted = refl

refused : counts 2 [] (at capturedᴸ 2) ≡ (1 , 2)
refused = refl
