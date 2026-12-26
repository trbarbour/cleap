{-# OPTIONS --safe --cubical-compatible #-}

-- At fuel 2 two assignments are halted. They have not failed: one of them succeeds later.
-- expect: UnequalTerms
-- because: 4 != 6 of type Nat
module CA21E.HaltedAsLost where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; mixed)
open import CA21E.Fates

accepted : count 3 xyz 2 [] (tree mixed) ≡ fates 2 4 2
accepted = refl

refused : count 3 xyz 2 [] (tree mixed) ≡ fates 2 6 0
refused = refl
