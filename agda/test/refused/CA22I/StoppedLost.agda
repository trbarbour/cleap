{-# OPTIONS --safe --cubical-compatible #-}

-- At fuel 2 two rows wait. The upper number counts them, so it isn't the number of rows that have won.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA22I.StoppedLost where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (xyz ; mixed)
open import CA22I.Bounds

accepted : snd (interval 3 xyz 3 [] (tree mixed)) ≡ fst (interval 3 xyz 3 [] (tree mixed))
accepted = refl

refused : snd (interval 3 xyz 2 [] (tree mixed)) ≡ fst (interval 3 xyz 2 [] (tree mixed))
refused = refl
