{-# OPTIONS --safe --cubical-compatible #-}

-- The status of what is left as the status of the whole request. A block that was cut may lie before the place.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA31I.WholeStatus where

open import Kics.Base
open import Kics.Runtime using (mapMaybe ; exhausted ; cut)
open import CA29C.Controls using (three-blocks)
open import CA31I.Controls
open import CA31I.Exact
open import CA31I.Place
open import CA30I.Reader using (ends)

accepted : mapMaybe (still 6) (state-at 6 [] three-blocks 1) ≡ just (ends 6 [] three-blocks)
accepted = refl

refused : mapMaybe (still 6) (state-at 6 [] three-blocks 2) ≡ just (ends 6 [] three-blocks)
refused = refl
