{-# OPTIONS --safe --cubical-compatible #-}

-- The places are given back with each reference: nothing is charged, though a session still has three places. They come back with the last one only.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA31K.GivenBackEarly where

open import Kics.Base
open import CA31K.Controls using (shared-by-two ; each-gives-back)
open import CA31K.Table

accepted : Table.total (less (just 0) shared-by-two) ≡ 3
accepted = refl

refused : Table.total (each-gives-back shared-by-two) ≡ 3
refused = refl
