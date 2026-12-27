{-# OPTIONS --safe --cubical-compatible #-}

-- A row that has another end isn't a row that is settled: with a second unit all eight routes get longer, and no row has a result. With the third unit every changed row is settled, and both lists are the same.
-- expect: UnequalTerms
-- because: any-change 3 xyz 1 1 [] opposed ≡ settle 3 xyz 1 1 [] opposed
module CA26G.AnyChange where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA24L.Controls using (opposed)
open import CA26G.Controls

accepted : any-change 3 xyz 2 1 [] opposed ≡ settle 3 xyz 2 1 [] opposed
accepted = refl

refused : any-change 3 xyz 1 1 [] opposed ≡ settle 3 xyz 1 1 [] opposed
refused = refl
