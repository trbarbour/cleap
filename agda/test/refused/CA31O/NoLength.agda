{-# OPTIONS --safe --cubical-compatible #-}

-- Pages of length 0, offered as if a million of them came to the last row.
-- expect: UnequalTerms
-- because: standing-still (so-far (want 5 0 0) 0 true cut) !=
module CA31O.NoLength where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA31O.Sequence
open import CA31O.Controls

last-word : Fetching → Fetching
last-word (_ then f) = last-word f
last-word f          = f

accepted : last-word (to-end 1000000 1) ≡ no-more-rows (at 5 0 3 3 false cut)
accepted = refl

refused′ : last-word (to-end 1000000 0) ≡ no-more-rows (at 5 0 3 3 false cut)
refused′ = refl
