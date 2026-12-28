{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32T: the text of row 1 isn't the text of the answer after one other. The request has `one` first, and
-- the plan draws `two` first. With the keys in the plan's order the same equation is accepted.
-- expect: UnequalTerms
-- because: !=
module CA32T.NumberIsNoPlace where

open import Kics.Base
open import CA32T.Controls

accepted : text-of-row two-first across 2 [] 1 ≡ number-as-place across 2 [] 1
accepted = refl

refused : text-of-row one-first across 2 [] 1 ≡ number-as-place across 2 [] 1
refused = refl
