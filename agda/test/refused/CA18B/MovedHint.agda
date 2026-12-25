{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B: a hint that was read off for one branch doesn't hold of its sibling. In its
-- place the search has every answer. Above the choice it loses two.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA18B.MovedHint where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA18B.Hints
open import CA18B.Controls

accepted : found (begin 6 (key ks) 99 6 in-place) ≡ answers (search 6 [] (erase in-place))
accepted = refl

wrong : found (begin 6 (key ks) 99 6 moved) ≡ answers (search 6 [] (erase moved))
wrong = refl
