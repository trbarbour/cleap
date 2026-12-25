{-# OPTIONS --safe --cubical-compatible #-}

-- Occurrences of a value are not its rows.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA15B.OccurrencesAsRows where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later
open import CA15B.Controls

accepted : count 2 (passing 2 (is false) lazy-and) (none 2) ≡ sum (share 2 (is false)) (paths 2 2 (none 2) lazy-and)
accepted = refl

refused : count 2 (passing 2 (is false) lazy-and) (none 2) ≡ tally (is false) (answers (search 2 [] (tree 2 key lazy-and)))
refused = refl
