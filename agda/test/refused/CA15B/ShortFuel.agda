{-# OPTIONS --safe --cubical-compatible #-}

-- One unit of fuel less than the bits that are open.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA15B.ShortFuel where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later
open import CA15B.Controls

accepted : status (search 2 [] (tree 2 key lazy-and)) ≡ exhausted
accepted = enough 2 key key-distinct 2 tt lazy-and

refused : status (search 1 [] (tree 2 key lazy-and)) ≡ exhausted
refused = enough 2 key key-distinct 1 tt lazy-and
