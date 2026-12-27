{-# OPTIONS --safe --cubical-compatible #-}

-- The key y of the split isn't in the second request. The one winner is counted on both sides.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA25E.SplitUnrequested where

open import Kics.Base
open import CA19B.Plan using (split)
open import CA20C.Controls using (x ; y)
open import CA23F.Interval using (least)
open import CA25E.Prefixes
open import CA25E.Controls

accepted : least (interval 2 xy 1 [] (split y wants wants)) ≡ last 2 xy [] (split y wants wants)
accepted = refl

refused : least (interval 1 (x , tt) 1 [] (split y wants wants)) ≡ last 1 (x , tt) [] (split y wants wants)
refused = refl
