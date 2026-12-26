{-# OPTIONS --safe --cubical-compatible #-}

-- A split that fuel stopped isn't looked into, though both of its blocks are free.
-- expect: UnequalTerms
-- because: 0 != 8 of type Nat
module CA24J.SplitLookedInto where

open import Kics.Base
open import CA14C.Program using (bit ; _≐_)
open import CA20C.Controls using (x ; y)
open import CA24J.Count
open import CA24J.Controls

accepted : least (at 1 [] both-free) ≡ 8
accepted = refl

refused : least (at 0 [] both-free) ≡ 8
refused = refl
