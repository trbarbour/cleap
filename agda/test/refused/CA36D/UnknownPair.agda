{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D: a pair that isn't solved keeps its two members in one region, though in truth they share nothing.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA36D.UnknownPair where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA36D.Controls

accepted : size (Seen.each-one (W.after 0 (2 ∷ []))) ≡ 2
accepted = refl

refused : size (Seen.each-one (W.after 0 (1 ∷ []))) ≡ 2
refused = refl
