{-# OPTIONS --safe --cubical-compatible #-}

-- The first pair is refused, and its test was a node of work too. So there are seven, not six.
-- expect: UnequalTerms
-- because: 7 != 6 of type Nat
module CA28N.RefusedIsFree where

open import Kics.Base
open import CA23R.Routes using (no-check)
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First
open import CA28N.Controls
open import CA28N.Later

accepted : cost (call (testing only-one) no-check 3 [] zero-one five) ≡ 7
accepted = refl

refused : cost (call (testing only-one) no-check 3 [] zero-one five) ≡ 6
refused = refl
