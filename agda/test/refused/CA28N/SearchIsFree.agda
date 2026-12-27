{-# OPTIONS --safe --cubical-compatible #-}

-- Behind 40 failures there are 43 nodes before the first test. The test alone is one.
-- expect: UnequalTerms
-- because: 44 != 1 of type Nat
module CA28N.SearchIsFree where

open import Kics.Base
open import CA23R.Routes using (no-check)
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First
open import CA28N.Controls
open import CA28N.Latency
open import CA28N.Later

accepted : cost (call (testing all-pairs) no-check 1 [] (past 40) five) ≡ 44
accepted = refl

refused : cost (call (testing all-pairs) no-check 1 [] (past 40) five) ≡ 1
refused = refl
