{-# OPTIONS --safe --cubical-compatible #-}

-- Two successes stand for eight completions.
-- expect: UnequalTerms
-- because: 2 != 8 of type Nat
module CA18C.CompletionsAsDerivations where

open import Kics.Base
open import Kics.Bag using (each)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole
open import CA18C.Controls

accepted : derivations before ≡ 2
accepted = refl

refused : derivations before ≡ length (each before (tagged-rows 3 1))
refused = refl
