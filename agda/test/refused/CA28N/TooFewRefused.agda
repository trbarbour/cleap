{-# OPTIONS --safe --cubical-compatible #-}

-- One pair is refused before the accepted one, so it isn't true that none is.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA28N.TooFewRefused where

open import Kics.Base
open import CA20L.Product using (pair)
open import CA23R.Routes using (over ; flat)
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First
open import CA28N.Controls
open import CA28N.Later

accepted : Few (looking (testing only-one)) 1 (flat (over spots 3 [] (pair zero-one five)))
accepted = inr refl

refused : Few (looking (testing only-one)) 0 (flat (over spots 3 [] (pair zero-one five)))
refused = refl
