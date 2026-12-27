{-# OPTIONS --safe --cubical-compatible #-}

-- A path may not drop a power of two for every key on its route, but only for requested ones: here the tree draws y, the request has only x, and the rows are miscounted. If y is requested too, both ways agree.
-- expect: UnequalTerms
-- because: by-draws 1 (x , tt) 1 [] (2 ∷ 1 ∷ []) second-first 0
module CA28H.EachDraw where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA24L.Controls using (second-first)
open import CA28H.Factors
open import CA28H.Controls

accepted : by-draws 2 (x , y , tt) 1 [] (4 ∷ 2 ∷ 1 ∷ []) second-first 1 ≡ chosen indexed scanned 2 (x , y , tt) 1 [] second-first 1
accepted = refl

refused : by-draws 1 (x , tt) 1 [] (2 ∷ 1 ∷ []) second-first 0 ≡ chosen indexed scanned 1 (x , tt) 1 [] second-first 0
refused = refl
