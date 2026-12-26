{-# OPTIONS --safe --cubical-compatible #-}

-- The request names y before x, and the index holds x before y. The order is the request's.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA23P.IndexOrder where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA23P.Controls

accepted : by-index-order 2 (x , y , tt) [] 1 ≡ (false , true , tt)
accepted = refl

refused : by-index-order 2 (y , x , tt) [] 1 ≡ (false , true , tt)
refused = refl
