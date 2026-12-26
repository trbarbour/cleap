{-# OPTIONS --safe --cubical-compatible #-}

-- x is requested twice. The first position gives it its bit, and the second must repeat it.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA23P.KeyLeftOpen where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA23P.Controls

accepted : never-closed 2 (y , x , tt) [] 0 ≡ (false , false , tt)
accepted = refl

refused : never-closed 2 (x , x , tt) [] 0 ≡ (false , false , tt)
refused = refl
