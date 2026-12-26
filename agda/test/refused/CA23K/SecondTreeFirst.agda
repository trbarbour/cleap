{-# OPTIONS --safe --cubical-compatible #-}

-- The first tree uses up the looks. The second one would have shown the common key at once.
-- expect: UnequalTerms
-- because: no-looks 1000 != common (key false 0) 46 999 of type Finding
module CA23K.SecondTreeFirst where

open import Kics.Base
open import Kics.Runtime
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA23K.Bounded
open import CA23K.Controls using (one ; two)
open import CA23K.Inspect
open import CA23K.Shapes

accepted : inspect 50 1000 (choice (key false 0) (ret 0) (ret 1)) (choice (key false 0) (ret 0) (ret 1)) ≡ common (key false 0) 46 999
accepted = refl

refused : inspect 50 1000 (choice (key false 0) (wide 200) (ret 1)) (choice (key false 0) (ret 0) (ret 1)) ≡ common (key false 0) 46 999
refused = refl
