{-# OPTIONS --safe --cubical-compatible #-}

-- Lists that grow in values and in number don't give the premise: the reader must agree. (Controls.switching-loses
-- shows that no other map does here.)
-- expect: UnequalTerms
-- because: read switching 1 (inl x) ≡ read switching 0 (inl x)
module CA10E.SwitchedOccurrence where

open import Kics.Base
open import CA10E.Budgets
open import CA10E.Controls using (switching; stuck)

accepted : Keeps stuck 0 1 (λ x → x)
accepted (inl _) = refl

refused : Keeps switching 0 1 (λ x → x)
refused (inl _) = refl
