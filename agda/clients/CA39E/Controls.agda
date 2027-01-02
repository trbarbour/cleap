{-# OPTIONS --safe --cubical-compatible #-}

module CA39E.Controls where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA36D.Regions using (as-family)
open import CA37R.Parts using (blocks-of)
open import CA38H.Controls using (with-view ; plenty ; shown ; no-triple ; one-apart)
open import CA38H.View
open import CA39E.Local

reversed : List (Var 3)
reversed = inr (inr (inl tt)) ∷ inr (inl tt) ∷ inl tt ∷ []

third : with-view (Restrict.local-view (as-family reversed) (add (three 0 1 2) blank))
          (blocks-of no-triple reversed) plenty ≡ shown 6 6 3 1 0
third = refl

-- Two positions in a four-block family. The old positions 0 and 1
-- become 1 and 0 locally. A certificate for 0 and 2 cannot be used.
part : List (Var 4)
part = inr (inr (inr (inl tt))) ∷ inr (inr (inl tt)) ∷ []

solve = λ (v : View 4) → with-view (Restrict.local-view (as-family part) v) (blocks-of one-apart part) plenty

known : solve (add (two 0 1) blank) ≡ shown 8 8 0 1 0
known = refl

unknown : solve blank ≡ shown 8 8 1 0 1
unknown = refl

outside : solve (add (two 0 2) blank) ≡ shown 8 8 1 0 1
outside = refl
