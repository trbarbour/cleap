{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, what the published codes mean, written a second time and for every row. If somebody
-- changes how a layout is written, or gives its code to another one, this module isn't accepted.
-- CA36I.Program imports it, so then there is no program either. A new layout gets a new code
-- and a new line here. No line is ever changed.
--
-- The digits are pinned by examples only (`digits-too`). That they can be read back is proved.
module CA36I.Frozen where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA36I.Layouts
open import CA36I.Envelope using (seal)
open Symbol

private
  -- `Means code l f`: the texts of layout l begin with 0.1. and this code, and f writes its rows.
  Means : List Symbol → Layout → (Nat → Nat → List Sign) → Set
  Means code l f = ((text : List Symbol) → seal l text ≡ d0 ∷ end ∷ d1 ∷ end ∷ (code ++ end ∷ text))
                 × ((a c : Nat) → row-as l (a , c) ≡ f a c)

code-85 : Means (d8 ∷ d5 ∷ []) (sum-first in-notation bare) λ a c → numeral a ++ comma ∷ numeral c
code-85 = (λ _ → refl) , λ _ _ → refl

code-183 : Means (d1 ∷ d8 ∷ d3 ∷ []) (z-first in-notation bare) λ a c → numeral c ++ comma ∷ numeral a
code-183 = (λ _ → refl) , λ _ _ → refl

code-261 : Means (d2 ∷ d6 ∷ d1 ∷ []) (sum-first in-notation named) λ a c → x ∷ plus ∷ y ∷ equals ∷ (numeral a ++ comma ∷ z ∷ equals ∷ numeral c)
code-261 = (λ _ → refl) , λ _ _ → refl

code-418 : Means (d4 ∷ d1 ∷ d8 ∷ []) (z-first in-notation named) λ a c → z ∷ equals ∷ (numeral c ++ comma ∷ x ∷ plus ∷ y ∷ equals ∷ numeral a)
code-418 = (λ _ → refl) , λ _ _ → refl

digits-too : letters (shown (sum-first in-notation bare) ((4 , 0) ∷ (1234567890 , 10) ∷ []))
  ≡ '4' ∷ ',' ∷ '0' ∷ ' ' ∷ '1' ∷ '2' ∷ '3' ∷ '4' ∷ '5' ∷ '6' ∷ '7' ∷ '8' ∷ '9' ∷ '0' ∷ ',' ∷ '1' ∷ '0' ∷ ' ' ∷ []
digits-too = refl
