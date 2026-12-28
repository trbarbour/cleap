{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A: evidence about the draws where the offer has no package. Its type is trivial.
-- expect: UnequalTerms
-- because: !=< ⊤
module CA31A.ChargeArgument where

open import Kics.Base
open import Search.Programs using (numᴸ)
open import CA19F.Certified
open import CA31A.Charge
open import CA31A.Stock

accepted : (t b c q : Nat) → Chain-offer charged-offer start (numbers t b c , numᴸ q)
accepted t b c q = tt

refused : (t b c q : Nat) → Chain-offer charged-offer start (numbers t b c , numᴸ q)
refused t b c q = an-upTo _ b refl , an-upTo _ c refl , tt
