{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31A: the evidence in the wrong order. The first `bind` draws from b.
-- expect: UnequalTerms
-- because: b != c of type Nat
module CA31A.SwappedDraws where

open import Kics.Base
open import CA19F.Certified
open import CA31A.Stock

accepted : (t b c : Nat) → Chain-offer joined-offer start (numbers t b c)
accepted t b c = an-upTo _ b refl , an-upTo _ c refl , tt

refused : (t b c : Nat) → Chain-offer joined-offer start (numbers t b c)
refused t b c = an-upTo _ c refl , an-upTo _ b refl , tt
