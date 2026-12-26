{-# OPTIONS --safe --cubical-compatible #-}

-- The request names x twice. A row with two different bits for it is no completion, so it has no rank.
-- expect: UnequalTerms
-- because: ranked 2 (x , x , tt) 1 [] (tree again) (false , true , tt) ≡ just 0
module CA21G.TwoBitsOneKey where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Controls using (x ; again)
open import CA21G.Position

accepted : ranked 2 (x , x , tt) 1 [] (tree again) (false , false , tt) ≡ just 0
accepted = refl

refused : ranked 2 (x , x , tt) 1 [] (tree again) (false , true , tt) ≡ just 0
refused = refl
