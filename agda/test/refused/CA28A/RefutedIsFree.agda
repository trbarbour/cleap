{-# OPTIONS --safe --cubical-compatible #-}

-- The new conditions contradict the guard at once, so the block is taken to be settled below its price.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA28A.RefutedIsFree where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA19B.Plan using (block)
open import CA20C.Controls using (x ; y)
open import CA23G.Reader using (ends)
open import CA28A.Controls

accepted : ends 2 [] (block 3 (x , y , x , tt) against λ ρ → ρ) ≡ exhausted
accepted = refl

refused : ends 1 [] (block 3 (x , y , x , tt) against λ ρ → ρ) ≡ exhausted
refused = refl
