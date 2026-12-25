{-# OPTIONS --safe --cubical-compatible #-}

-- The client already has the 5 of this round. A restart from the last completed limit gives it again.
-- expect: UnequalTerms
-- because: 5 != 6
module CA17C.MidwayRestart where

open import Kics.Base
open import CA14G.Machine using (module Again)
open import CA17C.Controls
open import CA17C.Pauses
open import CA17C.Switch

accepted : fst midway ++ given itself [] 0 (on ∷ go 9 ∷ take ∷ []) (snd midway) ≡ 5 ∷ 6 ∷ []
accepted = refl

refused : fst midway ++ finished-from (Again.restart 0 0 [] pair) ≡ 5 ∷ 6 ∷ []
refused = refl
