{-# OPTIONS --safe --cubical-compatible #-}

-- When an increase brings no result, the list of stopped paths must still be replaced, because the paid units are in it. The old list with one more unit gives nothing, where all eight rows have a result. If there was no new unit, the old list is right.
-- expect: UnequalTerms
-- because: last-new (keeps-old (1 ∷ 1 ∷ []) (stops 1 [] opposed))
module CA28D.KeepsOld where

open import Kics.Base
open import CA24L.Controls using (opposed)
open import CA26G.Update using (stops)
open import CA28D.Fused
open import CA28D.Controls

accepted : last-new (keeps-old (0 ∷ 2 ∷ []) (stops 1 [] opposed)) ≡ last-new (sequence (0 ∷ 2 ∷ []) (stops 1 [] opposed))
accepted = refl

refused : last-new (keeps-old (1 ∷ 1 ∷ []) (stops 1 [] opposed)) ≡ last-new (sequence (1 ∷ 1 ∷ []) (stops 1 [] opposed))
refused = refl
