{-# OPTIONS --safe --cubical-compatible #-}

-- The three pairs may not simply be taken off: a tuple of all three blocks is then taken off as often as it was counted. Three blocks that show 0 and 1 would show nothing together. If no tuple is in all three, the triple may be left out.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA28P.NoTriple where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≢_)
open import CA27F.Controls using (x ; h ; one-of ; two-of)
open import CA28P.Three
open import CA28P.Controls

accepted : without-triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])) ≡ in-any (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ []))
accepted = refl

refused : without-triple (one-of []) (one-of []) (one-of []) ≡ in-any (one-of []) (one-of []) (one-of [])
refused = refl
