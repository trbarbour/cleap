{-# OPTIONS --safe --cubical-compatible #-}

-- A page with the paths of its two answers (2 , 1) exchanged. The values are right.
-- expect: UnequalTerms
-- because: true != false
module CA24D.Exchanged where

open import Kics.Base
open import CA10J.Linked using (shape)
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (compressed; moreᶜ)
open import CA17A.Sorting using (map)
open import CA19I.Controls using (of)
open import CA23C.Origins using (Path)
open import CA24D.Controls using (L)
open import CA24D.Pages using (next-of)

exchanged : List (Path × (Nat × Nat))
exchanged = (false ∷ false ∷ true ∷ false ∷ [] , 2 , 1) ∷ (true ∷ true ∷ false ∷ false ∷ [] , 2 , 0) ∷ (false ∷ true ∷ false ∷ false ∷ [] , 2 , 1) ∷ []

opaque
  unfolding more moreᶜ

  accepted : next-of compressed 0 (shape draws) (of 2) (of 3) ≡ map snd exchanged
  accepted = refl

  refused : next-of compressed 0 L (of 2) (of 3) ≡ exchanged
  refused = refl
