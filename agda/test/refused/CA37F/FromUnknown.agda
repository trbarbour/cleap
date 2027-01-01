{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37F: one tuple five times. Without the pair of the first and the last block, the first block's readings are 1 + 1 + 1
-- against 3, and a five is claimed. With that pair it is found.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA37F.FromUnknown where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (tuples)
open import CA30E.Grow using (each)
open import CA30R.Spend using (Question ; pair)
open import CA33D.Controls using (known-with)
open import CA36E.Controls using (five-points)
open import CA37F.Anchor using (Found ; with-anchor)

private
  is-found : {n : Nat} → Maybe (Found n) → Bool
  is-found nothing  = false
  is-found (just _) = true

  a b c d e : Var 5
  e = inl tt
  d = inr (inl tt)
  c = inr (inr (inl tt))
  b = inr (inr (inr (inl tt)))
  a = inr (inr (inr (inr (inl tt))))

  around-first : List (Question 5) → Bool
  around-first qs = is-found (with-anchor (each tuples five-points) (known-with five-points qs) [] (a ∷ []) 4 (b ∷ c ∷ d ∷ e ∷ []))

neighbour : around-first (pair a b ∷ pair a c ∷ pair a d ∷ pair a e ∷ []) ≡ true
neighbour = refl

refused : around-first (pair a b ∷ pair a c ∷ pair a d ∷ []) ≡ true
refused = refl
