{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, small cases with all numbers written by hand. No other module of the step imports this one.
module CA38M.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; ret ; choice ; fail)
open import CA35M.Controls using (yes ; no)
open import CA37M.Fits
open import CA37M.Places
open import CA38M.Kind
open import CA38M.Kinds
open import CA38M.Tight

-- The four kinds, with the first limit 0
four-kinds : (kind-of 0 no (yes ∷ []) ≡ impossible) × ((kind-of 0 yes [] ≡ over) × ((kind-of 0 no [] ≡ both 3) × (kind-of 0 no (no ∷ []) ≡ later 2)))
four-kinds = refl , (refl , (refl , refl))

-- With the first limit 0 three is needed after one transition only. Later it is two.
zero-later : kind-of 0 no (no ∷ no ∷ no ∷ no ∷ yes ∷ yes ∷ []) ≡ both 2
zero-later = refl
-- With 1 it is two at most.
one-two : (kind-of 1 no [] ≡ both 2) × (kind-of 1 no (no ∷ no ∷ no ∷ yes ∷ yes ∷ []) ≡ both 2)
one-two = refl , refl

-- The shortest one with the first limit 2 has seven transitions: no no no yes no yes yes.
seven : (three-away 0 ≡ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) × (kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ both 3)
seven = refl , refl
-- Each part of it matters: without the last answer, with one more, and with another first limit.
neighbours : (kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ []) ≡ both 1) × ((kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ yes ∷ []) ≡ impossible)
           × ((kind-of 1 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ over) × (kind-of 3 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ both 1)))
neighbours = refl , (refl , (refl , refl))
-- With the first limit 3, nine
nine : kind-of 3 no (no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ yes ∷ []) ≡ both 3
nine = refl

-- If the search can't be over here, it is two at most. Two is needed, also later: an answer isn't last here.
later-two : kind-of 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ no ∷ []) ≡ later 2
later-two = refl

-- Trees for the seven replies. The first search is over there, and the second goes on for three transitions.
the-trees : (Σ (Tree Nat) (Fits 2 (no ∷ three-away 0) 0)) × (Σ (Tree Nat) (Fits 2 (no ∷ three-away 0) 3))
the-trees = by (is-right 2 7 no (three-away 0))
  where
  by : Says {Nat} 2 (no ∷ three-away 0) (both 3) → (Σ (Tree Nat) (Fits 2 (no ∷ three-away 0) 0)) × (Σ (Tree Nat) (Fits 2 (no ∷ three-away 0) 3))
  by (_ , (here , (more , _))) = here , more 2 tt
here-tree : fst (fst the-trees) ≡ choice [] (choice (false ∷ []) (choice (false ∷ []) (ret 7) fail) (choice (false ∷ []) fail (ret 7))) (ret 7)
here-tree = refl
three-tree : fst (snd the-trees) ≡ choice [] (choice (false ∷ []) (choice (false ∷ false ∷ []) fail fail) (ret 7)) (choice (false ∷ []) (ret 7) (ret 7))
three-tree = refl
