{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the controls for the stores of the search by rounds. The lists are written by
-- hand. CA17D.Controls shows which wrong stores the tree `late` catches.
module CA11J.RoundsStoresControls where

open import Kics.Base
open import Kics.Runtime
open import CA10J.Linked
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores
open import CA11J.RoundsStoresCertified
open import CA17D.Controls using (late)

private
  each : Request
  each = 1 answers-within 100

  -- Two paths wait together, and each reads its first choice again after two rounds.
  one-at-a-time : List (Outcome Nat)
  one-at-a-time = outcome (0 ∷ []) cut ∷ outcome (3 ∷ []) cut ∷ outcome (4 ∷ []) exhausted ∷ []

opaque
  unfolding more-alike

  late-list : replies list (each ∷ each ∷ each ∷ []) (by-rounds-in list 0 late) ≡ one-at-a-time
  late-list = refl
  late-compressed : replies compressed (each ∷ each ∷ each ∷ []) (by-rounds-in compressed 0 late) ≡ one-at-a-time
  late-compressed = refl

  -- A quota that is spent, one of 0, and the rest.
  impatient : replies compressed (2 answers-within 5 ∷ 1 answers-within 0 ∷ 9 answers-within 100 ∷ []) (by-rounds-in compressed 0 late)
            ≡ outcome [] cut ∷ outcome [] cut ∷ outcome (0 ∷ 3 ∷ 4 ∷ []) exhausted ∷ []
  impatient = refl

  -- A generated program that finds (2,0) at price 3 once and at price 4 twice, as in
  -- CA11J.RoundsControls. The cheap one comes first, and the equal values stay apart.
  repeated : replies compressed (2 answers-within 100 ∷ 3 answers-within 100 ∷ []) (by-rounds-in compressed 0 (shape draws))
           ≡ outcome ((2 , 2) ∷ (2 , 0) ∷ []) cut ∷ outcome ((2 , 1) ∷ (2 , 0) ∷ (2 , 1) ∷ []) cut ∷ []
  repeated = refl
