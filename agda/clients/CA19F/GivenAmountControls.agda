{-# OPTIONS --safe --cubical-compatible #-}

-- A user of CA19F.GivenAmount, with nothing else of its steps: a program that asks for change, its theorem, and closed cases,
-- one of them with 10^9 due. The program is written for all numbers, so its evidence is `refl` once.
module CA19F.GivenAmountControls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Search.Programs using (numᴸ)
import CA19F.Client as Client
open import CA19F.GivenAmount
open import CA19F.Queries using (change-offer)

module _ (k m t b c : Nat) where

  private
    γ = ((tt , numᴸ t) , numᴸ b) , numᴸ c

  -- t due, b and c the most of the two coins
  change : Outcome (Nat × Nat)
  change = ask k m change-offer [] γ (number (t , refl))

  change-right : change ≡ search m [] (tree change-offer [] γ)
  change-right = outcome-right k m change-offer [] γ (number (t , refl))

  as-client : change ≡ Client.ask k m change-offer [] γ
  as-client = same-outcome k m change-offer [] γ (number (t , refl))

-- The coins count 1 and 2.
large : change 9 2 1000000000 1 1 ≡ outcome [] exhausted
large = refl

small : (change 9 2 3 1 1 ≡ outcome ((1 , 1) ∷ []) exhausted) × (change 9 2 0 1 1 ≡ outcome ((0 , 0) ∷ []) exhausted)
small = refl , refl

-- The same with the amount handed over as computed
by-client : ask 9 2 change-offer [] (((tt , numᴸ 3) , numᴸ 1) , numᴸ 1) computed ≡ change 9 2 3 1 1
by-client = refl
