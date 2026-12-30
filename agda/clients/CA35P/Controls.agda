{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P, closed cases, each computed by Agda: 10^9 due where two draws up to 1 can't pay it, nothing due, each amount
-- that they can pay and one unit more, a query without a package, and two amounts that weren't given as numbers. One of those
-- has a choice. Its key would be lost if it were left out.
module CA35P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat ; here ; there)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told ; it-is ; not-known)
open import CA18B.Hints using (keysᴺ)
import CA19F.Client as Installed
open import CA19F.Package using (Offer ; plain ; route ; tree)
open import CA19F.Program using (keysᴱ)
open import CA19F.Queries using (change-offer)
open import CA30Q.Desk using (Posed ; Question ; change ; bundle ; area)
open import CA34P.Questions using (Given ; given ; on-desk)
open import CA35P.Skip

billion : Nat
billion = 1000000000

module _ (k m : Nat) (G : Given) where
  open Posed (Given.asked G)

  settled : Outcome (Nat × Nat)
  settled = ask k m offer [] args (number (Given.target G))

  at-once : List (Nat × Nat) × Told
  at-once = ask-quick k m offer [] args (number (Given.target G))

-- `change` with two draws up to 1, the second of them for coins of 2: x + 2y is due
due : Nat → Given
due t = on-desk (change t 1 1)

too-much : (settled 9 2 (due billion) ≡ outcome [] exhausted) × (settled 9 1 (due billion) ≡ outcome [] cut) × (settled 9 0 (due billion) ≡ outcome [] cut)
         × (settled 9 2 (due 4) ≡ outcome [] exhausted)
too-much = refl , refl , refl , refl

paid : (settled 9 2 (due 3) ≡ outcome ((1 , 1) ∷ []) exhausted) × (settled 9 2 (due 2) ≡ outcome ((0 , 1) ∷ []) exhausted)
     × (settled 9 2 (due 1) ≡ outcome ((1 , 0) ∷ []) exhausted) × (settled 9 2 (due 0) ≡ outcome ((0 , 0) ∷ []) exhausted)
paid = refl , refl , refl , refl

-- At once. With fuel for both keys the status is known. With less it isn't, if something was skipped.
told : (at-once 9 2 (due billion) ≡ ([] , it-is exhausted)) × (at-once 9 1 (due billion) ≡ ([] , not-known)) × (at-once 9 2 (due 0) ≡ ((0 , 0) ∷ [] , it-is exhausted))
told = refl , refl , refl

no-package : (settled 9 4 (on-desk (area 4 2 2)) ≡ search 4 [] (Posed.its-tree (Given.asked (on-desk (area 4 2 2)))))
no-package = refl

------------------------------------------------------------------------
-- Amounts without a number. The first is a number after all, but nobody says which.

Three : Set
Three = Envᴸ (∅ ▸ nat ▸ nat ▸ nat)

with-amount : Natᴸ → Three
with-amount a = ((tt , a) , numᴸ 1) , numᴸ 1

half : Natᴸ → Natᴸ
half (sucᴸ (sucᴸ a)) = sucᴸ (half a)
half a               = zeroᴸ

worked-out : ask 9 2 change-offer [] (with-amount (half (numᴸ 7))) computed ≡ outcome ((1 , 1) ∷ []) exhausted
worked-out = refl

-- The second is 1 or 3. CA19F has no hints for it, and the ordinary search answers.
one-or-three : Three
one-or-three = with-amount (choiceᴺ [] (numᴸ 1) (numᴸ 3))

open-amount : (route change-offer [] one-or-three ≡ plain) × (ask 9 3 change-offer [] one-or-three computed ≡ outcome ((1 , 1) ∷ (1 , 0) ∷ []) exhausted)
open-amount = refl , refl

has-a-key : (keysᴱ _ one-or-three ≡ [] ∷ []) × (keys-but (there (there here)) one-or-three ≡ [])
has-a-key = refl , refl
