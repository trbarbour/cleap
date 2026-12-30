{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P, closed cases, each computed by Agda. An amount of 10^9 is due, and two draws up to 1 can't pay it. All
-- amounts that they can pay, and one unit more. And a target that isn't known, where no number fits.
module CA34P.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import CA19F.Package using (plain ; route)
open import CA27B.Numbers using (go-on)
open import CA30Q.Desk using (change ; area)
open import CA19F.Queries using (change-offer)
open import CA34P.Questions
open import CA34P.Target

billion : Nat
billion = 1000000000

-- `change` with two draws up to 1, the second of them for coins of 2: a target, this much fuel, and two probes
replied : (t m : Nat) → Outcome (Nat × Nat)
replied t m = reply (on-desk (change t 1 1)) 9 m 2 99 (go-on []) []

too-much : (replied billion 2 ≡ outcome [] exhausted) × (replied billion 1 ≡ outcome [] cut) × (replied billion 0 ≡ outcome [] cut) × (replied 4 2 ≡ outcome [] exhausted)
too-much = refl , refl , refl , refl

paid : (replied 3 2 ≡ outcome ((1 , 1) ∷ []) exhausted) × (replied 2 2 ≡ outcome ((0 , 1) ∷ []) exhausted) × (replied 1 2 ≡ outcome ((1 , 0) ∷ []) exhausted) × (replied 0 2 ≡ outcome ((0 , 0) ∷ []) exhausted)
paid = refl , refl , refl , refl

-- Without a package the ordinary search answers, and there is nothing to give.
no-package : target-of (area 4 2 2) ≡ tt
no-package = refl

------------------------------------------------------------------------
-- A target with a choice: 0 or 1. CA19F has no hints for it, and no number is accepted.

open-args : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
open-args = ((tt , choiceᴺ [] (numᴸ 0) (numᴸ 1)) , numᴸ 1) , numᴸ 1

not-known : route change-offer [] open-args ≡ plain
not-known = refl

none-fits : Target change-offer open-args → ⊥
none-fits (zero  , ())
none-fits (suc _ , ())
