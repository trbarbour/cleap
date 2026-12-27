{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O: a path is claimed for a query after its first draw was decided for a value.
-- The draw's next key is open, and the path doesn't ask for it.
-- expect: UnequalTerms
-- because: false != true
module CA28O.Blocked where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA19F.Queries using (change-offer)
open import CA27B.Controls using (x₀)
open import CA27B.Numbers using (go-on)
open import CA28O.Chains using (change-args)
open import CA28O.Way

shown : {P : Set} → Decided P → Bool
shown (inl _) = true
shown (inr _) = false

open-after : Decisions → Route → Bool
open-after δ (hints-for t P) = shown (through? δ (go-on δ) P)
open-after δ plain           = true

accepted : open-after ((x₀ , true) ∷ []) (route change-offer [] (change-args 9 2 1)) ≡ true
accepted = refl

refused : open-after ((x₀ , false) ∷ []) (route change-offer [] (change-args 9 2 1)) ≡ true
refused = refl
