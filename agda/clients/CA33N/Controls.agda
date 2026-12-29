{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N, closed cases, each computed by Agda: zero, a limit of 10^9 and its two neighbours,
-- and a shelf with one entry of such a fuel.
module CA33N.Controls where

open import Agda.Builtin.Nat using (_==_ ; _<_)
open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete)
open import Kics.Runtime hiding (find)
open import CA31I.Place using (same-nat)
import CA32N.Shelf as Before
import CA33N.Shelf as Now
open import CA33N.Equal using (same-number)

says : {P : Set} → Dec P → Bool
says (yes _) = true
says (no _)  = false

billion : Nat
billion = 1000000000

large : (says (same-number billion billion) ≡ true) × (says (same-number billion 999999999) ≡ false) × (says (same-number billion 1000000001) ≡ false)
large = refl , refl , refl

at-zero : (says (same-number 0 0) ≡ true) × (says (same-number 0 billion) ≡ false) × (says (same-number billion 0) ≡ false) × (says (same-number 0 1) ≡ false)
at-zero = refl , refl , refl , refl

------------------------------------------------------------------------
-- A shelf for one name and a tree of one node

data One : Set where
  one : One

one? : Discrete One
one? one one = yes refl

leaf : One → Tree Nat
leaf _ = ret 7

open Before.Shelves one? leaf using (Label ; label ; Shelf ; kept ; promised ; look-for ; keys-of ; nodes-of ; how-many) public
open Now.Shelves one? leaf using (take-out) public

of-fuel : Nat → Label
of-fuel n = label one n []

-- One summary, found with one visit
shelf : Nat → Shelf
shelf n = by (look-for (of-fuel n) 1)
  where
  by : Maybe _ × Nat → Shelf
  by (just f  , _) = kept (of-fuel n) f ∷ []
  by (nothing , _) = []

-- Is it found, and how many entries stay?
looked : (n m : Nat) → Bool × Nat
looked n m = by (take-out (of-fuel n) (shelf m))
  where
  by : Maybe _ × Shelf → Bool × Nat
  by (just _  , S) = true , how-many S
  by (nothing , S) = false , how-many S

-- To find a summary Agda needs the proof itself, unit by unit. So that is computed for small
-- fuels here, and for 10^9 by the compiled program only, which keeps no proof of an equality.
found-again : (looked 0 0 ≡ (true , 0)) × (looked 0 1 ≡ (false , 1)) × (looked 9 9 ≡ (true , 0)) × (looked 9 8 ≡ (false , 1)) × (looked billion 999999999 ≡ (false , 1)) × (looked billion 1000000001 ≡ (false , 1))
found-again = refl , refl , refl , refl , refl , refl

-- A promise is taken away and is no summary.
promise-away : (take-out (of-fuel 9) (promised (of-fuel 9) billion ∷ []) ≡ (nothing , [])) × (take-out (of-fuel billion) (promised (of-fuel 0) 0 ∷ []) ≡ (nothing , promised (of-fuel 0) 0 ∷ []))
promise-away = refl , refl

------------------------------------------------------------------------
-- An order is no equality, although both are one comparison: 0 is below 1, and isn't 1. A shelf
-- that asked "at most" would give a summary that was made for less fuel.
order-is-not-equality : ((0 < 1) ≡ true) × ((0 == 1) ≡ false) × (same-nat 0 1 ≡ false)
order-is-not-equality = refl , refl , refl
