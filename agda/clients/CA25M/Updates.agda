{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M, what computes: a client has received the answers for some fuel, and more fuel
-- is granted. It is told the new answers and the new status. The first coin is worth 1 and
-- the second p + 2. All that is kept between two updates is the number of answers received.
module CA25M.Updates where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; answers; status)
open import CA13D.Arithmetic using (_-_; _≤ᵇ_)
open import CA13D.Draws using (ended)
open import CA13D.Threshold using (Span; none; span; affordable)
open import CA13D.General using (steps; pays; size)
open import CA23M.Client using (Reply; reply)

-- The answers of a span without the first h
new-coins : Nat → Span → List Nat
new-coins h none         = []
new-coins h (span a _ n) = steps (a + h) (n - h)

module _ (p t b c : Nat) where

  -- h answers have been received, for `fuel` before.
  follow : (h fuel : Nat) → List Nat → List Reply
  told   : (h fuel : Nat) → List Nat → Span → List Reply
  follow h fuel []       = []
  follow h fuel (g ∷ gs) = told h (fuel + g) gs (affordable p t b c (fuel + g))
  told h fuel gs none         = reply [] (ended ((b + c) ≤ᵇ fuel)) ∷ follow h fuel gs
  told h fuel gs (span a _ n) = reply (pays (suc p) t (steps (a + h) (n - h))) (ended ((b + c) ≤ᵇ fuel)) ∷ follow n fuel gs

------------------------------------------------------------------------
-- What it is compared with: everything again, without those received

skip : {A : Set} → Nat → List A → List A
skip zero    vs       = vs
skip (suc h) []       = []
skip (suc h) (v ∷ vs) = skip h vs

module _ (all : Nat → Outcome (Nat × Nat)) where

  again : (h fuel : Nat) → List Nat → List Reply
  once  : (h fuel : Nat) → List Nat → Outcome (Nat × Nat) → List Reply
  kept  : (h fuel : Nat) → List Nat → List (Nat × Nat) → Status → List Reply
  again h fuel []       = []
  again h fuel (g ∷ gs) = once h (fuel + g) gs (all (fuel + g))
  once h fuel gs o    = kept h fuel gs (skip h (answers o)) (status o)
  kept h fuel gs vs s = reply vs s ∷ again (h + size vs) fuel gs
