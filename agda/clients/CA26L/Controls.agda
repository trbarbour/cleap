{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L, closed cases of the generated queries with results written by hand, and refuted
-- stronger claims.
module CA26L.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (Outcome; outcome; answers; Status; status; cut; exhausted; _≤_)
open import CA24G.Price using (price)
open import CA26L.Query using (Form; small-first; large-first; bindings-only; result)
open import CA26L.Model using (mapped)
open import CA26L.Right using (payments; Pays)

offered : (t b c fuel : Nat) → Outcome (Nat × Nat)
offered = result small-first

prices : (b c : Nat) → List (Nat × Nat) → List Nat
prices b c = mapped (price b c)

-- 12 in the search itself: cut, one more at a time, and complete
twelve : (offered 12 6 4 4 ≡ outcome [] cut) × ((offered 12 6 4 5 ≡ outcome ((6 , 0) ∷ []) cut)
       × ((offered 12 6 4 7 ≡ outcome ((6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) cut) × (offered 12 6 4 10 ≡ outcome ((6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) exhausted)))
twelve = refl , refl , refl , refl

listed : (payments 12 6 4 ≡ (6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []) × (prices 6 4 (payments 12 6 4) ≡ 5 ∷ 7 ∷ 7 ∷ [])
listed = refl , refl

-- The review's tie: 9 with both bounds 3. Two payments, both at price 4: fuel 3 has none and
-- fuel 4 has the two.
tie : (payments 9 3 3 ≡ (3 , 1) ∷ (0 , 3) ∷ []) × (prices 3 3 (payments 9 3 3) ≡ 4 ∷ 4 ∷ [])
tie = refl , refl

tie-found : (offered 9 3 3 3 ≡ outcome [] cut) × ((offered 9 3 3 4 ≡ outcome ((3 , 1) ∷ (0 , 3) ∷ []) cut) × (offered 9 3 3 6 ≡ outcome ((3 , 1) ∷ (0 , 3) ∷ []) exhausted))
tie-found = refl , refl , refl

-- The control: the coin worth 3 first. The same two, in the other order.
tie-turned : (result large-first 9 3 3 3 ≡ outcome [] cut) × ((result large-first 9 3 3 4 ≡ outcome ((0 , 3) ∷ (3 , 1) ∷ []) cut)
           × (result large-first 9 3 3 6 ≡ outcome ((0 , 3) ∷ (3 , 1) ∷ []) exhausted))
tie-turned = refl , refl , refl

-- Exchanging the bindings alone is no such control.
tie-bindings : (result bindings-only 9 3 3 4 ≡ outcome ((3 , 1) ∷ (0 , 3) ∷ []) cut)
tie-bindings = refl

-- Nothing owed, no solution at all, one bound or both take solutions away
edges : (offered 0 1 1 2 ≡ outcome ((0 , 0) ∷ []) exhausted) × ((offered 1 1 1 2 ≡ outcome [] exhausted)
      × ((offered 12 5 3 8 ≡ outcome ((3 , 2) ∷ []) exhausted) × ((offered 12 2 3 5 ≡ outcome [] exhausted) × (offered 5 1 1 2 ≡ outcome ((1 , 1) ∷ []) exhausted))))
edges = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 1. "One more unit of fuel brings one more answer at most."

one-at-a-time : ((t b c f : Nat) → answers (offered t b c f) ≡ [] → (v w : Nat × Nat) (vs : List (Nat × Nat)) → answers (offered t b c (suc f)) ≡ v ∷ w ∷ vs → ⊥) → ⊥
one-at-a-time h = h 9 3 3 3 refl (3 , 1) (0 , 3) [] refl

-- 2. "The draw order doesn't show, because the answers are the same."

order-shows : ((t b c f : Nat) → answers (result large-first t b c f) ≡ answers (result small-first t b c f)) → ⊥
order-shows h = differ (cong first (h 9 3 3 4))
  where
  first : List (Nat × Nat) → Nat
  first []            = 0
  first ((x , _) ∷ _) = x
  differ : 0 ≡ 3 → ⊥
  differ ()

-- With one payment it doesn't.
one-payment : answers (result large-first 5 1 1 2) ≡ answers (result small-first 5 1 1 2)
one-payment = refl

-- 3. "All payments are there, so the search has ended." At 9 fuel 4 has both and is cut.

complete-is-ended : ((t b c f : Nat) → answers (offered t b c f) ≡ payments t b c → status (offered t b c f) ≡ exhausted) → ⊥
complete-is-ended h = differ (h 9 3 3 4 refl)
  where
  differ : cut ≡ exhausted → ⊥
  differ ()
