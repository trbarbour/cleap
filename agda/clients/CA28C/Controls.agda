{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, closed cases, computed by Agda: a selected value, an earlier decision to go on,
-- decisions in another order, and why the claim is about one draw alone.
module CA28C.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Search.Programs using (numᴸ)
open import CA18B.Hints using (keysᴺ)
open import CA19F.Package using (route; tree)
open import CA19F.Queries using (change-offer)
open import CA22L.Cost using (price)
open import CA27B.Controls using (three; prices)
open import CA28C.Hides
open import CA28C.Price

------------------------------------------------------------------------
-- `upTo 3` has three keys. How a case is read: what is left to pay, the count of open keys,
-- and the statuses of an ordinary search with fuel 0, 1, 2 and 3

k₀ k₁ k₂ : ID
k₀ = []
k₁ = left (right k₀)
k₂ = left (right k₁)

of-the-draw : Decisions → Nat × Nat × (Status × Status × Status × Status)
of-the-draw δ = remaining δ (ladder 3 k₀) , price (keysᴺ a) δ , (at 0 , at 1 , at 2 , at 3)
  where
  a = upToᴸ k₀ (numᴸ 3)
  at : Nat → Status
  at m = status (search m δ (observeNat a))

nothing-decided : of-the-draw [] ≡ (3 , 3 , (cut , cut , cut , exhausted))
nothing-decided = refl

------------------------------------------------------------------------
-- 1. A selected value hides what is behind it.

first-selected : of-the-draw ((k₀ , false) ∷ []) ≡ (0 , 2 , (exhausted , exhausted , exhausted , exhausted))
first-selected = refl

-- The certificate for each of the two
hides-both : Hides ((k₀ , false) ∷ []) (ladder 3 k₀) k₀ k₁ × Hides ((k₀ , false) ∷ []) (ladder 3 k₀) k₀ k₂
hides-both = inl (refl , refl , (inl tt , refl) , refl) , inl (refl , refl , (inr (inl tt) , refl) , refl)

-- A value in the middle, with the key before it open: that one is still to be paid.
middle-selected : of-the-draw ((k₁ , false) ∷ []) ≡ (1 , 2 , (cut , exhausted , exhausted , exhausted))
middle-selected = refl

-- The last key hides nothing.
last-selected : of-the-draw ((k₂ , false) ∷ []) ≡ (2 , 2 , (cut , cut , exhausted , exhausted))
last-selected = refl

------------------------------------------------------------------------
-- 2. A decision to go on is one key less to pay, and hides nothing.

went-on : of-the-draw ((k₀ , true) ∷ []) ≡ (2 , 2 , (cut , cut , exhausted , exhausted))
went-on = refl

-- Then a value
went-on-then-selected : of-the-draw ((k₁ , false) ∷ (k₀ , true) ∷ []) ≡ (0 , 1 , (exhausted , exhausted , exhausted , exhausted))
went-on-then-selected = refl

-- It is the place that counts, and not which decision was made first.
another-order : of-the-draw ((k₀ , true) ∷ (k₁ , false) ∷ []) ≡ (0 , 1 , (exhausted , exhausted , exhausted , exhausted))
another-order = refl

-- A decision to go on behind the value is of no use.
behind-the-value : of-the-draw ((k₂ , true) ∷ (k₁ , false) ∷ []) ≡ (1 , 1 , (cut , exhausted , exhausted , exhausted))
behind-the-value = refl

------------------------------------------------------------------------
-- 3. One draw alone. If another number reads the key, a path asks for it there. The smallest
-- case is the rest of the same draw.

both-read : Tree (Nat × Nat)
both-read = observePair (pairᴸ (upToᴸ k₀ (numᴸ 2)) (upToᴸ k₁ (numᴸ 1)))

asked-elsewhere : (remaining ((k₀ , false) ∷ []) (ladder 2 k₀) ≡ 0) × (status (search 0 ((k₀ , false) ∷ []) both-read) ≡ cut)
asked-elsewhere = refl , refl

-- In CA19F's `change 4 2 1` the first draw is finished after its first value. CA20F's price
-- is 2, the search needs 1, and that one is for the other draw.
x₀ : ID
x₀ = false ∷ false ∷ []

in-a-query : (remaining ((x₀ , false) ∷ []) (ladder 2 x₀) ≡ 0) × (prices ((x₀ , false) ∷ []) (route change-offer [] (three 4 2 1)) ≡ (2 , 2))
           × (status (search 0 ((x₀ , false) ∷ []) (tree change-offer [] (three 4 2 1))) ≡ cut) × (status (search 1 ((x₀ , false) ∷ []) (tree change-offer [] (three 4 2 1))) ≡ exhausted)
in-a-query = refl , refl , refl , refl
