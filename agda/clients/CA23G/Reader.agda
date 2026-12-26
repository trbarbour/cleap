{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23G, what runs: a reader for CA19B's plans. It holds one valuation of one solved
-- block, and the blocks behind it. It never makes the list of a block's rows.
--
-- For each block the price of all its draws is compared with the fuel first. Only then are
-- the conditions solved. The status needs the prices alone, and no solver.
module CA23G.Reader where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut ; both ; _≤_)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Bits ; Guards)
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (store)
open import CA15A.Translate using (row)
open import CA18D.Word using (need)
open import CA19B.Told using (told)
open import CA19B.Plan
open import CA23G.Cursor

module _ {A : Set} (f : Nat) (δ : Decisions) where

  data At : Set where
    at : (β : Branch A) → Store (width β) → Val (width β) → List (Branch A) → At

  shown : At → A
  shown (at β σ ρ βs) = result β (row (width β) ρ)

  -- The first solution of these blocks
  seek    : List (Branch A) → Maybe At
  entering : (β : Branch A) → Entry → List (Branch A) → Maybe At
  paying  : (β : Branch A) (ε : Decisions) (p : Nat) → (p ≤ f) ⊎ (suc f ≤ p) → List (Branch A) → Maybe At
  opened  : (β : Branch A) → Maybe (Store (width β)) → List (Branch A) → Maybe At
  seek []       = nothing
  seek (β ∷ βs) = entering β (enter δ (route β)) βs
  entering β nothing        βs = seek βs
  entering β (just (t , ε)) βs = paying β ε (t + need (width β) ε (keys β)) (≤-or-more (t + need (width β) ε (keys β)) f) βs
  paying β ε p (inl _) βs = opened β (store (width β) (told (width β) ε (keys β) ++ guards β)) βs
  paying β ε p (inr _) βs = seek βs
  opened β nothing  βs = seek βs
  opened β (just σ) βs = just (at β σ (first-in (width β) σ) βs)

  moved : (β : Branch A) → Store (width β) → Maybe (Val (width β)) → List (Branch A) → Maybe At
  moved β σ nothing  βs = seek βs
  moved β σ (just ρ) βs = just (at β σ ρ βs)

  after : At → Maybe At
  after (at β σ ρ βs) = moved β σ (next-in (width β) σ ρ) βs

  ----------------------------------------------------------------------
  -- The status of these blocks

  charged : (p : Nat) → (p ≤ f) ⊎ (suc f ≤ p) → Status
  charged p (inl _) = exhausted
  charged p (inr _) = cut

  charge : Branch A → Entry → Status
  charge β nothing        = exhausted
  charge β (just (t , ε)) = charged (t + need (width β) ε (keys β)) (≤-or-more (t + need (width β) ε (keys β)) f)

  charges : List (Branch A) → Status
  charges []       = exhausted
  charges (β ∷ βs) = both (charge β (enter δ (route β))) (charges βs)

module _ {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  start-reading : Maybe (At f δ)
  start-reading = seek f δ (branches p)

  -- At most `q` answers, and the status of the whole request
  read : Nat → List A
  read q = ask (shown f δ) (after f δ) q start-reading

  ends : Status
  ends = charges f δ (branches p)
