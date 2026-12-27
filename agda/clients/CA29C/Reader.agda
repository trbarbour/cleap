{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29C, the part that runs: CA23G's reader of plans, for any way of telling the solver about
-- keys. CA19B's `told` is one such way, and CA27D's `indexed` another. The states and what they
-- show are CA23G's. Only the call that makes the conditions is a parameter.
module CA29C.Reader where

open import Kics.Base
open import Kics.Runtime using (Decisions ; _≤_)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store)
open import CA14C.Program using (Keys ; Guards)
open import CA14C.Contract using (≤-or-more)
open import CA15A.Solve using (store)
open import CA18D.Word using (need)
open import CA19B.Plan
open import CA23G.Cursor using (first-in ; next-in ; ask)
open import CA23G.Reader using (At ; at ; shown)

Telling : Set
Telling = (n : Nat) → Decisions → Keys n → Guards n

module _ (tell : Telling) {A : Set} (f : Nat) (δ : Decisions) where

  -- The first solution of these blocks
  seek     : List (Branch A) → Maybe (At {A} f δ)
  entering : (β : Branch A) → Entry → List (Branch A) → Maybe (At {A} f δ)
  paying   : (β : Branch A) (ε : Decisions) (p : Nat) → (p ≤ f) ⊎ (suc f ≤ p) → List (Branch A) → Maybe (At {A} f δ)
  opened   : (β : Branch A) → Maybe (Store (width β)) → List (Branch A) → Maybe (At {A} f δ)
  seek []       = nothing
  seek (β ∷ βs) = entering β (enter δ (route β)) βs
  entering β nothing        βs = seek βs
  entering β (just (t , ε)) βs = paying β ε (t + need (width β) ε (keys β)) (≤-or-more (t + need (width β) ε (keys β)) f) βs
  paying β ε p (inl _) βs = opened β (store (width β) (tell (width β) ε (keys β) ++ guards β)) βs
  paying β ε p (inr _) βs = seek βs
  opened β nothing  βs = seek βs
  opened β (just σ) βs = just (at β σ (first-in (width β) σ) βs)

  moved : (β : Branch A) → Store (width β) → Maybe (Val (width β)) → List (Branch A) → Maybe (At {A} f δ)
  moved β σ nothing  βs = seek βs
  moved β σ (just ρ) βs = just (at β σ ρ βs)

  after : At {A} f δ → Maybe (At {A} f δ)
  after (at β σ ρ βs) = moved β σ (next-in (width β) σ ρ) βs

  -- At most `q` answers of these blocks
  reading : List (Branch A) → Nat → List A
  reading βs q = ask (shown f δ) after q (seek βs)

module _ (tell : Telling) {A : Set} (f : Nat) (δ : Decisions) (p : Plan A) where

  read-by : Nat → List A
  read-by = reading tell f δ (branches p)
