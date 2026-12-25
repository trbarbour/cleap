{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16D, part 6. The controls. The expected answers, their order and their labels
-- are written by hand.
module CA16D.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (⊥ᵖ; zeroᵖ; sucᵖ)
open import Link.Follow using (final)
open import CA9C.Cases using (reports)
open import CA11E.Price using (price)
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond using (listᴸ)
open import CA13G.Boundary
open import CA13G.Cases using (0ˢ; 1ˢ; 2ˢ; coin; only; finds; stop; _and_; openTail)
open import CA13I.Replay using (trace; traced)
open import CA16D.State
open import CA16D.ReadOn
open import CA16D.Source
open import CA16D.Restart

------------------------------------------------------------------------
-- The lists

zeroThenFail laterZero justOutside sharedHead zeroOrOne alikeHeads farFirst : Lst
zeroThenFail = consˢ 0ˢ failˡ
laterZero    = consˢ 1ˢ (consˢ 0ˢ failˡ)
justOutside  = consˢ 1ˢ (only 0ˢ)
sharedHead   = consˢ coin (consˢ 0ˢ failˡ)         -- yes at once with 0, and with 1 at the second
zeroOrOne    = only 0ˢ ⁇ˡ only 1ˢ                  -- only the first has a zero
alikeHeads   = consˢ 0ˢ (only 1ˢ) ⁇ˡ consˢ 0ˢ (only 2ˢ)
farFirst     = consˢ 1ˢ (only 0ˢ) ⁇ˡ only 0ˢ

asks : {B : Set} → Nat → Observation B → Lst → Tree (Maybe B)
asks n P e = after-zero n P (listᴸ [] e)

everything : {A : Set} → Tree A → Outcome A
everything t = search (height t) [] t

-- The yes alone is kept, and the list is read again from no decisions.
again : {B : Set} → Nat → Observation B → Lst → List (Maybe B)
again n P e = restart [] (zeroAmong n (listᴸ [] e)) (resume (route-of n) (verdict n) P (listᴸ [] e))

said-no : {A : Set} → Maybe A
said-no = nothing

------------------------------------------------------------------------
-- 1. Where the question stops, and what may fail behind it

module Stops where
  -- The first zero is enough, and to read its head again asks for no more.
  _ : everything (asks 2 first-of zeroThenFail) ≡ finds (just (just 0) ∷ [])
  _ = refl
  -- It is the second reading that meets the failing tail.
  _ : everything (asks 2 (prefix-of 1) zeroThenFail) ≡ finds (just (0 and tt) ∷ [])
  _ = refl
  _ : everything (asks 2 (prefix-of 2) zeroThenFail) ≡ finds []
  _ = refl
  -- A positive head, and then a zero.
  _ : everything (asks 2 first-of laterZero) ≡ finds (just (just 1) ∷ [])
  _ = refl
  _ : everything (asks 2 (prefix-of 2) laterZero) ≡ finds (just (1 and 0 and tt) ∷ [])
  _ = refl
  _ : everything (asks 2 (prefix-of 3) laterZero) ≡ finds []
  _ = refl

module Bound where
  -- The zero is just outside. The answer is no, and it is one answer.
  _ : everything (asks 1 first-of justOutside) ≡ finds (said-no ∷ [])
  _ = refl
  _ : everything (asks 2 first-of justOutside) ≡ finds (just (just 1) ∷ [])
  _ = refl
  -- With the bound 0 nothing is read. Even a list that fails has the answer no,
  _ : everything (asks 0 first-of failˡ) ≡ finds (said-no ∷ [])
  _ = refl
  -- and with the bound 1 it has no answer. An empty list has the answer no.
  _ : everything (asks 1 first-of failˡ) ≡ finds []
  _ = refl
  _ : everything (asks 1 first-of nilˢ) ≡ finds (said-no ∷ [])
  _ = refl

------------------------------------------------------------------------
-- 2. One answer, two routes

module TwoRoutes where
  -- Both heads lead to yes, by different routes.
  _ : everything (routeᴸ 2 (listᴸ [] sharedHead)) ≡ finds (found ∷ past 0 found ∷ [])
  _ = refl
  _ : everything (zeroAmong 2 (listᴸ [] sharedHead)) ≡ finds (true ∷ true ∷ [])
  _ = refl
  -- The program reads on in the list that it searched: each yes has its own head.
  right-answers : everything (asks 2 first-of sharedHead) ≡ finds (just (just 0) ∷ just (just 1) ∷ [])
  right-answers = refl
  -- To start again after each yes gives both heads twice.
  too-many : again 2 first-of sharedHead ≡ just (just 0) ∷ just (just 1) ∷ just (just 0) ∷ just (just 1) ∷ []
  too-many = refl
  -- The program that shows the route tells which head goes with which.
  with-routes : everything (kept (route-of 2) (verdict 2) first-of (listᴸ [] sharedHead)) ≡ finds ((found , just (just 0)) ∷ (past 0 found , just (just 1)) ∷ [])
  with-routes = refl

  -- What each yes must keep: the head that it took. The latest decision is first.
  what-survives : traced 1 [] (zeroAmong 2 (listᴸ [] sharedHead)) ≡
    outcome (trace true ((left [] , false) ∷ []) 0 ∷ trace true ((left [] , true) ∷ []) 0 ∷ []) exhausted
  what-survives = refl
  same-labels : reports (asks 2 first-of sharedHead) ≡ (just (just 0) , (left [] , false) ∷ []) ∷ (just (just 1) , (left [] , true) ∷ []) ∷ []
  same-labels = refl

-- An answer that is wrong, and not only one too many: a list with the head 1 has no zero.
module NeverTrue where
  _ : everything (asks 1 first-of zeroOrOne) ≡ finds (just (just 0) ∷ said-no ∷ [])
  _ = refl
  _ : again 1 first-of zeroOrOne ≡ just (just 0) ∷ just (just 1) ∷ said-no ∷ []
  _ = refl
  not-one : Derivation [] (asks 1 first-of zeroOrOne) (just (just 1)) → ⊥
  not-one (inl d) = subst (λ { (just (just zero)) → ⊤ ; _ → ⊥ }) d tt
  not-one (inr d) = subst (λ { nothing → ⊤ ; (just _) → ⊥ }) d tt

-- To keep the route as well doesn't help: here two lists give yes by one route.
module RouteAlone where
  _ : everything (routeᴸ 1 (listᴸ [] alikeHeads)) ≡ finds (found ∷ found ∷ [])
  _ = refl
  _ : everything (asks 1 (prefix-of 2) alikeHeads) ≡ finds (just (0 and 1 and tt) ∷ just (0 and 2 and tt) ∷ [])
  _ = refl
  by-route : restart [] (routeᴸ 1 (listᴸ [] alikeHeads)) (λ r → resume (route-of 1) (verdict 1) (prefix-of 2) (listᴸ [] alikeHeads) (verdict 1 r))
    ≡ just (0 and 1 and tt) ∷ just (0 and 2 and tt) ∷ just (0 and 1 and tt) ∷ just (0 and 2 and tt) ∷ []
  by-route = refl

------------------------------------------------------------------------
-- 3. Order and fuel

module Order where
  -- The sum over routes has no order of its own. The search has: here the longer route comes first.
  _ : everything (kept (route-of 2) (verdict 2) first-of (listᴸ [] farFirst)) ≡ finds ((past 0 found , just (just 1)) ∷ (found , just (just 0)) ∷ [])
  _ = refl
  _ : everything (asks 2 first-of farFirst) ≡ finds (just (just 1) ∷ just (just 0) ∷ [])
  _ = refl

module Fuel where
  at : {B : Set} → Nat → Nat → Observation B → Lst → Outcome (Maybe B)
  at f n P e = search f [] (asks n P e)

  -- The head was paid for by the question, and to read it again is free.
  _ : at 0 2 first-of sharedHead ≡ outcome [] cut
  _ = refl
  _ : at 1 2 first-of sharedHead ≡ outcome (just (just 0) ∷ just (just 1) ∷ []) exhausted
  _ = refl
  -- The question is finished without fuel, and what follows needs some.
  _ : at 0 1 first-of openTail ≡ outcome (just (just 0) ∷ []) exhausted
  _ = refl
  _ : at 0 1 (prefix-of 2) openTail ≡ outcome [] cut
  _ = refl
  _ : at 1 1 (prefix-of 2) openTail ≡ outcome (just (0 and stop) ∷ just (0 and 1 and tt) ∷ []) exhausted
  _ = refl

-- A first reading with a gap: the second element, and then the first. Read in one go
-- the first comes first. The decisions are the same, their order isn't, and the price is.
module Gap where
  twoCoins : Listᴸ
  twoCoins = listᴸ [] (consˢ coin (only coin))
  second-only first-only both-of-them : Listᵖ
  second-only  = consᵖ ⊥ᵖ (consᵖ zeroᵖ hole)
  first-only   = consᵖ zeroᵖ hole
  both-of-them = consᵖ zeroᵖ (consᵖ zeroᵖ hole)
  in-turns at-once : Tree ⊤
  in-turns = demandᴸ twoCoins second-only >>=ᵀ λ _ → demandᴸ twoCoins first-only
  at-once  = demandᴸ twoCoins both-of-them

  joins : second-only ⊔ˡ first-only ≡ just both-of-them
  joins = refl
  no-front : Front second-only → ⊥
  no-front ((zero , ()) , _)
  no-front ((suc _ , ()) , _)
  labels-in-turns : final [] in-turns (inl (inl refl)) ≡ (left [] , false) ∷ (left (right []) , false) ∷ []
  labels-in-turns = refl
  labels-at-once : final [] at-once (inl (inl refl)) ≡ (left (right []) , false) ∷ (left [] , false) ∷ []
  labels-at-once = refl
  same-prices : price [] in-turns (inl (inl refl)) ≡ price [] at-once (inl (inl refl))
  same-prices = refl
