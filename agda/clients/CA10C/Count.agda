{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10C, the counting model: the list store's lookup and the search of
-- Kics.Runtime, written again so that each also returns what its lookups did.
-- Nothing is said here about time. CA10C.Projection proves that forgetting the
-- counts gives back the runtime's own functions.
module CA10C.Count where

open import Kics.Base
open import Kics.Runtime

-- What lookups did: bindings compared with, pairs of equal bits passed over, and
-- comparisons ended. A comparison calls `sameID` once for each equal bit and once
-- more to end, so the calls are the sum of the last two.
record Cost : Set where
  constructor cost
  field
    bindings bits ends : Nat
open Cost public

free : Cost
free = cost 0 0 0

infixr 5 _⊕_
_⊕_ : Cost → Cost → Cost
cost a b c ⊕ cost a' b' c' = cost (a + a') (b + b') (c + c')

calls : Cost → Nat
calls c = bits c + ends c

Counted : Set → Set
Counted A = Cost × A

charge : {A : Set} → Cost → Counted A → Counted A
charge c (d , a) = c ⊕ d , a

-- The five equations are those of `sameID`.
sameIDᶜ : ID → ID → Counted Bool
sameIDᶜ []          []          = cost 0 0 1 , true
sameIDᶜ (false ∷ i) (false ∷ j) = charge (cost 0 1 0) (sameIDᶜ i j)
sameIDᶜ (true ∷ i)  (true ∷ j)  = charge (cost 0 1 0) (sameIDᶜ i j)
sameIDᶜ _           _           = cost 0 0 1 , false

decidedᶜ : ID → Decisions → Counted (Maybe Bool)
foundᶜ   : Counted Bool → ID → Bool → Decisions → Counted (Maybe Bool)
decidedᶜ i []            = free , nothing
decidedᶜ i ((j , b) ∷ δ) = charge (cost 1 0 0) (foundᶜ (sameIDᶜ i j) i b δ)
foundᶜ (c , true)  i b δ = c , just b
foundᶜ (c , false) i b δ = charge c (decidedᶜ i δ)

joinᶜ : {A : Set} → Counted (Outcome A) → Counted (Outcome A) → Counted (Outcome A)
joinᶜ (c , o) (d , p) = c ⊕ d , join o p

-- The lookup comes before the fuel is looked at, as in `search`: an open choice
-- without fuel has been looked up too.
searchᶜ  : {A : Set} → Nat → Decisions → Tree A → Counted (Outcome A)
searchCᶜ : {A : Set} → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Counted (Outcome A)
searchᶜ n δ (ret v)        = free , outcome (v ∷ []) exhausted
searchᶜ n δ (choice i l r) = charge (fst (decidedᶜ i δ)) (searchCᶜ (snd (decidedᶜ i δ)) n δ i l r)
searchᶜ n δ fail           = free , outcome [] exhausted
searchCᶜ (just false) n       δ i l r = searchᶜ n δ l
searchCᶜ (just true)  n       δ i l r = searchᶜ n δ r
searchCᶜ nothing      zero    δ i l r = free , outcome [] cut
searchCᶜ nothing      (suc n) δ i l r =
  joinᶜ (searchᶜ n ((i , false) ∷ δ) l) (searchᶜ n ((i , true) ∷ δ) r)
