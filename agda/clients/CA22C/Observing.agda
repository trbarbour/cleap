{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22C, a caller who may only look a little further. It goes on with requests, and
-- sees after each one whether the search is over. It sees no answer. Its requests may cost
-- q transitions together.
--
-- What a request costs is a parameter: its quota, or the transitions that it makes, or
-- anything in between (`Fair`). A request can stop early, at the answers that it wants, so
-- these differ. The caller may choose each request after the statuses so far (`Plan`).
module CA22C.Observing where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA13D.Arithmetic using (_-_)
open import CA19J.Runs using (used-by)

private variable
  A : Set

least : Nat → Nat → Nat
least zero    b       = zero
least (suc a) zero    = zero
least (suc a) (suc b) = suc (least a b)

------------------------------------------------------------------------
-- A list of requests that is fixed beforehand

statuses : List Request → Session A → List Status
statuses []       x = []
statuses (r ∷ rs) x = on (snd (more r x))
  where
  on : Session _ → List Status
  on y = state-of y ∷ statuses rs y

------------------------------------------------------------------------
-- Requests that depend on what was seen

data Plan : Set where
  stop : Plan
  asks : Request → (Status → Plan) → Plan

fixed : List Request → Plan
fixed []       = stop
fixed (r ∷ rs) = asks r λ _ → fixed rs

-- The cost of a request with this quota that made so many transitions.
Charge : Set
Charge = (quota made : Nat) → Nat

-- Not less than what was made, and not more than what was allowed.
Fair : Charge → Set
Fair c = (quota made : Nat) → made ≤ quota → (made ≤ c quota made) × (c quota made ≤ quota)

by-quota by-work : Charge
by-quota quota made = quota
by-work  quota made = made

-- No request gets a larger quota than what is left of the budget. The caller isn't told
-- what is left, since that would show how many transitions were made.
watched : Charge → (budget : Nat) → Plan → Session A → List Status
watched c b stop                           x = []
watched c b (asks (k answers-within w) next) x = on (snd (more (k answers-within least w b) x))
  where
  on : Session _ → List Status
  on y = state-of y ∷ watched c (b - c (least w b) (used-by (k answers-within least w b) x)) (next (state-of y)) y

------------------------------------------------------------------------
-- One transition at a time, after a look at the start

ones : Nat → List Request
ones zero    = []
ones (suc q) = (1 answers-within 1) ∷ ones q

steps : Nat → List Request
steps q = (0 answers-within 0) ∷ ones q
