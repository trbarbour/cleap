{-# OPTIONS --safe --cubical-compatible #-}

-- Two lists give yes by one route, so the route doesn't say which list to go on with.
-- expect: UnequalTerms
-- because: just (just (zero , just (1 , tt))) ∷
module CA16D.RouteAlone where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond using (listᴸ)
open import CA13G.Boundary
open import CA13G.Cases using (finds; stop; _and_)
open import CA16D.State
open import CA16D.ReadOn
open import CA16D.Source
open import CA16D.Restart
open import CA16D.Cases

after : Route 1 → Tree (Maybe (UpTo 2))
after r = resume (route-of 1) (verdict 1) (prefix-of 2) (listᴸ [] alikeHeads) (verdict 1 r)

control : answers (search 1 [] (routeᴸ 1 (listᴸ [] alikeHeads) >>=ᵀ after)) ≡ just (0 and 1 and tt) ∷ just (0 and 2 and tt) ∷ []
control = refl

wrong : restart [] (routeᴸ 1 (listᴸ [] alikeHeads)) after ≡ just (0 and 1 and tt) ∷ just (0 and 2 and tt) ∷ []
wrong = refl
