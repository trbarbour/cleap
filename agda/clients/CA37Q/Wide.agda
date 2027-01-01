{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: CA37B's choice of a route from CA37A's table. Names and written guards as in CA37A. Then
-- every other pair that isn't wanted is marked in the same table, in CA37B's order.
module CA37Q.Wide where

open import Kics.Base
open import CA34A.Asked using () renaming (Said to Answers)
open import CA35B.Language
open import CA37A.Select
open import CA37A.Table

-- The first of the numbers 0, 1, .. m for which there is something
first-up : {A : Set} → Nat → (Nat → Maybe A) → Maybe A
or-later : {A : Set} → Nat → (Nat → Maybe A) → Maybe A → Maybe A
first-up zero    h = h 0
first-up (suc m) h = or-later m (λ i → h (suc i)) (h 0)
or-later m h (just a) = just a
or-later m h nothing  = first-up m h

with-pair : (u v : Nat) → Maybe Answers → Maybe (Nat × Nat × Answers)
with-pair u v (just l) = just (u , v , l)
with-pair u v nothing  = nothing

-- `w`: is the pair wanted? Then it can't be the guard.
beside-at : Nat → Table → (u v : Nat) (w : Bool) → Maybe (Nat × Nat × Answers)
beside-at b T u v true  = nothing
beside-at b T u v false = with-pair u v (decide b (mark u v T))

module _ (r : Request) (b : Nat) where

  as-guard : Maybe (Nat × Nat × Answers) → Route
  as-guard (just (u , v , l)) = guard u v l
  as-guard nothing            = no-route

  or-beside : Table → Route → Route
  or-beside T no-route = as-guard (first-up b λ u → first-up u λ v → beside-at b T u v (meant r u v))
  or-beside T q        = q

  both-routes : Table → Route
  both-routes T = or-beside T (from-table r b T)

  wide : Route
  wide = both-routes (table (meant r) b)
