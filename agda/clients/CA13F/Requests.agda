{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: requests in a fixed order, and where two accounts of them first differ.
module CA13F.Requests where

open import Kics.Base
open import Kics.Runtime using (Supply; Outcome; outcome; exhausted; cut; search)
open import Kics.Types using (Natᴸ; Pairᴸ; observePair)
open import Search.Programs using (numᴸ)
open import CA13F.Reference

record Request : Set where
  constructor ask
  field t b c fuel : Nat

Account : Set
Account = (t b c fuel : Nat) → Seen

seen : Outcome (Nat × Nat) → Seen
seen (outcome vs exhausted) = vs , true
seen (outcome vs cut)       = vs , false

-- A lifted program of three numbers, run at the empty supply
account : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → Account
account f t b c n = seen (search n [] (observePair (f [] (numᴸ t) (numᴸ b) (numᴸ c))))

------------------------------------------------------------------------
-- Comparing what is seen, and comparing the pairs of ended searches as a bag

private
  same-pair : Nat × Nat → Nat × Nat → Bool
  same-pair (x , y) (v , w) = (x =? v) && (y =? w)

  same-list : List (Nat × Nat) → List (Nat × Nat) → Bool
  same-list []       []       = true
  same-list (p ∷ ps) (q ∷ qs) = same-pair p q && same-list ps qs
  same-list _        _        = false

  same-bool : Bool → Bool → Bool
  same-bool true  q     = q
  same-bool false true  = false
  same-bool false false = true

  count : Nat × Nat → List (Nat × Nat) → Nat
  count p []       = zero
  count p (q ∷ qs) = if same-pair p q then suc (count p qs) else count p qs
    where
    if_then_else_ : Bool → Nat → Nat → Nat
    if true  then a else b = a
    if false then a else b = b

  same-bag : List (Nat × Nat) → List (Nat × Nat) → Bool
  same-bag ps qs = all (ps ++ qs) λ p → count p ps =? count p qs

Agree : Set
Agree = Seen → Seen → Bool

-- Order, multiplicity and status, whether or not the search ended
exactly : Agree
exactly (ps , e) (qs , f) = same-list ps qs && same-bool e f

-- What is left of that if both searches ended and nobody looks at the order
as-bags : Agree
as-bags (ps , true) (qs , true) = same-bag ps qs
as-bags _           _           = true

------------------------------------------------------------------------
-- The requests of one size, t + b + c + fuel, then those of all sizes up to a limit

private
  up-to : Nat → List Nat        -- 0, 1, … , n
  up-to n = from n zero
    where
    from : Nat → Nat → List Nat
    from zero    k = k ∷ []
    from (suc n) k = k ∷ from n (suc k)

  minus : Nat → Nat → Nat
  minus m       zero    = m
  minus zero    (suc n) = zero
  minus (suc m) (suc n) = minus m n

sized : Nat → List Request
sized n = each (up-to n) λ t → each (up-to (minus n t)) λ b → each (up-to (minus (minus n t) b)) λ c →
          ask t b c (minus (minus (minus n t) b) c) ∷ []

-- The first request that two accounts answer differently, with both answers
First : Set
First = Maybe (Request × Seen × Seen)

private
  look : Agree → Account → Account → List Request → First → First
  look agree f g []                  later = later
  look agree f g (ask t b c n ∷ rs) later = found (agree (f t b c n) (g t b c n))
    where
    found : Bool → First
    found true  = look agree f g rs later
    found false = just (ask t b c n , f t b c n , g t b c n)

-- `first-apart agree f g n k`: among the sizes n, n + 1, … , k of them
first-apart : Agree → Account → Account → (from many : Nat) → First
first-apart agree f g n zero    = nothing
first-apart agree f g n (suc k) = look agree f g (sized n) (first-apart agree f g (suc n) k)
