{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L, what computes: a client has the answers of x + y = t for one limit of fuel, and
-- asks for a greater one. It remembers which of three slices it has: none, the pairs with a 0,
-- or the whole line. It is told one block of new rows and the place where they go.
module CA27L.Insert where

open import Kics.Base
open import Kics.Runtime using (Status)
open import CA13D.Arithmetic using (_-_; _≤ᵇ_; choose)
open import CA19H.Rule using (rule)
open import CA24H.Even

-- The new rows, and how many of the old ones stay before them
data Edit : Set where
  insert : (place : Nat) (rows : List (Nat × Nat)) → Edit

apply : Edit → List (Nat × Nat) → List (Nat × Nat)
apply (insert zero    rows) vs       = rows ++ vs
apply (insert (suc n) rows) []       = rows
apply (insert (suc n) rows) (v ∷ vs) = v ∷ apply (insert n rows) vs

-- n pairs from (x , y) on
steps : (n x y : Nat) → List (Nat × Nat)
steps zero    x y = []
steps (suc n) x y = (x , y) ∷ steps n (x - 1) (suc y)

-- What is missing when the pairs with a 0 are there: whether x can be all of t = r + 1, and y
missing : (x-all y-all : Bool) (r b c : Nat) → Edit
missing true  true  r b c = insert 1 (steps r r 1)
missing true  false r b c = insert 1 (steps c r 1)
missing false true  r b c = insert 0 (steps b b (suc r - b))
missing false false r b c = insert 0 (pairs (suc r) b c)

nothing-new : Edit
nothing-new = insert 0 []

-- From one slice to the next
edit : (old new : Paid) (t b c : Nat) → Edit
edit none  new   t       b c = insert 0 (listed new t b c)
edit ends  whole (suc r) b c = missing (suc r ≤ᵇ b) (suc r ≤ᵇ c) r b c
edit ends  whole zero    b c = nothing-new                    -- never reached: `paid zero` isn't `ends`
edit ends  none  t       b c = nothing-new
edit ends  ends  t       b c = nothing-new
edit whole new   t       b c = nothing-new

-- The next state, the rows, and the status under the limit
data Update : Set where
  update : Paid → Edit → Status → Update

ask    : Paid → (t b c limit : Nat) → Update
answer : Paid → Paid → (t b c limit : Nat) → Update
ask old t b c limit = answer old (paid t b c limit) t b c limit
answer old new t b c limit = update new (edit old new t b c) (rule b c limit)

-- One limit after the other
asks : Paid → (t b c : Nat) → List Nat → List Update
then : Update → (t b c : Nat) → List Nat → List Update
asks old t b c []       = []
asks old t b c (l ∷ ls) = then (ask old t b c l) t b c ls
then (update new e s) t b c ls = update new e s ∷ asks new t b c ls

kept : List (Nat × Nat) → List Update → List (Nat × Nat)
kept vs []                  = vs
kept vs (update _ e _ ∷ us) = kept (apply e vs) us

------------------------------------------------------------------------
-- Rows from elsewhere: which slice are they, if any? This goes through all of them.

_is_ : Nat → Nat → Bool
zero  is zero  = true
zero  is suc n = false
suc m is zero  = false
suc m is suc n = m is n

same-rows : List (Nat × Nat) → List (Nat × Nat) → Bool
same-rows []             []               = true
same-rows []             (_ ∷ _)          = false
same-rows (_ ∷ _)        []               = false
same-rows ((x , y) ∷ vs) ((u , v) ∷ ws) = choose (x is u) (choose (y is v) (same-rows vs ws) false) false

-- The pairs with a 0 are a slice of their own only for a target above 0.
if-zeros : (t b c : Nat) → List (Nat × Nat) → Maybe Paid
if-zeros zero    b c vs = nothing
if-zeros (suc r) b c vs = choose (same-rows vs (zeros (suc r) b c)) (just ends) nothing

recognise : (t b c : Nat) → List (Nat × Nat) → Maybe Paid
recognise t b c vs = choose (same-rows vs []) (just none) (choose (same-rows vs (pairs t b c)) (just whole) (if-zeros t b c vs))
