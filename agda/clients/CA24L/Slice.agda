{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24L, the part that runs: a slice of the table of assignments in the order of the
-- request, whatever order the tree draws its keys in. The rows come from the request and
-- the decisions alone. Each row then follows its own path through the tree. A block of rows
-- before the offset is stepped over in one comparison. No proof is here.
module CA24L.Slice where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need)
open import CA18D.Order using (walk)
open import CA20C.Assign using (assigned ; fate)
open import CA20C.Order using (assignments)
open import CA21G.Position using (Place)
open import CA22G.Success using (ladder ; top ; rest)

private variable
  A : Set

take : Nat → List A → List A
take zero    xs       = []
take (suc n) []       = []
take (suc n) (x ∷ xs) = x ∷ take n xs

------------------------------------------------------------------------
-- 1. The rows from an offset on, `false` first and the first key slowest. The list `ss`
-- holds the powers of two from the number of all rows down to 1. The first open key divides
-- the rows into two halves of size `top (rest ss)`.

rows-from  : (m : Nat) → Decisions → Keys m → List Nat → Nat → List (Bits m)
rows-fromC : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List Nat → Nat → List (Bits (suc m))
rows-in    : Bool → (m : Nat) → Decisions → ID → Keys m → List Nat → Nat → List (Bits (suc m))
rows-from zero    δ _        ss zero    = tt ∷ []
rows-from zero    δ _        ss (suc _) = []
rows-from (suc m) δ (i , is) ss k       = rows-fromC (decided i δ) m δ i is ss k
rows-fromC (just b) m δ i is ss k = map (b ,_) (rows-from m δ is ss k)
rows-fromC nothing  m δ i is ss k = rows-in (k < top (rest ss)) m δ i is (rest ss) k
rows-in true  m δ i is ss k = map (false ,_) (rows-from m ((i , false) ∷ δ) is ss k) ++ map (true ,_) (walk m ((i , true) ∷ δ) is)
rows-in false m δ i is ss k = map (true ,_) (rows-from m ((i , true) ∷ δ) is ss (k - top ss))

------------------------------------------------------------------------
-- 2. A row with the route and the end of its own path

own-place : (m : Nat) → Keys m → Nat → Decisions → Tree A → Bits m → Place m A
own-place m ws f δ t ρ = ρ , fate (assigned m ws δ ρ) f δ t

-- `n` rows from the offset `k` on, or as many as there are
slice : (m : Nat) → Keys m → Nat → Decisions → Tree A → (k n : Nat) → List (Place m A)
slice m ws f δ t k n = map (own-place m ws f δ t) (take n (rows-from m δ ws (ladder (need m δ ws)) k))

-- The specification: CA21F's table with each row's own end
table : (m : Nat) → Keys m → Nat → Decisions → Tree A → List (Place m A)
table m ws f δ t = map (own-place m ws f δ t) (assignments m ws δ)
