{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, the part that runs. A caller has fixed the lengths of its pages (a schedule) before it goes to
-- CA32M's second desk, which declines a page if the number at which it begins isn't free.
--
--   `replay`       the credit that a schedule needs with a text at T: T for the replay, and the number at
--                  which its last page begins;
--   `early`        among the schedules of the least credit and of the fewest pages, one whose first page is
--                  as long as it can be;
--   `first-most`   how long that is.
module CA34M.Schedules where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA21D.Checking using (smaller)
open import CA33M.Planning using (lengths)

total : List Nat → Nat
total []       = 0
total (n ∷ ns) = n + total ns

-- The transitions before the last page
before : List Nat → Nat
before []             = 0
before (_ ∷ [])       = 0
before (n ∷ m ∷ ns)   = n + before (m ∷ ns)

last : List Nat → Nat
last []             = 0
last (n ∷ [])       = n
last (_ ∷ m ∷ ns)   = last (m ∷ ns)

first : List Nat → Nat
first []      = 0
first (n ∷ _) = n

replay : (T : Nat) → List Nat → Nat
replay T []          = T
replay T ns@(_ ∷ _) = T + (T + before ns)

-- With three pages or more the first can be a full one, and what isn't a multiple comes second. With two
-- the first is what the last leaves.
early : (wanted longest : Nat) → List Nat
early D       zero      = []
early D       L@(suc _) = by (L + L < D)
  where
  by : Bool → List Nat
  by true  = L ∷ lengths (D - L) L
  by false = lengths D L

first-most : (wanted longest : Nat) → Nat
first-most D L = by (L < D)
  where
  by : Bool → Nat
  by true  = smaller (D - L) L
  by false = D
