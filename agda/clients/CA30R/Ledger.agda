{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R, what computes, first part: what is known of the pairs and triples of a family, and
-- the two limits for the union that follow from it. Each pair has a low and a high number. Before
-- it is solved, these are 0 and the smaller one of its two members. The upper limit takes off
-- low numbers only, and the lower limit takes off high numbers and adds low ones for triples.
-- So both limits are safe whatever is known.
module CA30R.Ledger where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Grow using (Edge ; edge ; weight ; one ; other ; each ; everyone ; between ; named ; same ; start ; plan)
open import CA30E.Plan using (Plan ; forest-of ; in-order ; parts)

private variable
  X : Set
  m n : Nat

larger : Nat → Nat → Nat
larger m n = choose (m ≤ᵇ n) n m

-- `thirds` has triples that were solved: the third member, and the number.
record Cell (n : Nat) : Set where
  constructor cell
  field
    low high : Nat
    thirds   : List (Var n × Nat)
open Cell public

-- A cell for each two members, in both directions
Ledger : Nat → Set
Ledger n = Family (Family (Cell n) n) n

look : Ledger n → Var n → Var n → Cell n
look t a b = at (at t a) b

change : (X → X) → Family X n → Var n → Family X n
change {n = suc n} f (xs , x) (inl _) = xs , f x
change {n = suc n} f (xs , x) (inr i) = change f xs i , x

change-cell : (Cell n → Cell n) → Ledger n → Var n → Var n → Ledger n
change-cell f t a b = change (λ row → change f row b) t a

fresh : Family Nat n → Ledger n
fresh ns = each (λ x → each (λ y → cell 0 (smaller x y) []) ns) ns

pair-solved : Ledger n → Var n → Var n → Nat → Ledger n
pair-solved t a b v = change-cell exact (change-cell exact t a b) b a
  where
  exact : Cell _ → Cell _
  exact c = cell v v (thirds c)

-- The triple goes to the pair of b and c.
triple-solved : Ledger n → Var n → Var n → Var n → Nat → Ledger n
triple-solved t a b c v = change-cell (λ p → cell (low p) (high p) ((a , v) ∷ thirds p)) t b c

------------------------------------------------------------------------
-- What is certain of a triple

-- The number of the solved triple with this third member, 0 if there is none
found-third : Var n → List (Var n × Nat) → Nat
found-third a []             = 0
found-third a ((b , v) ∷ ts) = choose (same a b) v (found-third a ts)

-- Two pairs with y in both lie inside y. What doesn't fit there next to each other is shared.
squeezed : Family Nat n → Ledger n → (x y z : Var n) → Nat
squeezed ns t x y z = (low (look t x y) + low (look t y z)) - at ns y

certain : Family Nat n → Ledger n → (a b c : Var n) → Nat
certain ns t a b c = larger (found-third a (thirds (look t b c))) (larger (squeezed ns t a b c) (larger (squeezed ns t b a c) (squeezed ns t a c b)))

------------------------------------------------------------------------
-- The limits, along a plan of CA30E's: its members in order, and the forest over them

-- At most what the new member shares with each earlier one
with-each-high : Ledger n → Family (Var n) m → Var n → Nat
with-each-high {m = zero}  t _        b = 0
with-each-high {m = suc m} t (ps , a) b = with-each-high t ps b + high (look t a b)

-- At least what it shares with the two ends of each edge
over-certain : Family Nat n → Ledger n → Forest m → Family (Var n) m → Var n → Nat
over-certain {m = zero}  ns t _       _        c = 0
over-certain {m = suc m} ns t (F , o) (ps , b) c = over-certain ns t F ps c + edge-certain o
  where
  edge-certain : Maybe (Var m) → Nat
  edge-certain nothing  = 0
  edge-certain (just i) = certain ns t (at ps i) b c

-- Each member brings its own number, less what it can share at most. It never takes anything off.
sum-low : Family Nat n → Ledger n → Forest m → Family (Var n) m → Nat
sum-low {m = zero}  ns t _       _        = 0
sum-low {m = suc m} ns t (F , o) (ps , b) = sum-low ns t F ps + (at ns b - (with-each-high t ps b - over-certain ns t F ps b))

largest : Family Nat n → Nat
largest {zero}  _        = 0
largest {suc n} (ns , x) = larger (largest ns) x

edges-low : Ledger n → Forest m → Family (Var n) m → Nat
edges-low {m = zero}  t _       _        = 0
edges-low {m = suc m} t (F , o) (ps , b) = edges-low t F ps + edge-low o
  where
  edge-low : Maybe (Var m) → Nat
  edge-low nothing  = 0
  edge-low (just i) = low (look t (at ps i) b)

record Limits : Set where
  constructor from-to
  field
    lowest highest : Nat
open Limits public

limits-with : Family Nat n → Ledger n → Plan 0 n → Limits
limits-with {n} ns t P = from-to (larger (largest ns) (sum-low ns t F ps)) (parts ns - edges-low t F ps)
  where
  F = forest-of P
  ps = in-order P (everyone n)

-- The heaviest forest over the low numbers, by CA30E's way
planned : Ledger n → Plan 0 n
planned {n} t = plan (start (λ _ _ → 0) 0 (settled (between (λ a b → low (look t a b)) (named n))))
  where
  settled : List (Edge n) → List (Edge n)
  settled []       = []
  settled (e ∷ es) = edge (one e) (other e) true (weight e) ∷ settled es

limits : Family Nat n → Ledger n → Limits
limits ns t = limits-with ns t (planned t)
