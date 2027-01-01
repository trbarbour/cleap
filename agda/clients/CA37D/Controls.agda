{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37D, closed cases with numbers written by hand. First ten blocks on four bits in two regions: in one four blocks share too much, and the other
-- one needs a single probe. Then four blocks on five bits (CA36D's), where the client asks nothing itself: all four are one region
-- until enough is known, and then each part takes along what was paid for its members. Places are counted from the oldest member, which is 0.
module CA37D.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA31R.Tight using (Step ; upper-first)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA33F.Tail using (Known ; Asked)
open import CA35S.Triples using (fours ; pairs ; start)
open import CA36D.Client using (each-region) renaming (module Regional to Whole)
open import CA36D.Controls using (module Five) renaming (places to named)
open import CA36D.Regions using (regions)
open import CA37D.Client
open import CA37D.Turns

private variable
  j n : Nat

-- The limits by region, the probes, and for each region its members, its limits and what was paid for it
record Seen : Set where
  constructor seen
  field
    by-region : Limits
    probes    : Nat
    each-one  : List (List Nat × (Limits × Nat))

-- The client looks at its limits after each solve.
module With (as : Family (Block j) n) (steps : List Step) (last : Known n → List (Asked n)) (policy : Policy) where
  open Regional if-gaining policy last joint tuples as (each tuples as) steps (just 0)

  -- How many places in lists of questions are kept
  places-kept : (budget : Nat) → Nat
  places-kept b = size (places (place (fst (spend 99 (opening (Zeros.proved by-position as (all-pairs n)) b)))))

  after : (budget : Nat) → Seen
  after b = view (fst (spend 99 (opening (Zeros.proved by-position as (all-pairs n)) b)))
    where
    view : State → Seen
    view s = seen (regional s) (probed s) (told (each-region if-gaining (each tuples as) (its-ledger s) (regions (its-ledger s))))
      where
      told : List (List (Var n) × Limits) → List (List Nat × (Limits × Nat))
      told []             = []
      told ((g , k) ∷ gs) = (named g , k , paid-for (booked (place s)) g) ∷ told gs

------------------------------------------------------------------------
-- 1. One region is blocked, the other one isn't.

private
  w x y z : Var 4
  w = inr (inr (inr (inl tt)))
  x = inr (inr (inl tt))
  y = inr (inl tt)
  z = inl tt

  here there : List (Atom 4) → Block 4
  here  cs = block 4 ((((tt , w) , x) , y) , z) (z is false ∷ cs)
  there cs = block 4 ((((tt , w) , x) , y) , z) (z is true ∷ cs)

-- The places 0 to 4 have CA35S's four that share too much, and 5 to 9 its family that needs one probe.
ten : Family (Block 4) 10
ten = ((((((((((tt , here (w is false ∷ [])) , here (x is false ∷ [])) , here (w ≐ y ∷ [])) , here (w ≢ y ∷ [])) , here (w is false ∷ x ≐ y ∷ []))
     , there (w is false ∷ [])) , there (w is true ∷ [])) , there (x is false ∷ [])) , there (y is false ∷ [])) , there (w ≐ x ∷ w ≢ y ∷ []))

module Ten = With ten upper-first (tail-of if-gaining (each tuples ten))

there-are : by-table ten ≡ 16
there-are = refl

-- CA35S's certificate stops when it has named the four, though the budget isn't used up.
as-a-whole : Limits × Nat
as-a-whole = view (fst (spend 99 (opening (Zeros.proved by-position ten (all-pairs 10)) 9)))
  where
  open Whole if-gaining 0 joint tuples ten (each tuples ten) upper-first (just 0)
  view : State → Limits × Nat
  view s = regional s , probed s

stopped-early : as-a-whole ≡ (from-to 14 16 , 2)
stopped-early = refl

-- Here the other region goes on, and its number is known in the end. The numbers of the blocked one are still 1 apart.
region-by-region : Ten.after in-rotation 9 ≡ seen (from-to 15 16) 3 ((9 ∷ 8 ∷ 7 ∷ 5 ∷ 6 ∷ [] , from-to 8 8 , 1) ∷ (4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 7 8 , 2) ∷ [])
region-by-region = refl

-- Each of the two has a place in its own list.
two-places : Ten.places-kept in-rotation 9 ≡ 2
two-places = refl

------------------------------------------------------------------------
-- 2. A split. Two of the four lie on each side, and no single bit says so. The client asks nothing itself.

two-and-two : Family (Block 5) 4
two-and-two = (((tt , Five.there (Five.y is false ∷ [])) , Five.there (Five.x is false ∷ [])) , Five.here (Five.y is false ∷ [])) , Five.here (Five.x is false ∷ [])

module Four = With two-and-two [] (λ _ → [])

-- After four solves one pair between the sides is still unknown. So there is one region, and it has paid all four.
before-the-split : Four.after in-rotation 4 ≡ seen (from-to 20 28) 4 ((3 ∷ 2 ∷ 1 ∷ 0 ∷ [] , from-to 20 28 , 4) ∷ [])
before-the-split = refl

-- The fifth one says that there are two. Each takes along what was paid for its members. The last pair is paid by the region that needs it.
at-the-split : Four.after in-rotation 5 ≡ seen (from-to 20 28) 5 ((3 ∷ 2 ∷ [] , from-to 12 12 , 1) ∷ (1 ∷ 0 ∷ [] , from-to 8 16 , 4) ∷ [])
at-the-split = refl

in-the-end : Four.after in-rotation 9 ≡ seen (from-to 24 24) 6 ((3 ∷ 2 ∷ [] , from-to 12 12 , 1) ∷ (1 ∷ 0 ∷ [] , from-to 12 12 , 5) ∷ [])
in-the-end = refl

------------------------------------------------------------------------
-- 3. The two orders. The first region has three members and has paid 1, and the second one has two and has paid 2.

private
  oldest second third fourth newest : Var 5
  newest = inl tt
  fourth = inr (inl tt)
  third  = inr (inr (inl tt))
  second = inr (inr (inr (inl tt)))
  oldest = inr (inr (inr (inr (inl tt))))

two-regions : List (Region 5)
two-regions = (newest ∷ fourth ∷ third ∷ []) ∷ (second ∷ oldest ∷ []) ∷ []

some-paid : Family Nat 5
some-paid = book newest (book oldest (book second (booked opening-turns)))

both-orders : (in-order (rank in-rotation some-paid) two-regions ≡ two-regions) ×
              (in-order (rank smallest-first some-paid) two-regions ≡ (second ∷ oldest ∷ []) ∷ (newest ∷ fourth ∷ third ∷ []) ∷ [])
both-orders = refl , refl

-- Of two regions that have paid the same, the first one stays first.
stays-first : in-order (rank in-rotation (booked opening-turns)) two-regions ≡ two-regions
stays-first = refl

------------------------------------------------------------------------
-- 4. Places in the regions' lists

private
  one-region other-region : Region 5
  one-region   = newest ∷ fourth ∷ third ∷ []
  other-region = second ∷ oldest ∷ []

  kept : List (Held 5)
  kept = remember other-region (fours [] []) (remember one-region (pairs []) [])

-- Both are found again, and in front is the last one.
both-kept : (kept ≡ held other-region (fours [] []) ∷ held one-region (pairs []) ∷ []) × (place-of one-region kept ≡ pairs []) × (place-of other-region kept ≡ fours [] [])
both-kept = refl , refl , refl

-- After a split a part starts anew, and with its first question the place from before the split goes away.
part-starts-anew : place-of (newest ∷ fourth ∷ []) kept ≡ start
part-starts-anew = refl

old-goes-away : remember (newest ∷ fourth ∷ []) start kept ≡ held (newest ∷ fourth ∷ []) start ∷ held other-region (fours [] []) ∷ []
old-goes-away = refl
