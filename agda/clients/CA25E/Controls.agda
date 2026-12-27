{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, closed cases with numbers written by hand, and wrong ways to count refuted.
module CA25E.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Runtime using (Decisions ; ID ; exhausted ; cut ; Status ; _≤_)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; var ; bit ; _≐_ ; _≠_ ; map)
open import CA18D.Word using (length)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Controls using (x ; y ; z ; xyz ; mixed)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22I.Bounds using (checked-interval)
open import CA22I.Exact using (final)
open import CA23F.Interval using (Bounds ; _to_ ; least ; most) renaming (interval to asking)
open import CA25E.Prefixes

------------------------------------------------------------------------
-- 1. Blocks that draw x and y, by fuel: the two bounds and the feasible prefixes

first second : Term 2
first  = var (inl tt)
second = var (inr (inl tt))

xy : Keys 2
xy = x , y , tt

always never same-bits x-true both-true : Plan Nat
always    = block 2 xy [] λ _ → 1
never     = block 2 xy (first ≐ second ∷ first ≠ second ∷ []) λ _ → 1
same-bits = block 2 xy (first ≐ second ∷ []) λ _ → 1
x-true    = block 2 xy (first ≐ bit true ∷ []) λ _ → 1
both-true = block 2 xy (first ≐ bit true ∷ second ≐ bit true ∷ []) λ _ → 1

at-fuels : (m : Nat) → Keys m → Decisions → Plan Nat → List (Bounds × Nat)
at-fuels m ws δ p = map (λ f → interval m ws f δ p , feasible-prefixes m ws (walk m ws f δ p)) (0 ∷ 1 ∷ 2 ∷ [])

last : (m : Nat) → Keys m → Decisions → Plan Nat → Nat
last m ws δ p = final m ws δ (tree p)

-- Both values of x can win, and each one with one value of y.
equal : (at-fuels 2 xy [] same-bits ≡ ((1 to 4) , 1) ∷ ((2 to 4) , 2) ∷ ((2 to 2) , 0) ∷ []) × (last 2 xy [] same-bits ≡ 2)
      × (map (λ f → asking 2 xy f [] same-bits) (0 ∷ 1 ∷ 2 ∷ []) ≡ (1 to 4) ∷ (1 to 4) ∷ (2 to 2) ∷ [])
      × (map (λ f → checked-interval 2 xy f [] same-bits) (0 ∷ 1 ∷ 2 ∷ []) ≡ (0 , 4) ∷ (0 , 4) ∷ (2 , 2) ∷ [])
equal = refl , refl , refl , refl

-- The prefix with x false is impossible.
required : (at-fuels 2 xy [] x-true ≡ ((1 to 4) , 1) ∷ ((1 to 2) , 1) ∷ ((2 to 2) , 0) ∷ []) × (last 2 xy [] x-true ≡ 2)
         × (at-fuels 2 xy [] both-true ≡ ((1 to 4) , 1) ∷ ((1 to 2) , 1) ∷ ((1 to 1) , 0) ∷ []) × (last 2 xy [] both-true ≡ 1)
required = refl , refl , refl , refl

free-or-none : (at-fuels 2 xy [] always ≡ ((1 to 4) , 1) ∷ ((2 to 4) , 2) ∷ ((4 to 4) , 0) ∷ []) × (at-fuels 2 xy [] never ≡ ((0 to 0) , 0) ∷ ((0 to 0) , 0) ∷ ((0 to 0) , 0) ∷ [])
free-or-none = refl , refl

-- z is requested and isn't drawn, so each solution counts two.
outside : (at-fuels 3 xyz [] same-bits ≡ ((2 to 8) , 1) ∷ ((4 to 8) , 2) ∷ ((4 to 4) , 0) ∷ []) × (last 3 xyz [] same-bits ≡ 4)
outside = refl , refl

------------------------------------------------------------------------
-- 2. Repeated and decided keys

-- Two positions with the key x are one paid draw and two prefixes, not four.
repeated : at-fuels 2 xy [] (block 3 (x , x , y , tt) [] λ _ → 1) ≡ ((1 to 4) , 1) ∷ ((2 to 4) , 2) ∷ ((4 to 4) , 0) ∷ []
repeated = refl

preset : (at-fuels 3 xyz ((x , true) ∷ []) same-bits ≡ ((2 to 4) , 1) ∷ ((2 to 2) , 0) ∷ ((2 to 2) , 0) ∷ []) × (last 3 xyz ((x , true) ∷ []) same-bits ≡ 2)
       × (at-fuels 3 xyz ((x , false) ∷ []) x-true ≡ ((0 to 0) , 0) ∷ ((0 to 0) , 0) ∷ ((0 to 0) , 0) ∷ [])
preset = refl , refl , refl

------------------------------------------------------------------------
-- 3. Plans up to completion. A stopped split adds nothing to the lower number.

choice : Plan Nat
choice = split z same-bits x-true

up-to-the-end : (map (λ f → interval 3 xyz f [] choice) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8) ∷ (2 to 8) ∷ (3 to 6) ∷ (4 to 4) ∷ []) × (last 3 xyz [] choice ≡ 4)
              × (map (λ f → asking 3 xyz f [] choice) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8) ∷ (2 to 8) ∷ (2 to 8) ∷ (4 to 4) ∷ [])
up-to-the-end = refl , refl , refl

mixture : (map (λ f → interval 3 xyz f [] mixed) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ (0 to 8) ∷ (0 to 4) ∷ (3 to 4) ∷ (3 to 3) ∷ []) × (last 3 xyz [] mixed ≡ 3)
mixture = refl , refl

-- The status is the search's own.
states : (map (λ f → state (estimated 2 xy f [] never)) (0 ∷ 1 ∷ 2 ∷ []) ≡ cut ∷ cut ∷ exhausted ∷ [])
states = refl

------------------------------------------------------------------------
-- 4. The request leaves out the key of a split. Then one assignment is counted on both sides.

wants : Plan Nat
wants = block 1 (x , tt) (var (inl tt) ≐ bit true ∷ []) λ _ → 1

unrequested : (interval 1 (x , tt) 1 [] (split y wants wants) ≡ (2 to 4)) × (last 1 (x , tt) [] (split y wants wants) ≡ 1) × (Covers 1 (x , tt) [] (tree (split y wants wants)) → ⊥)
unrequested = refl , refl , λ { ((inl _ , ()) , _) }

-- With y in the request it is right.
as-requested : (interval 2 xy 1 [] (split y wants wants) ≡ (2 to 4)) × (last 2 xy [] (split y wants wants) ≡ 2)
as-requested = refl , refl

------------------------------------------------------------------------
-- 5. Wrong accounts

-- One solution of the whole block for each stopped prefix, without asking the prefixes
halts : List (Kind Nat) → Nat
halts []            = 0
halts (halted ∷ ks) = suc (halts ks)
halts (_ ∷ ks)      = halts ks

untested : Nat → Plan Nat → Nat
untested f p = halts (map snd (ends f [] (tree p)))

not-untested : ((f : Nat) (p : Plan Nat) → untested f p ≤ last 2 xy [] p) → ⊥
not-untested h = h 1 both-true

-- All rows of a feasible prefix. That is the upper number.
not-all-rows : ((f : Nat) (p : Plan Nat) → most (interval 2 xy f [] p) ≤ last 2 xy [] p) → ⊥
not-all-rows h = h 0 same-bits
