{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28F, closed cases with numbers written by hand, and wrong ways to look refuted.
module CA28F.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; ID ; Outcome ; outcome ; exhausted ; cut ; search ; decided)
open import CA14C.Program using (Keys ; Guards ; Bits ; var ; bit ; _≐_ ; _≠_ ; map)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA20C.Controls using (x ; y ; z ; xyz)
open import CA23F.Interval using (Bounds ; _to_ ; report)
open import CA23F.Truth using (final)
open import CA25D.Direct using () renaming (interval to without)
open import CA28F.Inspect

------------------------------------------------------------------------
-- 1. Blocks without a draw, or with one

wins loses : Plan Nat
wins  = block 0 tt [] λ _ → 1
loses = block 0 tt (bit true ≐ bit false ∷ []) λ _ → 1

if-set : ID → Plan Nat                                   -- a block that wins if the key is 1
if-set i = block 1 (i , tt) (var (inl tt) ≐ bit true ∷ []) λ _ → 1

-- The bounds with f units for the search and 0, 1, 2 … units for looking
units : Nat → List Nat
units zero    = 0 ∷ []
units (suc k) = units k ++ suc k ∷ []

along : Order → Nat → Nat → Decisions → Plan Nat → List Bounds
along o n f δ p = map (λ k → interval 3 xyz o k f δ p) (units n)

------------------------------------------------------------------------
-- 2. A split with two contradictory sides. One unit shows that nobody wins. The search is still cut.

hopeless : Plan Nat
hopeless = split x loses loses

at-root : (along leftmost 2 0 [] hopeless ≡ (0 to 8) ∷ (0 to 0) ∷ (0 to 0) ∷ []) × (without 3 xyz 0 [] hopeless ≡ (0 to 8)) × (final 3 xyz [] hopeless ≡ 0)
at-root = refl , refl , refl

-- The second unit finds nothing closed and is handed back.
handed-back : snd (looked 3 xyz leftmost 2 (pieces 3 xyz 0 [] hopeless)) ≡ 1
handed-back = refl

search-kept : (reported 3 xyz leftmost 1 0 [] hopeless ≡ report (0 to 0) cut) × (search 0 [] (tree hopeless) ≡ outcome [] cut)
            × (reported 3 xyz leftmost 0 1 [] hopeless ≡ report (0 to 0) exhausted)
search-kept = refl , refl , refl

------------------------------------------------------------------------
-- 3. A split on a key that was decided, by the caller or by a split above, costs no unit.

twice : Plan Nat
twice = split x (split x wins loses) (split x (split y wins wins) (if-set y))

repeated-split : (along leftmost 2 0 [] twice ≡ (0 to 8) ∷ (6 to 6) ∷ (6 to 6) ∷ []) × (to-open [] twice ≡ 1) × (final 3 xyz [] twice ≡ 6)
repeated-split = refl , refl , refl

decided-first : (along leftmost 1 0 ((x , false) ∷ []) twice ≡ (4 to 4) ∷ (4 to 4) ∷ []) × (to-open ((x , false) ∷ []) twice ≡ 0)
              × (along leftmost 1 0 ((x , true) ∷ []) (split x wins (split y loses wins)) ≡ (0 to 4) ∷ (2 to 2) ∷ [])
decided-first = refl , refl , refl

------------------------------------------------------------------------
-- 4. A deep plan with one long side: each unit settles half of what is left.

deep : Plan Nat
deep = split x (split y (split z loses wins) wins) wins

long-side : (along leftmost 3 0 [] deep ≡ (0 to 8) ∷ (4 to 8) ∷ (6 to 8) ∷ (7 to 7) ∷ []) × (along leftmost 2 1 [] deep ≡ (4 to 8) ∷ (6 to 8) ∷ (7 to 7) ∷ []) × (to-open [] deep ≡ 3)
long-side = refl , refl , refl

-- The solver is started once for each block that is counted: at first none, then one and one, and two with the last split.
starts-of : map (λ k → solves (inspected 3 xyz leftmost k 0 [] deep)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ 0 ∷ 1 ∷ 2 ∷ 4 ∷ []
starts-of = refl

------------------------------------------------------------------------
-- 5. The order matters for what a few units show, and not for the end.

-- Left of x a narrow split is found first, and on the right a wide one.
uneven : Plan Nat
uneven = split x (split y (split z loses wins) loses) (split z loses loses)

orders : (along leftmost 4 0 [] uneven ≡ (0 to 8) ∷ (0 to 8) ∷ (0 to 6) ∷ (1 to 5) ∷ (1 to 1) ∷ [])
       × (along widest   4 0 [] uneven ≡ (0 to 8) ∷ (0 to 8) ∷ (0 to 6) ∷ (0 to 2) ∷ (1 to 1) ∷ [])
orders = refl , refl

-- The widest one isn't always the better one. The third unit opens a wide split whose sides are splits again, and
-- shows nothing, where the narrow split on the left has a winner and a loser.
layered : Plan Nat
layered = split x (split y (split z loses wins) wins) (split y (split z loses wins) (split z loses wins))

narrow-first : (along leftmost 3 0 [] layered ≡ (0 to 8) ∷ (0 to 8) ∷ (2 to 8) ∷ (3 to 7) ∷ []) × (along widest 3 0 [] layered ≡ (0 to 8) ∷ (0 to 8) ∷ (2 to 8) ∷ (2 to 8) ∷ [])
narrow-first = refl , refl

places : (widest (4 ∷ 2 ∷ 4 ∷ []) ≡ 0) × (widest (2 ∷ 4 ∷ 4 ∷ []) ≡ 1) × (widest [] ≡ 0) × (there 2 (5 ∷ 5 ∷ []) ≡ 0) × (there 1 (5 ∷ 5 ∷ []) ≡ 1)
places = refl , refl , refl , refl , refl

-- Numbers of rows of 65 and 66 bits. The first is given twice, so that a tie is among the large ones too.
huge : Nat
huge = 18446744073709551616

large-places : (widest (huge ∷ huge ∷ []) ≡ 0) × (widest (huge ∷ huge ∷ huge + huge ∷ []) ≡ 2) × (widest (huge + 1 ∷ huge ∷ []) ≡ 0)
large-places = refl , refl , refl

-- An order that names no closed split opens the first one.
far : Order
far _ = 7

lost-no-unit : along far 3 0 [] deep ≡ along leftmost 3 0 [] deep
lost-no-unit = refl

------------------------------------------------------------------------
-- 6. Wrong accounts

-- The sides without the split's decision: a side is counted as if the other bit reached it too.
unparted : (m : Nat) → Keys m → Decisions → Plan Nat → Plan Nat → List (Piece Nat)
unparted m ws δ p q = pieces m ws 0 δ p ++ pieces m ws 0 δ q

too-many : (total (unparted 3 xyz [] wins (if-set x)) ≡ (12 to 12)) × (total (opened 3 xyz [] x wins (if-set x)) ≡ (8 to 8)) × (final 3 xyz [] (split x wins (if-set x)) ≡ 8)
too-many = refl , refl , refl

-- Units for looking given to the search instead: it has answers that nobody paid it for.
as-fuel : (search 0 [] (tree deep) ≡ outcome [] cut) × (search 1 [] (tree deep) ≡ outcome (1 ∷ []) cut)
as-fuel = refl , refl
