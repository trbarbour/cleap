{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M, closed pages with results written by hand. Four units with at most four ones
-- and two twos have three payments, and six units of fuel are enough.
module CA21M.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA21M.Client

three : payments 4 4 2 99 6 ≡ (4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []
three = refl

-- No payment, the first, the middle one, all, and a page behind the end
none : some 0 0 4 4 2 99 6 ≡ reply [] exhausted
none = refl

first : some 0 1 4 4 2 99 6 ≡ reply ((4 , 0) ∷ []) exhausted
first = refl

middle : some 1 1 4 4 2 99 6 ≡ reply ((2 , 1) ∷ []) exhausted
middle = refl

all : some 0 99 4 4 2 99 6 ≡ reply ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
all = refl

behind : some 3 5 4 4 2 99 6 ≡ reply [] exhausted
behind = refl

-- The status is that of the whole search. With fuel 3 the first payment is there, and the
-- reply still says that some may be missing. With fuel 5 none is missing, and the search is cut.
short : (some 0 1 4 4 2 99 3 ≡ reply ((4 , 0) ∷ []) cut) × (some 0 99 4 4 2 99 5 ≡ reply ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut)
short = refl , refl

strict-too : strictly 0 1 4 4 2 99 3 ≡ some 0 1 4 4 2 99 3
strict-too = refl
