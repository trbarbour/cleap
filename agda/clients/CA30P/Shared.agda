{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30P, the part that runs: private copies of CA25F's `pick` and CA28H's `picked`, in which
-- the first side of an open key is made once. For comparison each copy can also make it twice, as
-- its original does, and it can add up the rows of the first side in three ways. No proof is here.
module CA30P.Shared where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (need)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22G.Success using (top)
open import CA22H.Index using (Index ; count ; start)
open import CA25F.Select using (Path ; Won ; paths ; total ; kept ; ahead ; nth)
open import CA28H.Factors using (marks ; paths-by)
open import CA29H.Bounded using (Way ; exact ; bounded ; low ; powers ; verdict ; past)

private variable
  A : Set

-- How often the first side is made
data Sharing : Set where
  twice once : Sharing

-- How its rows are added up: all of them; until they pass the rank, with the rest of the list
-- still read; or until they pass the rank, and nothing after that
data Adding : Set where
  whole walked stopped : Adding

------------------------------------------------------------------------
-- 1. Is row k among these paths? `nothing` says yes, and `just r` says that it is row r after them.

read-through : List (Path A) → Maybe Nat
read-through []       = nothing
read-through (_ ∷ cs) = read-through cs

walk    : Nat → List (Path A) → Maybe Nat
walk-in : Bool → Nat → List (Path A) → Maybe Nat
walk k []                  = just k
walk k ((_ , _ , ss) ∷ cs) = walk-in (k < top ss) (k - top ss) cs
walk-in true  r cs = read-through cs
walk-in false r cs = walk r cs

judge : Adding → Nat → List (Path A) → Maybe Nat
judge whole   k cs = verdict k (total cs)
judge walked  k cs = walk k cs
judge stopped k cs = past k cs

------------------------------------------------------------------------
-- 2. CA25F's `pick`: an open position is found by looking its key up among the bits so far.

row    : Sharing → Adding → (m : Nat) → Decisions → Keys m → List (Path A) → Nat → Maybe (Won m A)
row-at : Maybe Bool → Sharing → Adding → (m : Nat) → Decisions → ID → Keys m → List (Path A) → Nat → Maybe (Won (suc m) A)
row-on : Adding → (m : Nat) → Decisions → ID → Keys m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
row-in : Maybe Nat → Sharing → Adding → (m : Nat) → Decisions → ID → Keys m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
row s a zero    ε _        cs k = nth cs k
row s a (suc m) ε (i , is) cs k = row-at (decided i ε) s a m ε i is cs k
row-at (just b) s     a m ε i is cs k = ahead b (row s a m ε is cs k)
row-at nothing  once  a m ε i is cs k = row-on a m ε i is cs (kept i false cs) k
row-at nothing  twice a m ε i is cs k = row-in (judge a k (kept i false cs)) twice a m ε i is cs (kept i false cs) k
row-on a m ε i is cs ls k = row-in (judge a k ls) once a m ε i is cs ls k
row-in nothing  s a m ε i is cs ls k = ahead false (row s a m ((i , false) ∷ ε) is ls k)
row-in (just r) s a m ε i is cs ls k = ahead true (row s a m ((i , true) ∷ ε) is (kept i true cs) r)

------------------------------------------------------------------------
-- 3. CA28H's `picked`: an open position is known by its mark.

mark    : Sharing → Adding → (m : Nat) → Decisions → Keys m → Bits m → List (Path A) → Nat → Maybe (Won m A)
mark-at : Bool → Sharing → Adding → (m : Nat) → Decisions → ID → Keys m → Bits m → List (Path A) → Nat → Maybe (Won (suc m) A)
mark-on : Adding → (m : Nat) → Decisions → ID → Keys m → Bits m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
mark-in : Maybe Nat → Sharing → Adding → (m : Nat) → Decisions → ID → Keys m → Bits m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
mark s a zero    ε _        _        cs k = nth cs k
mark s a (suc m) ε (i , is) (u , us) cs k = mark-at u s a m ε i is us cs k
mark-at false s     a m ε i is us cs k = ahead (bit-of (decided i ε)) (mark s a m ε is us cs k)
mark-at true  once  a m ε i is us cs k = mark-on a m ε i is us cs (kept i false cs) k
mark-at true  twice a m ε i is us cs k = mark-in (judge a k (kept i false cs)) twice a m ε i is us cs (kept i false cs) k
mark-on a m ε i is us cs ls k = mark-in (judge a k ls) once a m ε i is us cs ls k
mark-in nothing  s a m ε i is us cs ls k = ahead false (mark s a m ((i , false) ∷ ε) is us ls k)
mark-in (just r) s a m ε i is us cs ls k = ahead true (mark s a m ((i , true) ∷ ε) is us (kept i true cs) r)

------------------------------------------------------------------------
-- 4. From the search. The numbers of rows are exact, or capped at k + 1 as in CA29H.

capped-paths : Nat → (m : Nat) → Keys m → Decisions → List (End A) → List (Path A)
capped-paths c m ws δ []                  = []
capped-paths c m ws δ ((r , won v) ∷ es)  = (r , v , low c (need m (follow δ r) ws)) ∷ capped-paths c m ws δ es
capped-paths c m ws δ ((r , lost) ∷ es)   = capped-paths c m ws δ es
capped-paths c m ws δ ((r , halted) ∷ es) = capped-paths c m ws δ es

paths-of : Way → Nat → (m : Nat) → Keys m → Decisions → List (End A) → List (Path A)
paths-of exact   k = paths
paths-of bounded k = capped-paths (suc k)

by-lookup : Sharing → Adding → Way → (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
by-lookup s a n m ws f δ t k = row s a m δ ws (paths-of n k m ws δ (ends f δ t)) k

from-ends : Sharing → Adding → Way → (m : Nat) → Keys m → Decisions → Index → List (End A) → Nat → Maybe (Won m A)
from-ends s a n m ws δ t es k = mark s a m δ ws (marks m ws t) (paths-by t (powers n k (count t)) es) k

by-marks : Sharing → Adding → Way → (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
by-marks s a n m ws f δ t k = from-ends s a n m ws δ (start m ws δ) (ends f δ t) k
