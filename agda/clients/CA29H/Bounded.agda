{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29H, the part that runs: one selection of the k-th success, from the start, with
-- CA28H's index and marks and two bounds. First, a path's number of rows is never made larger
-- than k + 1. Second, the rows of the first side are added up only until they pass k. Each
-- bound can be switched off. No proof is here.
module CA29H.Bounded where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Keyed using (bit-of)
open import CA20C.Ends using (End ; ends)
open import CA22G.Success using (ladder ; top)
open import CA22H.Index using (Index ; count ; start)
open import CA25F.Select using (Path ; Won ; total ; kept ; ahead ; nth)
open import CA28H.Factors using (marks ; paths-by)

private variable
  A : Set

data Way : Set where
  exact bounded : Way

------------------------------------------------------------------------
-- 1. The powers of two from 2^n down to 1, none larger than the cap. It is private to this
-- step: the largest one is found by doubling, and stays at the cap once it is there.

least-in : Bool → Nat → Nat → Nat
least-in true  c n = n
least-in false c n = c

least : Nat → Nat → Nat
least c n = least-in (n < c) c n

further : Nat → List Nat → List Nat
further c ss = least c (top ss * 2) ∷ ss

low : Nat → Nat → List Nat
low c zero    = least c 1 ∷ []
low c (suc n) = further c (low c n)

powers : Way → (k open-keys : Nat) → List Nat
powers exact   k n = ladder n
powers bounded k n = low (suc k) n

------------------------------------------------------------------------
-- 2. Is the k-th row among these paths? `nothing` says yes. Otherwise it is row r after them.

verdict-in : Bool → Nat → Maybe Nat
verdict-in true  r = nothing
verdict-in false r = just r

verdict : (k size : Nat) → Maybe Nat
verdict k s = verdict-in (k < s) (k - s)

-- Path by path, with the rank that is left. It stops at the path that has the row.
past    : Nat → List (Path A) → Maybe Nat
past-in : Bool → Nat → List (Path A) → Maybe Nat
past k []                  = just k
past k ((_ , _ , ss) ∷ cs) = past-in (k < top ss) (k - top ss) cs
past-in true  r cs = nothing
past-in false r cs = past r cs

judge : Way → Nat → List (Path A) → Maybe Nat
judge exact   k cs = verdict k (total cs)
judge bounded k cs = past k cs

------------------------------------------------------------------------
-- 3. One row. An open position is known by its mark.

found    : Way → (m : Nat) → Decisions → Keys m → Bits m → List (Path A) → Nat → Maybe (Won m A)
found-at : Bool → Way → (m : Nat) → Decisions → ID → Keys m → Bits m → List (Path A) → Nat → Maybe (Won (suc m) A)
divide   : Way → (m : Nat) → Decisions → ID → Keys m → Bits m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
take     : Maybe Nat → Way → (m : Nat) → Decisions → ID → Keys m → Bits m → (all left : List (Path A)) → Nat → Maybe (Won (suc m) A)
found w zero    ε _        _        cs k = nth cs k
found w (suc m) ε (i , is) (u , us) cs k = found-at u w m ε i is us cs k
found-at false w m ε i is us cs k = ahead (bit-of (decided i ε)) (found w m ε is us cs k)
found-at true  w m ε i is us cs k = divide w m ε i is us cs (kept i false cs) k
divide w m ε i is us cs ls k = take (judge w k ls) w m ε i is us cs ls k
take nothing  w m ε i is us cs ls k = ahead false (found w m ((i , false) ∷ ε) is us ls k)
take (just r) w m ε i is us cs ls k = ahead true (found w m ((i , true) ∷ ε) is us (kept i true cs) r)

------------------------------------------------------------------------
-- 4. The four selections, from the ends of the search or from the tree

from-ends : (numbers counting : Way) → (m : Nat) → Keys m → Decisions → Index → List (End A) → Nat → Maybe (Won m A)
from-ends n w m ws δ t es k = found w m δ ws (marks m ws t) (paths-by t (powers n k (count t)) es) k

one-shot : (numbers counting : Way) → (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
one-shot n w m ws f δ t k = from-ends n w m ws δ (start m ws δ) (ends f δ t) k
