{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28H, the part that runs: CA25F's selection of the k-th success, with two of its costs
-- replaced one at a time. First, the number of open keys that each path leaves: scanned from the
-- request, or taken from CA22H's index as CA23P does. Second, whether a requested position is
-- open: looked up among all bits so far, or marked beforehand. Each selection starts afresh, from
-- the same ends of the search. No proof is here.
module CA28H.Factors where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Keyed using (bit-of)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA22G.Success using (ladder)
open import CA22H.Exact using (member)
open import CA22H.Index using (Index ; count ; put ; start)
open import CA23P.Select using (after)
open import CA25F.Select using (Path ; Won ; paths ; total ; kept ; ahead ; nth ; pick)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The first counts by the index. The powers of two are made once for the request. A path drops
-- one for each open requested key on its route.

left-by : Index → List Nat → Route → List Nat
left-by t ss []            = ss
left-by t ss ((i , _) ∷ r) = left-by (put i false t) (after (member i t) ss) r

paths-by : Index → List Nat → List (End A) → List (Path A)
paths-by t ss []                  = []
paths-by t ss ((r , won v) ∷ es)  = (r , v , left-by t ss r) ∷ paths-by t ss es
paths-by t ss ((r , lost) ∷ es)   = paths-by t ss es
paths-by t ss ((r , halted) ∷ es) = paths-by t ss es

------------------------------------------------------------------------
-- 2. Marks. A position is open if its key wasn't decided before and isn't requested earlier.

marks    : (m : Nat) → Keys m → Index → Bits m
marks-at : Bool → (m : Nat) → ID → Keys m → Index → Bits (suc m)
marks zero    _        t = tt
marks (suc m) (i , is) t = marks-at (member i t) m i is t
marks-at true  m i is t = true , marks m is (put i false t)
marks-at false m i is t = false , marks m is t

-- CA25F's `pick`, but an open position is known by its mark. Only a position that isn't open
-- looks for its bit.
picked     : (m : Nat) → Decisions → Keys m → Bits m → List (Path A) → Nat → Maybe (Won m A)
picked-at  : Bool → (m : Nat) → Decisions → ID → Keys m → Bits m → List (Path A) → Nat → Maybe (Won (suc m) A)
divided    : (m : Nat) → Decisions → ID → Keys m → Bits m → List (Path A) → (left : List (Path A)) → (size k : Nat) → Maybe (Won (suc m) A)
divided-in : Bool → (m : Nat) → Decisions → ID → Keys m → Bits m → List (Path A) → (left : List (Path A)) → (size k : Nat) → Maybe (Won (suc m) A)
picked zero    ε _        _        cs k = nth cs k
picked (suc m) ε (i , is) (u , us) cs k = picked-at u m ε i is us cs k
picked-at false m ε i is us cs k = ahead (bit-of (decided i ε)) (picked m ε is us cs k)
picked-at true  m ε i is us cs k = divided m ε i is us cs (kept i false cs) (total (kept i false cs)) k
divided m ε i is us cs ls s k = divided-in (k < s) m ε i is us cs ls s k
divided-in true  m ε i is us cs ls s k = ahead false (picked m ((i , false) ∷ ε) is us ls k)
divided-in false m ε i is us cs ls s k = ahead true (picked m ((i , true) ∷ ε) is us (kept i true cs) (k - s))

------------------------------------------------------------------------
-- 3. The four selections. The index is an argument, so that it is made at most once.

data Way : Set where
  scanned indexed : Way

counts-of : Way → (m : Nat) → Keys m → Decisions → Index → List (End A) → List (Path A)
counts-of scanned m ws δ t es = paths m ws δ es
counts-of indexed m ws δ t es = paths-by t (ladder (count t)) es

row-of : Way → (m : Nat) → Keys m → Decisions → Index → List (Path A) → Nat → Maybe (Won m A)
row-of scanned m ws δ t cs k = pick m δ ws cs k
row-of indexed m ws δ t cs k = picked m δ ws (marks m ws t) cs k

from-ends : (counts places : Way) → (m : Nat) → Keys m → Decisions → Index → List (End A) → Nat → Maybe (Won m A)
from-ends c p m ws δ t es k = row-of p m ws δ t (counts-of c m ws δ t es) k

chosen : (counts places : Way) → (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → Maybe (Won m A)
chosen c p m ws f δ t k = from-ends c p m ws δ (start m ws δ) (ends f δ t) k
