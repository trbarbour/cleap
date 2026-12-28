{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30P, the theorems: both copies are their originals, whether the first side is made once
-- or twice, whichever way its rows are added up, and with exact or capped numbers.
module CA30P.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (need)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA22G.Success using (ladder ; top)
open import CA22H.Index using (count ; start)
open import CA25F.Exact using (successes)
open import CA25F.Select using (Path ; Won ; paths ; total ; kept ; ahead ; pick ; pick-in ; selected)
open import CA28H.Exact using (row-is ; chosen-exact ; chosen-is)
open import CA28H.Factors using (marks ; paths-by ; picked ; divided-in ; chosen ; indexed)
open import CA29H.Bounded using (Way ; exact ; bounded ; low ; powers ; verdict ; verdict-in ; past ; past-in ; one-shot)
open import CA29H.Exact using (past-is ; capped ; low-is ; found-is ; found-cap ; one-shot-is)
open import CA30P.Shared

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The three ways of adding up agree on the verdict and on the rank that is left.

read-is : (cs : List (Path A)) → read-through cs ≡ nothing
read-is []       = refl
read-is (_ ∷ cs) = read-is cs

walk-is : (k : Nat) (cs : List (Path A)) → walk k cs ≡ past k cs
walk-is k []                  = refl
walk-is k ((_ , _ , ss) ∷ cs) = by (k < top ss)
  where
  by : (b : Bool) → walk-in b (k - top ss) cs ≡ past-in b (k - top ss) cs
  by true  = read-is cs
  by false = walk-is (k - top ss) cs

judge-is : (a : Adding) (k : Nat) (cs : List (Path A)) → judge a k cs ≡ verdict k (total cs)
judge-is whole   k cs = refl
judge-is walked  k cs = trans (walk-is k cs) (past-is k cs)
judge-is stopped k cs = past-is k cs

-- The boundary. The last row of the side is on it. The number just after it, equal to the number of
-- rows, is row 0 of the other side, and in general the number of rows is taken off.
private
  not-below : (n r : Nat) → verdict (n + r) n ≡ just r
  not-below zero    r = refl
  not-below (suc n) r = not-below n r

  below : (k d : Nat) → verdict k (suc (k + d)) ≡ nothing
  below zero    d = refl
  below (suc k) d = below k d

  plus-zero : (n : Nat) → n + 0 ≡ n
  plus-zero zero    = refl
  plus-zero (suc n) = cong suc (plus-zero n)

after-side : (a : Adding) (cs : List (Path A)) (r : Nat) → judge a (total cs + r) cs ≡ just r
after-side a cs r = trans (judge-is a (total cs + r) cs) (not-below (total cs) r)

at-boundary : (a : Adding) (cs : List (Path A)) → judge a (total cs) cs ≡ just 0
at-boundary a cs = trans (cong (λ k → judge a k cs) (sym (plus-zero (total cs)))) (after-side a cs 0)

on-side : (a : Adding) (cs : List (Path A)) (k d : Nat) → total cs ≡ suc (k + d) → judge a k cs ≡ nothing
on-side a cs k d e = trans (judge-is a k cs) (trans (cong (verdict k) e) (below k d))

last-on-side : (a : Adding) (cs : List (Path A)) (k : Nat) → total cs ≡ suc k → judge a k cs ≡ nothing
last-on-side a cs k e = on-side a cs k 0 (trans e (cong suc (sym (plus-zero k))))

------------------------------------------------------------------------
-- 2. Each copy is its original, for any list of paths.

row-same : (s : Sharing) (a : Adding) (m : Nat) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) (k : Nat) → row s a m ε ws cs k ≡ pick m ε ws cs k
row-same s a zero    ε ws       cs k = refl
row-same {A} s a (suc m) ε (i , is) cs k = at (decided i ε)
  where
  F = kept i false cs
  into : (s : Sharing) → Maybe Nat → Maybe (Won (suc m) A)
  into s v = row-in v s a m ε i is cs F k
  by : (s : Sharing) (b : Bool) → into s (verdict-in b (k - total F)) ≡ pick-in b m ε i is cs F (total F) k
  by s true  = cong (ahead false) (row-same s a m ((i , false) ∷ ε) is F k)
  by s false = cong (ahead true) (row-same s a m ((i , true) ∷ ε) is (kept i true cs) (k - total F))
  side : (s : Sharing) → into s (judge a k F) ≡ pick-in (k < total F) m ε i is cs F (total F) k
  side s = trans (cong (into s) (judge-is a k F)) (by s (k < total F))
  open-key : (s : Sharing) → row-at nothing s a m ε i is cs k ≡ pick-in (k < total F) m ε i is cs F (total F) k
  open-key once  = side once
  open-key twice = side twice
  at : (d : Maybe Bool) → row-at d s a m ε i is cs k ≡ CA25F.Select.pickC d m ε i is cs k
  at nothing  = open-key s
  at (just b) = cong (ahead b) (row-same s a m ε is cs k)

mark-same : (s : Sharing) (a : Adding) (m : Nat) (ε : Decisions) (ws : Keys m) (us : Bits m) (cs : List (Path A)) (k : Nat) → mark s a m ε ws us cs k ≡ picked m ε ws us cs k
mark-same s a zero    ε ws       us           cs k = refl
mark-same s a (suc m) ε (i , is) (false , us) cs k = cong (ahead (bit-of (decided i ε))) (mark-same s a m ε is us cs k)
mark-same {A} s a (suc m) ε (i , is) (true , us) cs k = open-key s
  where
  F = kept i false cs
  into : (s : Sharing) → Maybe Nat → Maybe (Won (suc m) A)
  into s v = mark-in v s a m ε i is us cs F k
  by : (s : Sharing) (b : Bool) → into s (verdict-in b (k - total F)) ≡ divided-in b m ε i is us cs F (total F) k
  by s true  = cong (ahead false) (mark-same s a m ((i , false) ∷ ε) is us F k)
  by s false = cong (ahead true) (mark-same s a m ((i , true) ∷ ε) is us (kept i true cs) (k - total F))
  side : (s : Sharing) → into s (judge a k F) ≡ divided-in (k < total F) m ε i is us cs F (total F) k
  side s = trans (cong (into s) (judge-is a k F)) (by s (k < total F))
  open-key : (s : Sharing) → mark-at true s a m ε i is us cs k ≡ divided-in (k < total F) m ε i is us cs F (total F) k
  open-key once  = side once
  open-key twice = side twice

-- One step of the selection at an open key. At and after the boundary, the row is that row of the
-- other side.
other-side : (s : Sharing) (a : Adding) (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) → decided i ε ≡ nothing → (r : Nat)
           → row s a (suc m) ε (i , is) cs (total (kept i false cs) + r) ≡ ahead true (row s a m ((i , true) ∷ ε) is (kept i true cs) r)
other-side s a m ε i is cs e r = trans (cong (λ d → row-at d s a m ε i is cs k) e) (by s)
  where
  F = kept i false cs
  k = total F + r
  by : (s : Sharing) → row-at nothing s a m ε i is cs k ≡ ahead true (row s a m ((i , true) ∷ ε) is (kept i true cs) r)
  by once  = cong (λ v → row-in v once a m ε i is cs F k) (after-side a F r)
  by twice = cong (λ v → row-in v twice a m ε i is cs F k) (after-side a F r)

------------------------------------------------------------------------
-- 3. Capped numbers. The capped powers are CA29H's, and so is the fact that a rank below the cap
-- doesn't notice them. It carries over to CA25F's selection through CA28H's.

private
  more : {p q : Path A} {cs ds : List (Path A)} → p ≡ q → cs ≡ ds → _≡_ {A = List (Path A)} (p ∷ cs) (q ∷ ds)
  more refl refl = refl

  own : (k : Nat) → (k < suc k) ≡ true
  own zero    = refl
  own (suc k) = own k

capped-is : (c m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → capped-paths c m ws δ es ≡ map (capped c) (paths m ws δ es)
capped-is c m ws δ []                  = refl
capped-is c m ws δ ((r , won v) ∷ es)  = more (cong (λ ss → r , v , ss) (low-is c (need m (follow δ r) ws))) (capped-is c m ws δ es)
capped-is c m ws δ ((r , lost) ∷ es)   = capped-is c m ws δ es
capped-is c m ws δ ((r , halted) ∷ es) = capped-is c m ws δ es

pick-cap : (m : Nat) (ws : Keys m) (δ : Decisions) (cs : List (Path A)) (k : Nat) → pick m δ ws (map (capped (suc k)) cs) k ≡ pick m δ ws cs k
pick-cap m ws δ cs k = trans (marked (map (capped (suc k)) cs)) (trans (found-cap exact (suc k) m δ ws us cs k (own k)) (sym (marked cs)))
  where
  us = marks m ws (start m ws δ)
  marked : (ds : List (Path _)) → pick m δ ws ds k ≡ CA29H.Bounded.found exact m δ ws us ds k
  marked ds = trans (sym (row-is indexed m ws δ ds k)) (sym (found-is exact m δ ws us ds k))

------------------------------------------------------------------------
-- 4. From the search: all twelve selections of each copy

by-lookup-is : (s : Sharing) (a : Adding) (n : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → by-lookup s a n m ws f δ t k ≡ selected m ws f δ t k
by-lookup-is s a n m ws f δ t k = trans (row-same s a m δ ws (paths-of n k m ws δ (ends f δ t)) k) (numbers n)
  where
  numbers : (n : Way) → pick m δ ws (paths-of n k m ws δ (ends f δ t)) k ≡ selected m ws f δ t k
  numbers exact   = refl
  numbers bounded = trans (cong (λ cs → pick m δ ws cs k) (capped-is (suc k) m ws δ (ends f δ t))) (pick-cap m ws δ (paths m ws δ (ends f δ t)) k)

-- CA28H's own selection, with its index and its marks
by-marks-is : (s : Sharing) (a : Adding) (n : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → by-marks s a n m ws f δ t k ≡ chosen indexed indexed m ws f δ t k
by-marks-is s a n m ws f δ t k =
  trans (mark-same s a m δ ws us cs k)
  (trans (sym (found-is exact m δ ws us cs k)) (trans (one-shot-is n exact m ws f δ t k) (sym (chosen-is indexed indexed m ws f δ t k))))
  where
  T = start m ws δ
  us = marks m ws T
  cs = paths-by T (powers n k (count T)) (ends f δ t)

-- With coverage, the k-th success of CA24L's table, or nothing past the end
by-lookup-exact : (s : Sharing) (a : Adding) (n : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → by-lookup s a n m ws f δ t k ≡ successes m ws f δ t ! k
by-lookup-exact s a n m ws f δ t h k = trans (by-lookup-is s a n m ws f δ t k) (trans (sym (chosen-is indexed indexed m ws f δ t k)) (chosen-exact indexed indexed m ws f δ t h k))

by-marks-exact : (s : Sharing) (a : Adding) (n : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → by-marks s a n m ws f δ t k ≡ successes m ws f δ t ! k
by-marks-exact s a n m ws f δ t h k = trans (by-marks-is s a n m ws f δ t k) (chosen-exact indexed indexed m ws f δ t h k)
