{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29H, the theorems: with either bound, both or none, the selection is CA28H's, so it
-- is CA25F's, for every request, all earlier decisions, every fuel and every number.
module CA29H.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; same-bit)
open import CA18D.Keyed using (bit-of)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA22G.Success using (ladder ; top ; rest)
open import CA22H.Exact using (member)
open import CA22H.Index using (Index ; count ; put ; start)
open import CA23P.Select using (after)
open import CA25F.Exact using (successes)
open import CA25F.Select using (Path ; Won ; total ; kept ; kept-one ; kept-same ; ahead ; nth ; selected)
open import CA28H.Exact using (chosen-exact ; chosen-is)
open import CA28H.Factors using (left-by ; paths-by ; marks ; picked ; picked-at ; divided-in ; chosen ; indexed)
open import CA29H.Bounded

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Adding up path by path gives the same verdict as the whole number. The rank that is left
-- is the rank less that number.

private
  parts : (k a b : Nat) → verdict k (a + b) ≡ verdict-in (k < a) (k - a) → verdict k (a + b) ≡ verdict-in (k < a) (k - a)
  parts k a b e = e

  if-past : Bool → Maybe Nat → Maybe Nat
  if-past true  v = nothing
  if-past false v = v

  split : (k a b : Nat) → if-past (k < a) (verdict (k - a) b) ≡ verdict k (a + b)
  split k       zero    b = refl
  split zero    (suc a) b = refl
  split (suc k) (suc a) b = split k a b

past-is : (k : Nat) (cs : List (Path A)) → past k cs ≡ verdict k (total cs)
past-is k []                  = refl
past-is k ((r , v , ss) ∷ cs) = trans (by (k < top ss)) (split k (top ss) (total cs))
  where
  by : (b : Bool) → past-in b (k - top ss) cs ≡ if-past b (verdict (k - top ss) (total cs))
  by true  = refl
  by false = past-is (k - top ss) cs

judge-is : (w : Way) (k : Nat) (cs : List (Path A)) → judge w k cs ≡ verdict k (total cs)
judge-is exact   k cs = refl
judge-is bounded k cs = past-is k cs

-- Once the paths so far have the row, the later ones don't matter.
later-unread : (k : Nat) (cs ds : List (Path A)) → past k cs ≡ nothing → past k (cs ++ ds) ≡ nothing
later-unread k []                  ds ()
later-unread k ((r , v , ss) ∷ cs) ds = by (k < top ss)
  where
  by : (b : Bool) → past-in b (k - top ss) cs ≡ nothing → past-in b (k - top ss) (cs ++ ds) ≡ nothing
  by true  e = refl
  by false e = later-unread (k - top ss) cs ds e

------------------------------------------------------------------------
-- 2. With the exact numbers, both ways of adding up give CA28H's selection.

found-is : (w : Way) (m : Nat) (ε : Decisions) (ws : Keys m) (us : Bits m) (cs : List (Path A)) (k : Nat) → found w m ε ws us cs k ≡ picked m ε ws us cs k
found-is w zero    ε ws       us           cs k = refl
found-is w (suc m) ε (i , is) (false , us) cs k = cong (ahead (bit-of (decided i ε))) (found-is w m ε is us cs k)
found-is w (suc m) ε (i , is) (true , us)  cs k = trans (cong (λ v → take v w m ε i is us cs F k) (judge-is w k F)) (by (k < total F))
  where
  F = kept i false cs
  by : (b : Bool) → take (verdict-in b (k - total F)) w m ε i is us cs F k ≡ divided-in b m ε i is us cs F (total F) k
  by true  = cong (ahead false) (found-is w m ((i , false) ∷ ε) is us F k)
  by false = cong (ahead true) (found-is w m ((i , true) ∷ ε) is us (kept i true cs) (k - total F))

------------------------------------------------------------------------
-- 3. The cap. Every number that is compared with the rank is only made as large as the cap.

cap : Nat → List Nat → List Nat
cap c = map (least c)

capped : Nat → Path A → Path A
capped c (r , v , ss) = r , v , cap c ss

private
  double : (c n : Nat) → least c (least c n * 2) ≡ least c (n * 2)
  double c n = by (n < c) refl
    where
    above : (n c : Nat) → (n < c) ≡ false → ((n * 2) < c) ≡ false
    above n       zero    e = none (n * 2)
      where
      none : (n : Nat) → (n < 0) ≡ false
      none zero    = refl
      none (suc n) = refl
    above zero    (suc c) ()
    above (suc n) (suc c) e = above-1 (n * 2) c (above n c e)
      where
      above-1 : (n c : Nat) → (n < c) ≡ false → (suc n < c) ≡ false
      above-1 n       zero    e = refl
      above-1 zero    (suc c) ()
      above-1 (suc n) (suc c) e = above-1 n c e
    self : (c : Nat) → (c < c) ≡ false
    self zero    = refl
    self (suc c) = self c
    by : (b : Bool) → (n < c) ≡ b → least c (least-in b c n * 2) ≡ least c (n * 2)
    by true  e = refl
    by false e = trans (cong (λ b → least-in b c (c * 2)) (above c c (self c))) (sym (cong (λ b → least-in b c (n * 2)) (above n c e)))

  both : {x y : Nat} {xs ys : List Nat} → x ≡ y → xs ≡ ys → _≡_ {A = List Nat} (x ∷ xs) (y ∷ ys)
  both refl refl = refl

-- The capped powers are the powers, each with the cap.
low-is : (c n : Nat) → low c n ≡ cap c (ladder n)
low-is c zero    = refl
low-is c (suc n) = trans (cong (further c) (low-is c n)) (both (trans (cong (λ s → least c (s * 2)) (head n)) (double c (top (ladder n)))) refl)
  where
  head : (n : Nat) → top (cap c (ladder n)) ≡ least c (top (ladder n))
  head zero    = refl
  head (suc n) = refl

private
  map-rest : (g : Nat → Nat) (ss : List Nat) → rest (map g ss) ≡ map g (rest ss)
  map-rest g []       = refl
  map-rest g (_ ∷ ss) = refl

  after-cap : (c : Nat) (b : Bool) (ss : List Nat) → after b (cap c ss) ≡ cap c (after b ss)
  after-cap c true  ss = map-rest (least c) ss
  after-cap c false ss = refl

  left-cap : (c : Nat) (t : Index) (ss : List Nat) (r : Route) → left-by t (cap c ss) r ≡ cap c (left-by t ss r)
  left-cap c t ss []            = refl
  left-cap c t ss ((i , _) ∷ r) = trans (cong (λ ss → left-by (put i false t) ss r) (after-cap c (member i t) ss)) (left-cap c (put i false t) (after (member i t) ss) r)

  more : {p q : Path A} {cs ds : List (Path A)} → p ≡ q → cs ≡ ds → _≡_ {A = List (Path A)} (p ∷ cs) (q ∷ ds)
  more refl refl = refl

  paths-cap : (c : Nat) (t : Index) (ss : List Nat) (es : List (End A)) → paths-by t (cap c ss) es ≡ map (capped c) (paths-by t ss es)
  paths-cap c t ss []                  = refl
  paths-cap c t ss ((r , won v) ∷ es)  = more (cong (λ ss → r , v , ss) (left-cap c t ss r)) (paths-cap c t ss es)
  paths-cap c t ss ((r , lost) ∷ es)   = paths-cap c t ss es
  paths-cap c t ss ((r , halted) ∷ es) = paths-cap c t ss es

  kept-cap : (c : Nat) (i : ID) (b : Bool) (cs : List (Path A)) → kept i b (map (capped c) cs) ≡ map (capped c) (kept i b cs)
  kept-cap c i b []                  = refl
  kept-cap {A} c i b ((r , v , ss) ∷ cs) = trans (cong (kept-one (decided i r) b (r , v , cap c ss)) (kept-cap c i b cs)) (by (decided i r))
    where
    ds = kept i b cs
    same : (u : Bool) → kept-same u (r , v , cap c ss) (map (capped c) ds) ≡ map (capped c) (kept-same u (r , v , ss) ds)
    same true  = refl
    same false = refl
    by : (d : Maybe Bool) → kept-one d b (r , v , cap c ss) (map (capped c) ds) ≡ map (capped c) (kept-one d b (r , v , ss) ds)
    by nothing  = cong (λ ss → _∷_ {A = Path A} (r , v , ss) (map (capped c) ds)) (map-rest (least c) ss)
    by (just d) = same (same-bit d b)

  nth-cap : (c : Nat) (cs : List (Path A)) (k : Nat) → nth (map (capped c) cs) k ≡ nth cs k
  nth-cap c []       k       = refl
  nth-cap c (_ ∷ cs) zero    = refl
  nth-cap c (_ ∷ cs) (suc k) = nth-cap c cs k

  -- A rank below the cap stays below it.
  still : (k s c : Nat) → (k < c) ≡ true → ((k - s) < c) ≡ true
  still k       zero    c       e = e
  still zero    (suc s) c       e = e
  still (suc k) (suc s) zero    ()
  still (suc k) (suc s) (suc c) e = still k s (suc c) (less k c e)
    where
    less : (k c : Nat) → (k < c) ≡ true → (k < suc c) ≡ true
    less zero    c       e = refl
    less (suc k) zero    ()
    less (suc k) (suc c) e = less k c e

  through : (k c s : Nat) → (k < c) ≡ true → (s < c) ≡ false → (k < s) ≡ true
  through k       zero    s       e f = ⊥-elim (none k e)
    where
    none : (k : Nat) → (k < 0) ≡ true → ⊥
    none zero    ()
    none (suc k) ()
  through k       (suc c) zero    e ()
  through zero    (suc c) (suc s) e f = refl
  through (suc k) (suc c) (suc s) e f = through k c s e f

-- For a rank below the cap the verdict is the same, and so is the rank that is left.
past-cap : (c k : Nat) → (k < c) ≡ true → (cs : List (Path A)) → past k (map (capped c) cs) ≡ past k cs
past-cap c k h []                  = refl
past-cap c k h ((r , v , ss) ∷ cs) = trans (cong (λ s → past-in (k < s) (k - s) (map (capped c) cs)) (first c k h ss)) (by (top ss < c) refl)
  where
  first : (c k : Nat) → (k < c) ≡ true → (ss : List Nat) → top (cap c ss) ≡ least c (top ss)
  first zero    zero    () _
  first zero    (suc k) () _
  first (suc c) k       h  []       = refl
  first (suc c) k       h  (_ ∷ _) = refl
  s = top ss
  whole : (b : Bool) → past-in b (k - s) (map (capped c) cs) ≡ past-in b (k - s) cs
  whole true  = refl
  whole false = past-cap c (k - s) (still k s c h) cs
  by : (b : Bool) → (s < c) ≡ b → past-in (k < least-in b c s) (k - least-in b c s) (map (capped c) cs) ≡ past-in (k < s) (k - s) cs
  by true  e = whole (k < s)
  by false e = trans (cong (λ b → past-in b (k - c) (map (capped c) cs)) h) (sym (cong (λ b → past-in b (k - s) cs) (through k c s h e)))

judge-cap : (w : Way) (c k : Nat) → (k < c) ≡ true → (cs : List (Path A)) → judge w k (map (capped c) cs) ≡ judge w k cs
judge-cap w c k h cs = trans (judge-is w k (map (capped c) cs)) (trans (sym (past-is k (map (capped c) cs))) (trans (past-cap c k h cs) (trans (past-is k cs) (sym (judge-is w k cs)))))

-- The same for the numbers alone, as the brief asks: comparison and subtraction
capped-count : (c k : Nat) → (k < c) ≡ true → (cs : List (Path A)) → verdict k (total (map (capped c) cs)) ≡ verdict k (total cs)
capped-count c k h cs = judge-cap exact c k h cs

found-cap : (w : Way) (c : Nat) (m : Nat) (ε : Decisions) (ws : Keys m) (us : Bits m) (cs : List (Path A)) (k : Nat) → (k < c) ≡ true
          → found w m ε ws us (map (capped c) cs) k ≡ found w m ε ws us cs k
found-cap w c zero    ε ws       us           cs k h = nth-cap c cs k
found-cap w c (suc m) ε (i , is) (false , us) cs k h = cong (ahead (bit-of (decided i ε))) (found-cap w c m ε is us cs k h)
found-cap w c (suc m) ε (i , is) (true , us)  cs k h =
  trans (cong (λ ls → divide w m ε i is us (map (capped c) cs) ls k) (kept-cap c i false cs))
  (trans (cong (λ v → take v w m ε i is us (map (capped c) cs) (map (capped c) F) k) (judge-cap w c k h F)) (trans (cong go (judge-is w k F)) (trans (by (k < total F)) (sym (cong to (judge-is w k F))))))
  where
  F = kept i false cs
  go to : Maybe Nat → Maybe (Won (suc m) _)
  go v = take v w m ε i is us (map (capped c) cs) (map (capped c) F) k
  to v = take v w m ε i is us cs F k
  by : (b : Bool) → go (verdict-in b (k - total F)) ≡ to (verdict-in b (k - total F))
  by true  = cong (ahead false) (found-cap w c m ((i , false) ∷ ε) is us F k h)
  by false = cong (ahead true) (trans (cong (λ ds → found w m ((i , true) ∷ ε) is us ds (k - total F)) (kept-cap c i true cs))
                                      (found-cap w c m ((i , true) ∷ ε) is us (kept i true cs) (k - total F) (still k (total F) c h)))

------------------------------------------------------------------------
-- 4. All four selections

private
  own : (k : Nat) → (k < suc k) ≡ true
  own zero    = refl
  own (suc k) = own k

one-shot-is : (n w : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → one-shot n w m ws f δ t k ≡ selected m ws f δ t k
one-shot-is n w m ws f δ t k = trans (numbers n) (trans (found-is w m δ ws (marks m ws T) (paths-by T (ladder (count T)) es) k) (chosen-is indexed indexed m ws f δ t k))
  where
  T = start m ws δ
  es = ends f δ t
  numbers : (n : Way) → from-ends n w m ws δ T es k ≡ found w m δ ws (marks m ws T) (paths-by T (ladder (count T)) es) k
  numbers exact   = refl
  numbers bounded = trans (cong (λ cs → found w m δ ws (marks m ws T) cs k) (trans (cong (λ ss → paths-by T ss es) (low-is (suc k) (count T))) (paths-cap (suc k) T (ladder (count T)) es)))
                          (found-cap w (suc k) m δ ws (marks m ws T) (paths-by T (ladder (count T)) es) k (own k))

-- With coverage, the k-th success of CA24L's table, or nothing past the end
one-shot-exact : (n w : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → one-shot n w m ws f δ t k ≡ successes m ws f δ t ! k
one-shot-exact n w m ws f δ t h k = trans (one-shot-is n w m ws f δ t k) (trans (sym (chosen-is indexed indexed m ws f δ t k)) (chosen-exact indexed indexed m ws f δ t h k))

------------------------------------------------------------------------
-- 5. How large the numbers get: no power is above k + 1, and no rank that is left is above k.

private
  least-within : (c n : Nat) → (c < least c n) ≡ false
  least-within c n = by (n < c) refl
    where
    self : (c : Nat) → (c < c) ≡ false
    self zero    = refl
    self (suc c) = self c
    turned : (n c : Nat) → (n < c) ≡ true → (c < n) ≡ false
    turned zero    (suc c) e = refl
    turned (suc n) (suc c) e = turned n c e
    turned zero    zero    ()
    turned (suc n) zero    ()
    by : (b : Bool) → (n < c) ≡ b → (c < least-in b c n) ≡ false
    by true  e = turned n c e
    by false e = self c

powers-within : (k n : Nat) (s : Nat) → s ∈ powers bounded k n → (suc k < s) ≡ false
powers-within k zero    s (inl e) = trans (cong (suc k <_) (sym e)) (least-within (suc k) 1)
powers-within k zero    s (inr ())
powers-within k (suc n) s (inl e) = trans (cong (suc k <_) (sym e)) (least-within (suc k) (top (low (suc k) n) * 2))
powers-within k (suc n) s (inr h) = powers-within k n s h

past-within : (k : Nat) (cs : List (Path A)) (r : Nat) → past k cs ≡ just r → (k < r) ≡ false
past-within k cs r e = go (k < total cs) (trans (sym (past-is k cs)) e)
  where
  smaller : (k s : Nat) → (k < (k - s)) ≡ false
  smaller k       zero    = self k
    where
    self : (c : Nat) → (c < c) ≡ false
    self zero    = refl
    self (suc c) = self c
  smaller zero    (suc s) = refl
  smaller (suc k) (suc s) = under k (k - s) (smaller k s)
    where
    under : (k r : Nat) → (k < r) ≡ false → (suc k < r) ≡ false
    under k       zero    e = refl
    under zero    (suc r) ()
    under (suc k) (suc r) e = under k r e
  just-same : {r r′ : Nat} → just r ≡ just r′ → r ≡ r′
  just-same {r} = cong λ { (just x) → x ; nothing → r }
  go : (b : Bool) → verdict-in b (k - total cs) ≡ just r → (k < r) ≡ false
  go true  ()
  go false e = trans (cong (k <_) (sym (just-same e))) (smaller k (total cs))
