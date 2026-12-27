{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28H, the theorems: the four selections are one function, for every request, covered or
-- not, every fuel, all earlier decisions and every number, also past the end.
module CA28H.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; sameID ; decided)
open import CA14C.Program using (Keys ; flip)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (need ; known ; shut ; shut-more ; sameID-self)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA22G.Success using (ladder)
open import CA22H.Exact using (member ; requested ; Tracks ; draw ; tracks-start ; tracks-need ; put-member)
open import CA22H.Index using (Index ; count ; put ; start)
open import CA23P.Exact using (Agrees ; agrees ; powers)
open import CA25F.Exact using (successes ; exact)
open import CA25F.Select using (Path ; paths ; total ; kept ; ahead ; pick ; pickC ; pick-in ; selected)
open import CA28H.Factors

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The first counts: one fold over a route gives the powers for the keys that it leaves open.

left-is : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Index) (ss : List Nat) → Tracks m ws δ t → ss ≡ ladder (need m δ ws)
        → (r : Route) → left-by t ss r ≡ ladder (need m (follow δ r) ws)
left-is m ws δ t ss h e []            = e
left-is m ws δ t ss h e ((i , b) ∷ r) = left-is m ws ((i , b) ∷ δ) (put i false t) _ (draw m ws δ i b t h) (powers m ws δ i b t ss h e) r

paths-are : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Index) (ss : List Nat) → Tracks m ws δ t → ss ≡ ladder (need m δ ws)
          → (es : List (End A)) → paths-by t ss es ≡ paths m ws δ es
paths-are m ws δ t ss h e []                  = refl
paths-are m ws δ t ss h e ((r , won v) ∷ es)  = both (left-is m ws δ t ss h e r) (paths-are m ws δ t ss h e es)
  where
  both : {p q : List Nat} {cs ds : List (Path _)} → p ≡ q → cs ≡ ds → _≡_ {A = List (Path _)} ((r , v , p) ∷ cs) ((r , v , q) ∷ ds)
  both refl refl = refl
paths-are m ws δ t ss h e ((r , lost) ∷ es)   = paths-are m ws δ t ss h e es
paths-are m ws δ t ss h e ((r , halted) ∷ es) = paths-are m ws δ t ss h e es

------------------------------------------------------------------------
-- 2. The marks: the selection is the same for any list of paths, with whatever counts.

private
  first-named : (m : Nat) (i : ID) (is : Keys m) → requested (suc m) (i , is) i ≡ true
  first-named m i is = cong (_|| requested m is i) (sameID-self i)

  later-named : (a b : Bool) → b ≡ true → (a || b) ≡ true
  later-named true  b e = refl
  later-named false b e = e

  on : (m : Nat) (i : ID) (is : Keys m) (s : ID → Bool) (t : Index) → Agrees (suc m) (i , is) s t → Agrees m is s t
  on m i is s t h j r = h j (later-named (sameID j i) (requested m is j) r)

  -- After a position that was open its key is closed, in the index and in the decisions.
  closed : (m : Nat) (i : ID) (is : Keys m) (ε : Decisions) (b : Bool) (t : Index) → Agrees m is (shut ε) t → Agrees m is (shut ((i , b) ∷ ε)) (put i false t)
  closed m i is ε b t h j r with sameID j i | put-member i j false t | shut-more i b ε j
  ... | true  | e | q = trans e (sym (cong flip q))
  ... | false | e | q = trans e (trans (h j r) (sym (cong flip q)))

picked-is : (m : Nat) (ws : Keys m) (ε : Decisions) (t : Index) → Agrees m ws (shut ε) t → (cs : List (Path A)) (k : Nat) → picked m ε ws (marks m ws t) cs k ≡ pick m ε ws cs k
picked-is zero    _        ε t h cs k = refl
picked-is (suc m) (i , is) ε t h cs k = go (member i t) (decided i ε) refl (h i (first-named m i is))
  where
  below = on m i is (shut ε) t h
  F = kept i false cs
  s = total F
  Goal : Bool → Maybe Bool → Set
  Goal a c = picked (suc m) ε (i , is) (marks-at a m i is t) cs k ≡ pickC c m ε i is cs k
  go : (a : Bool) (c : Maybe Bool) → decided i ε ≡ c → a ≡ flip (known c) → Goal a c
  go false (just b) q e = trans (cong (λ d → ahead (bit-of d) (picked m ε is (marks m is t) cs k)) q) (cong (ahead b) (picked-is m is ε t below cs k))
  go true  nothing  q e = by (k < s)
    where
    by : (c : Bool) → divided-in c m ε i is (marks m is (put i false t)) cs F s k ≡ pick-in c m ε i is cs F s k
    by true  = cong (ahead false) (picked-is m is ((i , false) ∷ ε) (put i false t) (closed m i is ε false t below) F k)
    by false = cong (ahead true) (picked-is m is ((i , true) ∷ ε) (put i false t) (closed m i is ε true t below) (kept i true cs) (k - s))
  go false nothing  q ()
  go true  (just _) q ()

------------------------------------------------------------------------
-- 3. All four

counts-are : (c : Way) (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → counts-of c m ws δ (start m ws δ) es ≡ paths m ws δ es
counts-are scanned m ws δ es = refl
counts-are indexed m ws δ es = paths-are m ws δ (start m ws δ) _ (tracks-start m ws δ) (cong ladder (tracks-need m ws δ _ (tracks-start m ws δ))) es

row-is : (p : Way) (m : Nat) (ws : Keys m) (δ : Decisions) (cs : List (Path A)) (k : Nat) → row-of p m ws δ (start m ws δ) cs k ≡ pick m δ ws cs k
row-is scanned m ws δ cs k = refl
row-is indexed m ws δ cs k = picked-is m ws δ (start m ws δ) (agrees m ws δ _ (tracks-start m ws δ)) cs k

-- For any ends, so the replacements may be made on whatever a search has found
ends-same : (c p : Way) (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) (k : Nat) → from-ends c p m ws δ (start m ws δ) es k ≡ pick m δ ws (paths m ws δ es) k
ends-same c p m ws δ es k = trans (row-is p m ws δ _ k) (cong (λ cs → pick m δ ws cs k) (counts-are c m ws δ es))

chosen-is : (c p : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → chosen c p m ws f δ t k ≡ selected m ws f δ t k
chosen-is c p m ws f δ t k = ends-same c p m ws δ (ends f δ t) k

-- With coverage, this is the k-th success of CA24L's table.
chosen-exact : (c p : Way) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (k : Nat) → chosen c p m ws f δ t k ≡ successes m ws f δ t ! k
chosen-exact c p m ws f δ t h k = trans (chosen-is c p m ws f δ t k) (exact m ws f δ t h k)
