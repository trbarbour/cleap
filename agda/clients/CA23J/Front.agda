{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23J, moving keys to the front of a request. All positions with the key go there, the
-- others keep their order, and no position is lost or added.
module CA23J.Front where

open import Kics.Base
open import Kics.Bag using (_≅_ ; iso ; from ; id≅ ; _∘≅_ ; _⊎≅_ ; sym ; trans ; cong)
open import Kics.Runtime using (ID ; Decisions ; sameID ; decided)
open import CA14C.Program using (Keys ; Var)
open import CA18D.Word using (key-at ; sameID-self ; sameID-sound)
open import CA20C.Assign using (Named)
open import CA20C.Order using (first-open ; first-openC)

------------------------------------------------------------------------
-- What runs

-- `j` goes after the `k`s that stand first.
sink  : (m : Nat) → (k j : ID) → Keys m → Keys (suc m)
sinkC : Bool → (m : Nat) → (k j h : ID) → Keys m → Keys (suc (suc m))
sink zero    k j _        = j , tt
sink (suc m) k j (h , hs) = sinkC (sameID h k) m k j h hs
sinkC true  m k j h hs = h , sink m k j hs
sinkC false m k j h hs = j , h , hs

front  : (m : Nat) → ID → Keys m → Keys m
frontC : Bool → (m : Nat) → (k j : ID) → Keys m → Keys (suc m)
front zero    k _        = tt
front (suc m) k (j , js) = frontC (sameID j k) m k j (front m k js)
frontC true  m k j js = j , js
frontC false m k j js = sink m k j js

-- The first key of the list comes first.
arrange : (m : Nat) → List ID → Keys m → Keys m
arrange m []       ws = ws
arrange m (k ∷ ks) ws = front m k (arrange m ks ws)

------------------------------------------------------------------------
-- 1. The same positions

listed : (m : Nat) → Keys m → List ID
listed zero    _        = []
listed (suc m) (k , ks) = k ∷ listed m ks

-- A one-to-one correspondence of the positions of each key
Same-keys : (m : Nat) → Keys m → Keys m → Set
Same-keys m ws vs = (i : ID) → i ∈ listed m ws ≅ i ∈ listed m vs

private
  under : {i k : ID} {xs ys : List ID} → i ∈ xs ≅ i ∈ ys → i ∈ (k ∷ xs) ≅ i ∈ (k ∷ ys)
  under f = id≅ ⊎≅ f

  exchange : {i h k : ID} {xs : List ID} → i ∈ (h ∷ k ∷ xs) ≅ i ∈ (k ∷ h ∷ xs)
  exchange = iso
    (λ { (inl p) → inr (inl p) ; (inr (inl p)) → inl p ; (inr (inr p)) → inr (inr p) })
    (λ { (inl p) → inr (inl p) ; (inr (inl p)) → inl p ; (inr (inr p)) → inr (inr p) })
    (λ { (inl p) → refl ; (inr (inl p)) → refl ; (inr (inr p)) → refl })
    (λ { (inl p) → refl ; (inr (inl p)) → refl ; (inr (inr p)) → refl })

  sink-same : (m : Nat) (k j : ID) (hs : Keys m) (i : ID) → i ∈ listed (suc m) (sink m k j hs) ≅ i ∈ (j ∷ listed m hs)
  sink-same zero    k j _        i = id≅
  sink-same (suc m) k j (h , hs) i = go (sameID h k)
    where
    go : (b : Bool) → i ∈ listed (suc (suc m)) (sinkC b m k j h hs) ≅ i ∈ (j ∷ h ∷ listed m hs)
    go true  = under (sink-same m k j hs i) ∘≅ exchange
    go false = id≅

front-same : (m : Nat) (k : ID) (ws : Keys m) → Same-keys m (front m k ws) ws
front-same zero    k _        i = id≅
front-same (suc m) k (j , js) i = go (sameID j k)
  where
  go : (b : Bool) → i ∈ listed (suc m) (frontC b m k j (front m k js)) ≅ i ∈ (j ∷ listed m js)
  go true  = under (front-same m k js i)
  go false = sink-same m k j (front m k js) i ∘≅ under (front-same m k js i)

arrange-same : (m : Nat) (ks : List ID) (ws : Keys m) → Same-keys m (arrange m ks ws) ws
arrange-same m []       ws i = id≅
arrange-same m (k ∷ ks) ws i = front-same m k (arrange m ks ws) i ∘≅ arrange-same m ks ws i

named-listed : (m : Nat) (ws : Keys m) (i : ID) → Named m ws i → i ∈ listed m ws
named-listed (suc m) (k , ks) i (inl _ , e) = inl e
named-listed (suc m) (k , ks) i (inr x , e) = inr (named-listed m ks i (x , e))

listed-named : (m : Nat) (ws : Keys m) (i : ID) → i ∈ listed m ws → Named m ws i
listed-named (suc m) (k , ks) i (inl e) = inl tt , e
listed-named (suc m) (k , ks) i (inr q) = let x , e = listed-named m ks i q in inr x , e

same-named : (m : Nat) (ws vs : Keys m) → Same-keys m ws vs → (i : ID) → Named m vs i → Named m ws i
same-named m ws vs s i n = listed-named m ws i (from (s i) (named-listed m vs i n))

------------------------------------------------------------------------
-- 2. The first open key

private
  First : (m : Nat) → ID → Keys m → Set
  First zero    k _       = ⊥
  First (suc m) k (h , _) = h ≡ k

  front-first : (m : Nat) (k : ID) (ws : Keys m) → Named m ws k → First m k (front m k ws)
  front-first (suc m) k (j , js) (x , e) = go (sameID j k) refl x e
    where
    sunk : (m : Nat) (hs : Keys m) → First m k hs → First (suc m) k (sink m k j hs)
    sunk zero    _        ()
    sunk (suc m) (h , hs) p = here (sameID h k) (trans (cong (λ h → sameID h k) p) (sameID-self k))
      where
      here : (b : Bool) → b ≡ true → First (suc (suc m)) k (sinkC b m k j h hs)
      here true  q = p
      here false ()
    go : (b : Bool) → sameID j k ≡ b → (x : Var (suc m)) → key-at (suc m) (j , js) x ≡ k → First (suc m) k (frontC b m k j (front m k js))
    go true  q x       e = sameID-sound j k q
    go false q (inl _) e with trans (sym q) (trans (cong (λ j → sameID j k) e) (sameID-self k))
    ... | ()
    go false q (inr x) e = sunk m (front m k js) (front-first m k js (x , e))

-- An open key that was moved to the front is the first open key.
front-open : (m : Nat) (k : ID) (ws : Keys m) (δ : Decisions) → Named m ws k → decided k δ ≡ nothing → first-open m (front m k ws) δ ≡ just k
front-open m k ws δ n u = go m (front m k ws) (front-first m k ws n)
  where
  go : (m : Nat) (vs : Keys m) → First m k vs → first-open m vs δ ≡ just k
  go zero    _        ()
  go (suc m) (h , hs) p = trans (cong (λ c → first-openC c m h hs δ) (trans (cong (λ h → decided h δ) p) u)) (cong just p)

-- Moving a key that was decided changes nothing.
front-shut : (m : Nat) (k : ID) (ws : Keys m) (δ : Decisions) (b : Bool) → decided k δ ≡ just b → first-open m (front m k ws) δ ≡ first-open m ws δ
front-shut zero    k _        δ b u = refl
front-shut (suc m) k (j , js) δ b u = go (sameID j k)
  where
  below : (c : Maybe Bool) (xs ys : Keys m) → first-open m xs δ ≡ first-open m ys δ → first-openC c m j xs δ ≡ first-openC c m j ys δ
  below (just _) xs ys e = e
  below nothing  xs ys e = refl
  sunk : (m : Nat) (hs : Keys m) → first-open (suc m) (sink m k j hs) δ ≡ first-open (suc m) (j , hs) δ
  sunk zero    _        = refl
  sunk (suc m) (h , hs) = here (sameID h k) refl
    where
    here : (c : Bool) → sameID h k ≡ c → first-open (suc (suc m)) (sinkC c m k j h hs) δ ≡ first-open (suc (suc m)) (j , h , hs) δ
    here false q = refl
    here true  q = trans past (trans (sunk m hs) (skip (decided j δ)))
      where
      gone : decided h δ ≡ just b
      gone = trans (cong (λ h → decided h δ) (sameID-sound h k q)) u
      past : first-open (suc (suc m)) (h , sink m k j hs) δ ≡ first-open (suc m) (sink m k j hs) δ
      past = cong (λ c → first-openC c (suc m) h (sink m k j hs) δ) gone
      skip : (c : Maybe Bool) → first-openC c m j hs δ ≡ first-openC c (suc m) j (h , hs) δ
      skip nothing  = refl
      skip (just _) = sym (cong (λ c → first-openC c m h hs δ) gone)
  go : (c : Bool) → first-open (suc m) (frontC c m k j (front m k js)) δ ≡ first-open (suc m) (j , js) δ
  go true  = below (decided j δ) _ _ (front-shut m k js δ b u)
  go false = trans (sunk m (front m k js)) (below (decided j δ) _ _ (front-shut m k js δ b u))
