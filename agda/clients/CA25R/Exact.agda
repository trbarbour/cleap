{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25R, the theorems. The pass with the powers gives CA24Q's page, and so CA23E's new
-- position for each row. No row leaves the page exactly if the page holds the same assignments
-- as before. The order is another question: with both, no row moves at all. The request covers
-- the tree.
module CA25R.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA18D.Word using (need ; length ; known ; shut ; open-keysC)
open import CA20C.Ends using (End)
open import CA20C.Assign using (assigned ; fateC)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21G.Position using (two^ ; block ; index ; rank-of ; rank-ofC ; place-at ; selected ; only-if)
open import CA21G.Exact using (select-rank)
open import CA23E.Carry using (carry ; carry-back)
open import CA23E.Moved using (forward ; backward ; carry-below ; back-below ; there-and-back ; back-and-there)
open import CA23E.Numbers using (below-add)
open import CA23H.Exact using (one-by-one ; one-by-oneC ; halves-step ; drawn ; stepped)
open import CA23H.Page using (halves)
open import CA24Q.Exact using (batched)
open import CA24Q.Interval using (interval-kept)
open import CA24Q.Refine
open import CA25R.Decide
open import CA25R.Rank
open import CA25R.Window hiding (all-taken)

private variable
  A B : Set

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  map-same : (g h : A → B) → ((x : A) → g x ≡ h x) → (xs : List A) → map g xs ≡ map h xs
  map-same g h e []       = refl
  map-same g h e (x ∷ xs) = trans (cong (_∷ map g xs) (e x)) (cong (h x ∷_) (map-same g h e xs))

  -- An open key takes the first size, and both sides have the same ones left.
  sizes : (n : Nat) {k k′ : Nat} → n ≡ suc k → n ≡ suc k′ → (halves n ≡ two^ k ∷ halves k) × (halves k ≡ halves k′)
  sizes n {k} p q = trans (cong halves p) (halves-step k) , cong halves (cong (_- 1) (trans (sym p) q))

------------------------------------------------------------------------
-- 1. The powers give the landed numbers.

row-number-exact : (m : Nat) (δ : Decisions) (ws : Keys m) (ρ : Bits m) → row-number m δ ws (halves (need m δ ws)) ρ ≡ index m δ ws ρ
row-number-exact zero    δ _        _       = refl
row-number-exact (suc m) δ (i , is) (b , ρ) = trans (go (decided i δ) refl b) refl
  where
  go : (c : Maybe Bool) → decided i δ ≡ c → (b : Bool) → row-numberC c m δ i is (halves (need (suc m) δ (i , is))) b ρ ≡ CA21G.Position.indexC c m δ i is b ρ
  go (just _) u b = trans (cong (λ k → row-number m δ is (halves k) ρ) (cong (λ c → length (open-keysC (known c) m (shut δ) i is)) u)) (row-number-exact m δ is ρ)
  go nothing  u b = let p , q = sizes (need (suc m) δ (i , is)) (stepped m δ i is false u) (stepped m δ i is true u) in
    trans (cong (λ ss → row-numberC nothing m δ i is ss b ρ) p) (by q b)
    where
    by : halves (need m ((i , false) ∷ δ) is) ≡ halves (need m ((i , true) ∷ δ) is) → (b : Bool)
       → row-numberC nothing m δ i is (block m ((i , false) ∷ δ) is ∷ halves (need m ((i , false) ∷ δ) is)) b ρ ≡ CA21G.Position.indexC nothing m δ i is b ρ
    by q false = row-number-exact m _ is ρ
    by q true  = cong (block m ((i , false) ∷ δ) is +_) (trans (cong (λ ss → row-number m _ is ss ρ) q) (row-number-exact m _ is ρ))

module _ (m : Nat) (ws : Keys m) where

  private
    hs : Decisions → List Nat
    hs δ = halves (need m δ ws)

  rank-exact : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (ρ : Bits m) → rank α m ws f δ t (hs δ) ρ ≡ rank-of α m ws f δ t ρ
  rankC-exact : (α : ID → Bool) (c : Maybe Bool) (f : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ c → CoversC c m ws δ i l r → (ρ : Bits m)
              → rankC α c m ws f δ i l r (hs δ) ρ ≡ rank-ofC α c m ws f δ i l r ρ
  rank-exact α f δ (ret _)        h ρ = row-number-exact m δ ws ρ
  rank-exact α f δ fail           h ρ = row-number-exact m δ ws ρ
  rank-exact α f δ (choice i l r) h ρ = rankC-exact α (decided i δ) f δ i l r refl h ρ
  rankC-exact α (just false) f       δ i l r u h ρ = rank-exact α f δ l h ρ
  rankC-exact α (just true)  f       δ i l r u h ρ = rank-exact α f δ r h ρ
  rankC-exact α nothing      zero    δ i l r u h ρ = row-number-exact m δ ws ρ
  rankC-exact α nothing      (suc f) δ i l r u (n , p , q) ρ = let e , e′ = sizes (need m δ ws) (drawn m ws δ i false n u) (drawn m ws δ i true n u) in
    trans (cong (λ ss → rankC α nothing m ws (suc f) δ i l r ss ρ) e) (by (α i) e′)
    where
    s = block m ((i , false) ∷ δ) ws
    by : (b : Bool) → hs ((i , false) ∷ δ) ≡ hs ((i , true) ∷ δ) → rank-in α b m ws f δ i l r s (hs ((i , false) ∷ δ)) ρ ≡ CA21G.Position.rank-in α b m ws f δ i l r ρ
    by false e = rank-exact α f _ l p ρ
    by true  e = cong (s +_) (trans (cong (λ ss → rank α m ws f _ r ss ρ) e) (rank-exact α f _ r q ρ))

  goes-exact : (len f g : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (off : Nat) → goes len m ws f g δ t (hs δ) off ≡ moved len m ws f g δ t off
  goes-exact zero      f g δ t              h off = refl
  goes-exact (suc len) f g δ (ret v)        h off = refl
  goes-exact (suc len) f g δ fail           h off = refl
  goes-exact (suc len) f g δ (choice i l r) h off = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → goesC c (suc len) m ws f g δ i l r (hs δ) off ≡ movedC c (suc len) m ws f g δ i l r off
    go (just false) u f       h = goes-exact (suc len) f g δ l h off
    go (just true)  u f       h = goes-exact (suc len) f g δ r h off
    go nothing      u zero    h = map-same _ _ (λ ρ → cong (λ k → k , ρ , fateC (assigned m ws δ ρ) nothing g δ i l r) (rankC-exact (assigned m ws δ ρ) nothing g δ i l r u h ρ)) (own-rows (suc len) m ws δ off)
    go nothing      u (suc f) (n , p , q) = let e , e′ = sizes (need m δ ws) (drawn m ws δ i false n u) (drawn m ws δ i true n u) in
      trans (cong (λ ss → goesC nothing (suc len) m ws (suc f) g δ i l r ss off) e) (by (off < s) e′)
      where
      s = block m ((i , false) ∷ δ) ws
      right : (k o : Nat) → hs ((i , false) ∷ δ) ≡ hs ((i , true) ∷ δ) → goes k m ws f g ((i , true) ∷ δ) r (hs ((i , false) ∷ δ)) o ≡ moved k m ws f g ((i , true) ∷ δ) r o
      right k o e = trans (cong (λ ss → goes k m ws f g _ r ss o) e) (goes-exact k f g _ r q o)
      by : (b : Bool) → hs ((i , false) ∷ δ) ≡ hs ((i , true) ∷ δ) → goes-in b (suc len) m ws f g δ i l r s (hs ((i , false) ∷ δ)) off ≡ moved-in b (suc len) m ws f g δ i l r s off
      by true  e = two (cong (map _) (goes-exact (suc len) f g _ l p off)) (cong (map _) (right (suc len - (s - off)) 0 e))
      by false e = cong (map _) (right (suc len) (off - s) e)

------------------------------------------------------------------------
-- 2. A page, before and after

module _ (m : Nat) (ws : Keys m) (f g : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    N = block m δ ws
    to-new = carry m ws f g δ t

  gone-exact : (off len : Nat) → gone m ws f g δ t off len ≡ refined m ws f g δ t off len
  gone-exact off len = goes-exact m ws len f g δ t h off

  private
    firsts : (b : Nat → Bool) (p : Nat → Moved m A) (off len : Nat) → map fst (one-by-one (λ k → only-if (b k) (p k)) off len) ≡ one-by-one (λ k → only-if (b k) (fst (p k))) off len
    firsts b p off zero      = refl
    firsts b p off (suc len) = go (b off)
      where
      go : (c : Bool) → map fst (one-by-oneC (only-if c (p off)) (λ k → only-if (b k) (p k)) off len) ≡ one-by-oneC (only-if c (fst (p off))) (λ k → only-if (b k) (fst (p k))) off len
      go true  = cong (fst (p off) ∷_) (firsts b p (suc off) len)
      go false = refl

  positions-exact : (off len : Nat) → new-positions m ws f g δ t off len ≡ images N to-new off len
  positions-exact off len = trans (cong (map fst) (trans (gone-exact off len) (batched m ws f g δ t h off len))) (firsts (_< N) (carried-place m ws f g δ t) off len)

  private
    below : (k : Nat) → (k < N) ≡ true → (to-new k < N) ≡ true
    below = carry-below m ws f g δ t h

    once : (k k′ : Nat) → (k < N) ≡ true → (k′ < N) ≡ true → to-new k ≡ to-new k′ → k ≡ k′
    once k k′ a b q = trans (sym (there-and-back m ws f g δ t h k a)) (trans (cong (carry-back m ws f g δ t) q) (there-and-back m ws f g δ t h k′ b))

    given : {X : Set} (b : Bool) (x : X) {y : X} → only-if b x ≡ just y → (b ≡ true) × (x ≡ y)
    given true x {y} e = refl , cong (λ { (just z) → z ; nothing → x }) e

    reach : (off len k : Nat) → On N to-new off len k → (P : Nat → Set) → ((x : Nat) → (x < len) ≡ true → ((off + x) < N) ≡ true → P (off + x)) → P k
    reach off len k o P q = let x , p , a = member N to-new off len k o in subst P p (q x a (trans (cong (_< N) p) (fst o)))

  -- Number by number: on the page before if and only if on the same page now
  SameNumbers : (off len : Nat) → Set
  SameNumbers off len = (k : Nat) → (k < N) ≡ true → inside off len (to-new k) ≡ inside off len k

  -- Exact: the answer is `nothing` if and only if the page holds the same assignments.
  leaves-kept : (off len : Nat) → leaves m ws f g δ t off len ≡ nothing → SameNumbers off len
  leaves-kept off len = go (keeps-interval m ws f δ t off len) refl
    where
    go : (b : Bool) → keeps-interval m ws f δ t off len ≡ b → leaves-by b m ws f g δ t off len ≡ nothing → SameNumbers off len
    go true  o e = interval-kept m ws f g δ t h off len o
    go false o e = stays-kept N to-new below once off len λ k p → reach off len k p (λ k → inside off len (to-new k) ≡ true)
      (leaver-none N to-new off len off len (trans (cong (leaver off len off) (sym (positions-exact off len))) e))

  private
    kept-reads : (off len : Nat) → SameNumbers off len → leaver off len off (new-positions m ws f g δ t off len) ≡ nothing
    kept-reads off len q = trans (cong (leaver off len off) (positions-exact off len)) (leaver-all N to-new off len off len λ x a b → kept-stays N to-new below once off len q (off + x) (is-member N to-new off len x b a))

  kept-leaves : (off len : Nat) → SameNumbers off len → leaves m ws f g δ t off len ≡ nothing
  kept-leaves off len q = go (keeps-interval m ws f δ t off len)
    where
    go : (b : Bool) → leaves-by b m ws f g δ t off len ≡ nothing
    go true  = refl
    go false = kept-reads off len q

  -- One pass gives both answers. Clean bounds only save the work.
  judge-exact : (off len : Nat) → judge m ws f g δ t off len ≡ (leaves m ws f g δ t off len , in-order m ws f g δ t off len)
  judge-exact off len = cong (_, in-order m ws f g δ t off len) (go (keeps-interval m ws f δ t off len) refl)
    where
    go : (b : Bool) → keeps-interval m ws f δ t off len ≡ b → leaver off len off (new-positions m ws f g δ t off len) ≡ leaves-by b m ws f g δ t off len
    go true  o = kept-reads off len (interval-kept m ws f g δ t h off len o)
    go false o = refl

  -- The row that is named was on the page, and is outside now.
  leaves-named : (off len k j : Nat) → leaves m ws f g δ t off len ≡ just (k , j) → ((k < N) ≡ true) × ((inside off len k ≡ true) × ((to-new k ≡ j) × (inside off len j ≡ false)))
  leaves-named off len k j = go (keeps-interval m ws f δ t off len)
    where
    go : (b : Bool) → leaves-by b m ws f g δ t off len ≡ just (k , j) → ((k < N) ≡ true) × ((inside off len k ≡ true) × ((to-new k ≡ j) × (inside off len j ≡ false)))
    go false e = let (a , b) , r = leaver-some N to-new off len off len k j (trans (cong (leaver off len off) (sym (positions-exact off len))) e) in a , b , r

  ----------------------------------------------------------------------
  -- 3. The same in terms of assignments

  -- `ρ` stands on the page, at this fuel.
  Shown : (fuel off len : Nat) → Bits m → Set
  Shown fuel off len ρ = Σ Nat λ k → Σ (End A) λ e → (selected m ws fuel δ t k ≡ just (ρ , e)) × (inside off len k ≡ true)

  private
    here : (k : Nat) → (k < N) ≡ true → selected m ws f δ t k ≡ just (place-at m ws f δ t k)
    here k e = cong (λ b → only-if b (place-at m ws f δ t k)) e

  still-shown : (off len : Nat) → leaves m ws f g δ t off len ≡ nothing → (ρ : Bits m) → Shown f off len ρ → Shown (f + g) off len ρ
  still-shown off len q ρ (k , e , s , i) = to-new k , _ , forward m ws f g δ t h k ρ e s , trans (leaves-kept off len q k (fst (given (k < N) _ s))) i

  none-new : (off len : Nat) → leaves m ws f g δ t off len ≡ nothing → (ρ : Bits m) → Shown (f + g) off len ρ → Shown f off len ρ
  none-new off len q ρ (j , e , s , i) = k , _ , backward m ws f g δ t h j ρ e s , trans (sym (leaves-kept off len q k (back-below m ws f g δ t h j b))) (trans (cong (inside off len) (back-and-there m ws f g δ t h j b)) i)
    where
    b = fst (given (j < N) _ s)
    k = carry-back m ws f g δ t j

  -- If every assignment of the page is still there, then no row leaves it.
  shown-leaves : (off len : Nat) → ((ρ : Bits m) → Shown f off len ρ → Shown (f + g) off len ρ) → leaves m ws f g δ t off len ≡ nothing
  shown-leaves off len q = kept-leaves off len (stays-kept N to-new below once off len stay)
    where
    one : {a b : Nat} → just a ≡ just b → a ≡ b
    one {a} r = cong (λ { (just x) → x ; nothing → a }) r
    stay : (k : Nat) → On N to-new off len k → inside off len (to-new k) ≡ true
    stay k (b , i) = let ρ = fst (place-at m ws f δ t k) ; j , e , s , i′ = q ρ (k , _ , here k b , i) in
      trans (cong (inside off len) (one (trans (sym (select-rank m ws (f + g) δ t h (to-new k) ρ _ (forward m ws f g δ t h k ρ _ (here k b)))) (select-rank m ws (f + g) δ t h j ρ e s)))) i′

  ----------------------------------------------------------------------
  -- 4. The order, apart from that

  SameOrder : (off len : Nat) → Set
  SameOrder off len = (k k′ : Nat) → On N to-new off len k → On N to-new off len k′ → (k < k′) ≡ true → (to-new k < to-new k′) ≡ true

  order-kept : (off len : Nat) → in-order m ws f g δ t off len ≡ true → SameOrder off len
  order-kept off len r k k′ o o′ l = let x , p , a = member N to-new off len k o ; y , p′ , a′ = member N to-new off len k′ o′ in
    subst (λ k → (to-new k < to-new k′) ≡ true) p (subst (λ k′ → (to-new (off + x) < to-new k′) ≡ true) p′
      (rising-pairs N to-new 0 off len (trans (cong (rising 0) (sym (positions-exact off len))) r) x y
        (trans (sym (below-add off y x)) (trans (cong (_< (off + y)) p) (trans (cong (k <_) p′) l))) a′ (trans (cong (_< N) p′) (fst o′))))

  kept-order : (off len : Nat) → SameOrder off len → in-order m ws f g δ t off len ≡ true
  kept-order off len q = trans (cong (rising 0) (positions-exact off len)) (pairs-rising N to-new 0 off len (λ x _ _ → least (to-new (off + x)))
    λ x y l a b → q (off + x) (off + y) (is-member N to-new off len x (chain (off + x) (off + y) N (trans (below-add off y x) l) b) (chain x y len l a)) (is-member N to-new off len y b a)
      (trans (below-add off y x) l))
    where
    least : (k : Nat) → (k < 0) ≡ false
    least zero    = refl
    least (suc _) = refl
    chain : (a b d : Nat) → (a < b) ≡ true → (b < d) ≡ true → (a < d) ≡ true
    chain zero    zero    d       () q
    chain (suc a) zero    d       () q
    chain a       (suc b) zero    p  ()
    chain zero    (suc b) (suc d) p  q = refl
    chain (suc a) (suc b) (suc d) p  q = chain a b d p q

  -- With both, each row of the page keeps its number, and the other way round.
  neither-moves : (off len : Nat) → leaves m ws f g δ t off len ≡ nothing → in-order m ws f g δ t off len ≡ true → (k : Nat) → (k < N) ≡ true → inside off len k ≡ true → to-new k ≡ k
  neither-moves off len q r k b i = fixed N to-new below off len (λ k o → trans (leaves-kept off len q k (fst o)) (snd o)) (trans (cong (rising 0) (sym (positions-exact off len))) r) k (b , i)

  unmoved-both : (off len : Nat) → ((k : Nat) → (k < N) ≡ true → inside off len k ≡ true → to-new k ≡ k) → (leaves m ws f g δ t off len ≡ nothing) × (in-order m ws f g δ t off len ≡ true)
  unmoved-both off len q = kept-leaves off len (stays-kept N to-new below once off len λ k o → trans (cong (inside off len) (q k (fst o) (snd o))) (snd o))
    , kept-order off len λ k k′ o o′ l → trans (cong (_< to-new k′) (q k (fst o) (snd o))) (trans (cong (k <_) (q k′ (fst o′) (snd o′))) l)
