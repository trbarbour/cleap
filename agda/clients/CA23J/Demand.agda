{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23J, what a tree asks of the order of a request. Each paid split demands that its key
-- comes before every other requested key that is open there. The order of the rows is literal
-- exactly if all demands are met. No order is chosen here.
module CA23J.Demand where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys ; Var)
open import CA18D.Word using (key-at ; shut ; sameID-self ; sameID-sound)
open import CA20C.Assign using (Named)
open import CA20C.Partition using (Covers ; CoversC)
open import CA20C.Order using (first-open ; first-openC)
open import CA21F.Paid using (Paid ; PaidC)

private variable
  A : Set

------------------------------------------------------------------------
-- Keys

private
  true≢false : true ≡ false → ⊥
  true≢false ()

different : (i j : ID) → sameID i j ≡ false → i ≡ j → ⊥
different i j q e = true≢false (trans (sym (trans (cong (λ k → sameID k j) e) (sameID-self j))) q)

same-key : (i j : ID) → Dec (i ≡ j)
same-key i j with sameID i j in q
... | true  = yes (sameID-sound i j q)
... | false = no (different i j q)

private
  apart : (i j : ID) → (i ≡ j → ⊥) → sameID i j ≡ false
  apart i j d with sameID i j in q
  ... | true  = ⊥-elim (d (sameID-sound i j q))
  ... | false = refl

  the : ID → Maybe ID → ID
  the j (just i) = i
  the j nothing  = j

  shut-open : (i : ID) (δ : Decisions) {b : Bool} → decided i δ ≡ just b → decided i δ ≡ nothing → ⊥
  shut-open i δ u v with trans (sym u) v
  ... | ()

------------------------------------------------------------------------
-- 1. The splits that the fuel pays for: each with the decisions there and its key

Reaches  : Nat → Decisions → Tree A → Decisions → ID → Set
ReachesC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Decisions → ID → Set
Reaches f δ (ret _)        ε i = ⊥
Reaches f δ fail           ε i = ⊥
Reaches f δ (choice k l r) ε i = ReachesC (decided k δ) f δ k l r ε i
ReachesC (just false) f       δ k l r ε i = Reaches f δ l ε i
ReachesC (just true)  f       δ k l r ε i = Reaches f δ r ε i
ReachesC nothing      zero    δ k l r ε i = ⊥
ReachesC nothing      (suc f) δ k l r ε i = ((ε ≡ δ) × (i ≡ k)) ⊎ (Reaches f ((k , false) ∷ δ) l ε i ⊎ Reaches f ((k , true) ∷ δ) r ε i)

reaches-open : (f : Nat) (δ : Decisions) (t : Tree A) (ε : Decisions) (i : ID) → Reaches f δ t ε i → decided i ε ≡ nothing
reaches-open f δ (choice k l r) ε i = go (decided k δ) refl f
  where
  go : (c : Maybe Bool) → decided k δ ≡ c → (f : Nat) → ReachesC c f δ k l r ε i → decided i ε ≡ nothing
  go (just false) u f       p             = reaches-open f δ l ε i p
  go (just true)  u f       p             = reaches-open f δ r ε i p
  go nothing      u zero    ()
  go nothing      u (suc f) (inl (e , q)) = trans (cong (λ δ → decided i δ) e) (trans (cong (λ i → decided i δ) q) u)
  go nothing      u (suc f) (inr (inl p)) = reaches-open f _ l ε i p
  go nothing      u (suc f) (inr (inr p)) = reaches-open f _ r ε i p

-- A request that covers the tree names the keys of all these splits.
reaches-named : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (ε : Decisions) (i : ID) → Reaches f δ t ε i → Named m ws i
reaches-named m ws f δ (choice k l r) h ε i = go (decided k δ) f h
  where
  go : (c : Maybe Bool) (f : Nat) → CoversC c m ws δ k l r → ReachesC c f δ k l r ε i → Named m ws i
  go (just false) f       h           p             = reaches-named m ws f δ l h ε i p
  go (just true)  f       h           p             = reaches-named m ws f δ r h ε i p
  go nothing      zero    h           ()
  go nothing      (suc f) (n , g , h) (inl (e , q)) = subst (Named m ws) (sym q) n
  go nothing      (suc f) (n , g , h) (inr (inl p)) = reaches-named m ws f _ l g ε i p
  go nothing      (suc f) (n , g , h) (inr (inr p)) = reaches-named m ws f _ r h ε i p

------------------------------------------------------------------------
-- 2. CA21F's condition, split by split

paid-first : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Paid m ws f δ t → (ε : Decisions) (i : ID) → Reaches f δ t ε i → first-open m ws ε ≡ just i
paid-first m ws f δ (choice k l r) h ε i = go (decided k δ) f h
  where
  go : (c : Maybe Bool) (f : Nat) → PaidC c m ws f δ k l r → ReachesC c f δ k l r ε i → first-open m ws ε ≡ just i
  go (just false) f       h           p             = paid-first m ws f δ l h ε i p
  go (just true)  f       h           p             = paid-first m ws f δ r h ε i p
  go nothing      zero    h           ()
  go nothing      (suc f) (o , g , h) (inl (e , q)) = trans (cong (first-open m ws) e) (trans o (cong just (sym q)))
  go nothing      (suc f) (o , g , h) (inr (inl p)) = paid-first m ws f _ l g ε i p
  go nothing      (suc f) (o , g , h) (inr (inr p)) = paid-first m ws f _ r h ε i p

first-paid : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → ((ε : Decisions) (i : ID) → Reaches f δ t ε i → first-open m ws ε ≡ just i) → Paid m ws f δ t
first-paid m ws f δ (ret _)        h = tt
first-paid m ws f δ fail           h = tt
first-paid m ws f δ (choice k l r) h = go (decided k δ) f h
  where
  go : (c : Maybe Bool) (f : Nat) → ((ε : Decisions) (i : ID) → ReachesC c f δ k l r ε i → first-open m ws ε ≡ just i) → PaidC c m ws f δ k l r
  go (just false) f       h = first-paid m ws f δ l h
  go (just true)  f       h = first-paid m ws f δ r h
  go nothing      zero    h = tt
  go nothing      (suc f) h = h δ k (inl (refl , refl)) , first-paid m ws f _ l (λ ε i p → h ε i (inr (inl p))) , first-paid m ws f _ r (λ ε i p → h ε i (inr (inr p)))

------------------------------------------------------------------------
-- 3. Demands on the order

-- `i` stands somewhere before the first `j`, if `j` is there at all.
Before  : (m : Nat) → Keys m → ID → ID → Set
BeforeC : Bool → Bool → (m : Nat) → Keys m → ID → ID → Set
Before zero    _        i j = ⊤
Before (suc m) (k , ks) i j = BeforeC (sameID k i) (sameID k j) m ks i j
BeforeC true  _     m ks i j = ⊤
BeforeC false true  m ks i j = ⊥
BeforeC false false m ks i j = Before m ks i j

not-both : (m : Nat) (ws : Keys m) (i j : ID) → Named m ws i → (i ≡ j → ⊥) → Before m ws i j → Before m ws j i → ⊥
not-both (suc m) (k , ks) i j (x , e) d p q = go (sameID k i) (sameID k j) refl refl x e p q
  where
  go : (a b : Bool) → sameID k i ≡ a → sameID k j ≡ b → (x : Var (suc m)) → key-at (suc m) (k , ks) x ≡ i → BeforeC a b m ks i j → BeforeC b a m ks j i → ⊥
  go true  true  s t x       e p q = d (trans (sym (sameID-sound k i s)) (sameID-sound k j t))
  go true  false s t x       e p ()
  go false true  s t x       e () q
  go false false s t (inl _) e p q = different k i s e
  go false false s t (inr x) e p q = not-both m ks i j (x , e) d p q

-- The keys `K` are those of the request, in whatever order.
Demand : (ID → Set) → Nat → Decisions → Tree A → ID → ID → Set
Demand K f δ t i j = Σ Decisions λ ε → Reaches f δ t ε i × ((decided j ε ≡ nothing) × (K j × (i ≡ j → ⊥)))

Meets : (m : Nat) → Keys m → Nat → Decisions → Tree A → Set
Meets m ws f δ t = (i j : ID) → Demand (Named m ws) f δ t i j → Before m ws i j

private
  first-before : (m : Nat) (ws : Keys m) (ε : Decisions) (i j : ID) → first-open m ws ε ≡ just i → decided j ε ≡ nothing → Before m ws i j
  first-before (suc m) (k , ks) ε i j o v = go (decided k ε) refl o (sameID k i) (sameID k j) refl refl
    where
    go : (c : Maybe Bool) → decided k ε ≡ c → first-openC c m k ks ε ≡ just i → (a b : Bool) → sameID k i ≡ a → sameID k j ≡ b → BeforeC a b m ks i j
    go c        u o true  b     s q = tt
    go nothing  u o false b     s q = ⊥-elim (different k i s (cong (the k) o))
    go (just _) u o false true  s q = ⊥-elim (shut-open k ε u (trans (cong (λ k → decided k ε) (sameID-sound k j q)) v))
    go (just _) u o false false s q = first-before m ks ε i j o v

  before-first : (m : Nat) (ws : Keys m) (ε : Decisions) (i : ID) → Named m ws i → decided i ε ≡ nothing
               → ((j : ID) → Named m ws j → decided j ε ≡ nothing → (i ≡ j → ⊥) → Before m ws i j) → first-open m ws ε ≡ just i
  before-first (suc m) (k , ks) ε i (x , e) v h = go (decided k ε) refl
    where
    later : {b : Bool} → decided k ε ≡ just b → (x : Var (suc m)) → key-at (suc m) (k , ks) x ≡ i → Named m ks i
    later u (inl _) e = ⊥-elim (shut-open k ε u (trans (cong (λ k → decided k ε) e) v))
    later u (inr x) e = x , e
    inside : (j : ID) (a b : Bool) → a ≡ false → BeforeC a b m ks i j → Before m ks i j
    inside j false false e p = p
    inside j false true  e ()
    inside j true  b     () p
    hidden : (a b : Bool) → a ≡ false → b ≡ true → BeforeC a b m ks i k → ⊥
    hidden false true  e q ()
    hidden false false e () p
    hidden true  b     () q p
    go : (c : Maybe Bool) → decided k ε ≡ c → first-openC c m k ks ε ≡ just i
    go (just _) u = before-first m ks ε i (later u x e) v λ j n w d →
      inside j (sameID k i) (sameID k j) (apart k i λ q → shut-open k ε u (trans (cong (λ k → decided k ε) q) v)) (h j (inr (fst n) , snd n) w d)
    go nothing  u with same-key k i
    ... | yes q = cong just q
    ... | no d  = ⊥-elim (hidden (sameID k i) (sameID k k) (apart k i d) (sameID-self k) (h k (inl tt , refl) u λ q → d (sym q)))

-- All demands are met exactly if CA21F's condition holds.
paid-meets : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Paid m ws f δ t → Meets m ws f δ t
paid-meets m ws f δ t h i j (ε , p , v , n , d) = first-before m ws ε i j (paid-first m ws f δ t h ε i p) v

meets-paid : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Meets m ws f δ t → Paid m ws f δ t
meets-paid m ws f δ t c h = first-paid m ws f δ t λ ε i p → before-first m ws ε i (reaches-named m ws f δ t c ε i p) (reaches-open f δ t ε i p)
  λ j n v d → h i j (ε , p , v , n , d)

------------------------------------------------------------------------
-- 4. The obstruction: two paid splits with the same keys decided and different keys drawn.
-- Each key is open at the other split, so each must come before the other.

Opposed : (Decisions → ID → Set) → Set
Opposed R = Σ (Decisions × ID) λ p → Σ (Decisions × ID) λ q → (R (fst p) (snd p) × R (fst q) (snd q)) × (((k : ID) → shut (fst p) k ≡ shut (fst q) k) × (snd p ≡ snd q → ⊥))

private
  still-open : (i : ID) (δ ε : Decisions) → shut δ i ≡ shut ε i → decided i δ ≡ nothing → decided i ε ≡ nothing
  still-open i δ ε e u with decided i δ | decided i ε
  still-open i δ ε e  u  | nothing | nothing = refl
  still-open i δ ε () u  | nothing | just _
  still-open i δ ε e  () | just _  | _

  first-same : (m : Nat) (ws : Keys m) (δ ε : Decisions) → ((k : ID) → shut δ k ≡ shut ε k) → first-open m ws δ ≡ first-open m ws ε
  first-same zero    _        δ ε e = refl
  first-same (suc m) (k , ks) δ ε e with decided k δ | decided k ε | e k
  ... | just _  | just _  | _ = first-same m ks δ ε e
  ... | nothing | nothing | _ = refl
  ... | just _  | nothing | ()
  ... | nothing | just _  | ()

two-demands : (K : ID → Set) (f : Nat) (δ : Decisions) (t : Tree A) (o : Opposed (Reaches f δ t)) → K (snd (fst o)) → K (snd (fst (snd o)))
            → Demand K f δ t (snd (fst o)) (snd (fst (snd o))) × Demand K f δ t (snd (fst (snd o))) (snd (fst o))
two-demands K f δ t ((ε , i) , (ζ , j) , (p , q) , e , d) ki kj =
  (ε , p , still-open j ζ ε (sym (e j)) (reaches-open f δ t ζ j q) , kj , d) , (ζ , q , still-open i ε ζ (e i) (reaches-open f δ t ε i p) , ki , λ h → d (sym h))

-- Then no request at all is in order: of any length, with any keys, repeated or not.
never-paid : (f : Nat) (δ : Decisions) (t : Tree A) → Opposed (Reaches f δ t) → (m : Nat) (ws : Keys m) → Paid m ws f δ t → ⊥
never-paid f δ t ((ε , i) , (ζ , j) , (p , q) , e , d) m ws h =
  d (cong (the i) (trans (sym (paid-first m ws f δ t h ε i p)) (trans (first-same m ws ε ζ e) (paid-first m ws f δ t h ζ j q))))
