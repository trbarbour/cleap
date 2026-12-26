{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23J, the choice. After the same number of draws, the same keys must have been drawn
-- on all paths, and all splits that are paid for there must be on one key. So the tree gives
-- the order from the root down, or two splits that no order can serve. The answer carries
-- its evidence.
module CA23J.Choose where

open import Kics.Base
open import Kics.Bag using (yes ; no ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; sameID ; decided)
open import CA14C.Program using (Keys)
open import CA18D.Word using (shut ; shut-more ; sameID-self ; sameID-sound)
open import CA20C.Assign using (Named)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (Covers ; CoversC)
open import CA20C.Order using (assignments ; by-path)
open import CA21F.Paid using (Paid ; PaidC)
open import CA21F.Exact using (sufficient ; necessary ; less-fuel)
open import CA23J.Demand
open import CA23J.Front

private variable
  A : Set

------------------------------------------------------------------------
-- 1. A list of keys that the paid splits follow: the first draw of a path is on the first key

Follows  : List ID → Nat → Decisions → Tree A → Set
FollowsC : Maybe Bool → List ID → Nat → Decisions → ID → Tree A → Tree A → Set
Next     : List ID → Nat → Decisions → ID → Tree A → Tree A → Set
Follows ks f δ (ret _)        = ⊤
Follows ks f δ fail           = ⊤
Follows ks f δ (choice i l r) = FollowsC (decided i δ) ks f δ i l r
FollowsC (just false) ks f       δ i l r = Follows ks f δ l
FollowsC (just true)  ks f       δ i l r = Follows ks f δ r
FollowsC nothing      ks zero    δ i l r = ⊤
FollowsC nothing      ks (suc f) δ i l r = Next ks f δ i l r
Next []       f δ i l r = ⊥
Next (k ∷ ks) f δ i l r = (k ≡ i) × (Follows ks f ((i , false) ∷ δ) l × Follows ks f ((i , true) ∷ δ) r)

-- The second list goes on where the first one ends.
Extends : List ID → List ID → Set
Extends []       zs       = ⊤
Extends (k ∷ ks) []       = ⊥
Extends (k ∷ ks) (z ∷ zs) = (k ≡ z) × Extends ks zs

private
  extends-self : (ks : List ID) → Extends ks ks
  extends-self []       = tt
  extends-self (k ∷ ks) = refl , extends-self ks

  follows-more : (ks zs : List ID) → Extends ks zs → (f : Nat) (δ : Decisions) (t : Tree A) → Follows ks f δ t → Follows zs f δ t
  follows-more ks zs x f δ (ret _)        h = tt
  follows-more ks zs x f δ fail           h = tt
  follows-more {A} ks zs x f δ (choice i l r) h = go (decided i δ) f h
    where
    go : (c : Maybe Bool) (f : Nat) → FollowsC c ks f δ i l r → FollowsC c zs f δ i l r
    go (just false) f       h = follows-more ks zs x f δ l h
    go (just true)  f       h = follows-more ks zs x f δ r h
    go nothing      zero    h = tt
    go nothing      (suc f) h = longer ks zs x h
      where
      longer : (ks zs : List ID) → Extends ks zs → Next ks f δ i l r → Next zs f δ i l r
      longer (k ∷ ks) (z ∷ zs) (e , x) (q , g , h) = trans (sym e) q , follows-more ks zs x f _ l g , follows-more ks zs x f _ r h

------------------------------------------------------------------------
-- 2. Where the keys of the list come from: each is drawn at a paid split at which the keys
-- before it, and no others, have been drawn.

Drawn : (Decisions → ID → Set) → (ID → Bool) → ID → Set
Drawn R s k = Σ Decisions λ ε → R ε k × ((j : ID) → shut ε j ≡ s j)

with-key : ID → (ID → Bool) → ID → Bool
with-key i s j = sameID j i || s j

Seen : (Decisions → ID → Set) → (ID → Bool) → List ID → Set
Seen R s []       = ⊤
Seen R s (k ∷ ks) = Drawn R s k × Seen R (with-key k s) ks

private
  seen-in : (R Q : Decisions → ID → Set) → ((ε : Decisions) (i : ID) → R ε i → Q ε i) → (s : ID → Bool) (ks : List ID) → Seen R s ks → Seen Q s ks
  seen-in R Q g s []       h                 = tt
  seen-in R Q g s (k ∷ ks) ((ε , p , e) , h) = (ε , g ε k p , e) , seen-in R Q g (with-key k s) ks h

  opposed-in : (R Q : Decisions → ID → Set) → ((ε : Decisions) (i : ID) → R ε i → Q ε i) → Opposed R → Opposed Q
  opposed-in R Q g (p , q , (a , b) , h) = p , q , (g (fst p) (snd p) a , g (fst q) (snd q) b) , h

-- Two lists go together, or they part at two opposed splits.
joined : (R : Decisions → ID → Set) (s : ID → Bool) (ks js : List ID) → Seen R s ks → Seen R s js
       → (Σ (List ID) λ zs → (Extends ks zs × Extends js zs) × Seen R s zs) ⊎ Opposed R
joined R s []       js       g h = inl (js , (tt , extends-self js) , h)
joined R s (k ∷ ks) []       g h = inl (k ∷ ks , (extends-self (k ∷ ks) , tt) , g)
joined R s (k ∷ ks) (j ∷ js) ((ε , p , a) , g) ((ζ , q , b) , h) with same-key k j
... | no d  = inr ((ε , k) , (ζ , j) , (p , q) , (λ i → trans (a i) (sym (b i))) , d)
... | yes e with joined R (with-key k s) ks js g (subst (λ j → Seen R (with-key j s) js) (sym e) h)
...   | inr o                 = inr o
...   | inl (zs , (x , y) , z) = inl (k ∷ zs , ((refl , x) , (sym e , y)) , (ε , p , a) , z)

Found : (R : Decisions → ID → Set) → (ID → Bool) → (List ID → Set) → Set
Found R s F = (Σ (List ID) λ ks → F ks × Seen R s ks) ⊎ Opposed R

levels : (f : Nat) (δ : Decisions) (t : Tree A) (s : ID → Bool) → ((j : ID) → shut δ j ≡ s j) → Found (Reaches f δ t) s (λ ks → Follows ks f δ t)
levels f δ (ret _)        s e = inl ([] , tt , tt)
levels f δ fail           s e = inl ([] , tt , tt)
levels {A} f δ (choice i l r) s e = go (decided i δ) f
  where
  go : (c : Maybe Bool) (f : Nat) → Found (ReachesC c f δ i l r) s (λ ks → FollowsC c ks f δ i l r)
  go (just false) f       = levels f δ l s e
  go (just true)  f       = levels f δ r s e
  go nothing      zero    = inl ([] , tt , tt)
  go nothing      (suc f) = both (levels f ((i , false) ∷ δ) l (with-key i s) (after false)) (levels f ((i , true) ∷ δ) r (with-key i s) (after true))
    where
    Q = ReachesC nothing (suc f) δ i l r
    after : (b : Bool) (j : ID) → shut ((i , b) ∷ δ) j ≡ with-key i s j
    after b j = trans (shut-more i b δ j) (cong (sameID j i ||_) (e j))
    both : Found (Reaches f ((i , false) ∷ δ) l) (with-key i s) (λ ks → Follows ks f _ l) → Found (Reaches f ((i , true) ∷ δ) r) (with-key i s) (λ ks → Follows ks f _ r)
         → Found Q s (λ ks → Next ks f δ i l r)
    both (inr o) _       = inr (opposed-in _ Q (λ _ _ p → inr (inl p)) o)
    both (inl _) (inr o) = inr (opposed-in _ Q (λ _ _ p → inr (inr p)) o)
    both (inl (ks , g , a)) (inl (js , h , b)) = together (joined Q (with-key i s) ks js (seen-in _ Q (λ _ _ p → inr (inl p)) _ ks a) (seen-in _ Q (λ _ _ p → inr (inr p)) _ js b))
      where
      together : (Σ (List ID) λ zs → (Extends ks zs × Extends js zs) × Seen Q (with-key i s) zs) ⊎ Opposed Q → Found Q s (λ ks → Next ks f δ i l r)
      together (inr o)                  = inr o
      together (inl (zs , (x , y) , z)) = inl (i ∷ zs , (refl , follows-more ks zs x f _ l g , follows-more js zs y f _ r h) , (δ , inl (refl , refl) , e) , z)

------------------------------------------------------------------------
-- 3. The request in that order

private
  covers-along : (m : Nat) (ws vs : Keys m) → ((i : ID) → Named m ws i → Named m vs i) → (δ : Decisions) (t : Tree A) → Covers m ws δ t → Covers m vs δ t
  covers-along m ws vs n δ (ret _)        h = tt
  covers-along m ws vs n δ fail           h = tt
  covers-along m ws vs n δ (choice i l r) h = go (decided i δ) h
    where
    go : (c : Maybe Bool) → CoversC c m ws δ i l r → CoversC c m vs δ i l r
    go (just false) h           = covers-along m ws vs n δ l h
    go (just true)  h           = covers-along m ws vs n δ r h
    go nothing      (a , g , h) = n i a , covers-along m ws vs n _ l g , covers-along m ws vs n _ r h

  still : (k i : ID) (b c : Bool) (δ : Decisions) → decided k δ ≡ just c → decided i δ ≡ nothing → decided k ((i , b) ∷ δ) ≡ just c
  still k i b c δ u v with sameID k i in q
  ... | false = u
  ... | true with trans (sym u) (trans (cong (λ k → decided k δ) (sameID-sound k i q)) v)
  ...   | ()

  -- Below a draw the drawn key may stand in front.
  paid-past : (m : Nat) (k : ID) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (b : Bool) → decided k δ ≡ just b → Paid m ws f δ t → Paid m (front m k ws) f δ t
  paid-past m k ws f δ (ret _)        b u h = tt
  paid-past m k ws f δ fail           b u h = tt
  paid-past m k ws f δ (choice i l r) b u h = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → PaidC c m ws f δ i l r → PaidC c m (front m k ws) f δ i l r
    go (just false) v f       h           = paid-past m k ws f δ l b u h
    go (just true)  v f       h           = paid-past m k ws f δ r b u h
    go nothing      v zero    h           = tt
    go nothing      v (suc f) (o , g , h) = trans (front-shut m k ws δ b u) o
      , paid-past m k ws f _ l b (still k i false b δ u v) g , paid-past m k ws f _ r b (still k i true b δ u v) h

  now : (i : ID) (b : Bool) (δ : Decisions) → decided i ((i , b) ∷ δ) ≡ just b
  now i b δ with sameID i i in q
  ... | true = refl
  ... | false with trans (sym q) (sameID-self i)
  ...   | ()

follows-paid : (ks : List ID) (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Follows ks f δ t → Paid m (arrange m ks ws) f δ t
follows-paid ks m ws f δ (ret _)        c h = tt
follows-paid ks m ws f δ fail           c h = tt
follows-paid {A} ks m ws f δ (choice i l r) c h = go (decided i δ) refl f c h
  where
  go : (d : Maybe Bool) → decided i δ ≡ d → (f : Nat) → CoversC d m ws δ i l r → FollowsC d ks f δ i l r → PaidC d m (arrange m ks ws) f δ i l r
  go (just false) u f       c h = follows-paid ks m ws f δ l c h
  go (just true)  u f       c h = follows-paid ks m ws f δ r c h
  go nothing      u zero    c h = tt
  go nothing      u (suc f) (n , c , d) h = at ks h
    where
    at : (ks : List ID) → Next ks f δ i l r → PaidC nothing m (arrange m ks ws) (suc f) δ i l r
    at []       ()
    at (k ∷ ks) (e , g , h) = subst (λ k → PaidC nothing m (front m k (arrange m ks ws)) (suc f) δ i l r) (sym e)
      ( front-open m i (arrange m ks ws) δ (same-named m (arrange m ks ws) ws (arrange-same m ks ws) i n) u
      , paid-past m i (arrange m ks ws) f _ l false (now i false δ) (follows-paid ks m ws f _ l c g)
      , paid-past m i (arrange m ks ws) f _ r true (now i true δ) (follows-paid ks m ws f _ r d h) )

------------------------------------------------------------------------
-- 4. What a caller has

-- The request in an order that serves the tree, if there is one
chosen : (m : Nat) → Keys m → Nat → Decisions → Tree A → Maybe (Keys m)
chosen m ws f δ t = from-levels (levels f δ t (shut δ) (λ _ → refl))
  where
  from-levels : Found (Reaches f δ t) (shut δ) (λ ks → Follows ks f δ t) → Maybe (Keys m)
  from-levels (inl (ks , _)) = just (arrange m ks ws)
  from-levels (inr _)        = nothing

Literal : (m : Nat) → Keys m → Nat → Decisions → Tree A → Set
Literal m ws f δ t = by-path m ws δ (ends f δ t) ≡ assignments m ws δ

-- The two lists are the same exactly if each paid split's key stands before all others that are
-- open there.
literal-meets : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Literal m ws f δ t → Meets m ws f δ t
literal-meets m ws f δ t e = paid-meets m ws f δ t (necessary m ws f δ t e)

meets-literal : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Meets m ws f δ t → Literal m ws f δ t
meets-literal m ws f δ t c h = sufficient m ws f δ t (meets-paid m ws f δ t c h)

-- An order of the same positions for which the two lists are the same, or two opposed splits
order-or-cycle : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t
               → (Σ (Keys m) λ vs → (chosen m ws f δ t ≡ just vs) × (Same-keys m vs ws × Literal m vs f δ t)) ⊎ ((chosen m ws f δ t ≡ nothing) × Opposed (Reaches f δ t))
order-or-cycle m ws f δ t c with levels f δ t (shut δ) (λ _ → refl)
... | inl (ks , h , _) = inl (arrange m ks ws , refl , arrange-same m ks ws , sufficient m (arrange m ks ws) f δ t (follows-paid ks m ws f δ t c h))
... | inr o            = inr (refl , o)

-- Two opposed splits refuse every request, not only the orders of this one.
cycle-refuses : (f : Nat) (δ : Decisions) (t : Tree A) → Opposed (Reaches f δ t) → (m : Nat) (ws : Keys m) → Literal m ws f δ t → ⊥
cycle-refuses f δ t o m ws e = never-paid f δ t o m ws (necessary m ws f δ t e)

none-chosen : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → chosen m ws f δ t ≡ nothing → (n : Nat) (vs : Keys n) → Literal n vs f δ t → ⊥
none-chosen m ws f δ t e with levels f δ t (shut δ) (λ _ → refl)
none-chosen m ws f δ t () | inl _
none-chosen m ws f δ t e  | inr o = cycle-refuses f δ t o

-- An order that is right with some fuel is right with any less of it.
with-less : (m : Nat) (vs : Keys m) (k f : Nat) (δ : Decisions) (t : Tree A) → Literal m vs (k + f) δ t → Literal m vs f δ t
with-less m vs zero    f δ t h = h
with-less m vs (suc k) f δ t h = with-less m vs k f δ t (less-fuel m vs (k + f) δ t h)
