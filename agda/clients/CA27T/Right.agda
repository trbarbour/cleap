{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, both callers for any session of either store.
--
--   `balanced-right`, `absent-first-right`  they find the least quota within L that gives k
--                        answers, or say rightly that there is none;
--   `balanced-few`       at most n probes if the L - k + 2 places are at most 2^n;
--   `absent-first-few`   at most 1 + n if the L - k + 1 places are at most 2^n, and
--   `absent-in-one`      one if there is none;
--   `quotas-within`      no probe asks for more than L;
--   `work-found`, `work-absent`, `work-absent-first`  the transitions of the probes;
--   `balanced-tallied`   the program counts these, each probe from the same session.
module CA27T.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _*_; div-helper)
open import CA11F.Machine using (length)
open import CA11J.RoundsStores using (Keeping; SessionIn)
open import CA13D.Arithmetic using (Means; tested; test-false; _≤ᵇ_)
open import CA19J.Runs using (≤-trans; ≤-both; +-suc; +-zero)
open import CA23C.Trace using (Trace; ended; going; silent; yields)
open import CA24C.Observed using (notes)
open import CA26I.Halving
open import CA26I.Probing
open import CA26I.Reading
open import CA26I.Right using (total; tallied)
open import CA27T.Balanced

private variable
  A R S : Set

------------------------------------------------------------------------
-- Small facts

private
  told-mapped : (f : Nat → Nat) (g : R → S) (c : Caller R) → told f (mapped g c) ≡ g (told f c)
  told-mapped f g (done r)   = refl
  told-mapped f g (look w c) = told-mapped f g (c (f w))

  asked-mapped : (f : Nat → Nat) (g : R → S) (c : Caller R) → asked f (mapped g c) ≡ asked f c
  asked-mapped f g (done r)   = refl
  asked-mapped f g (look w c) = cong (w ∷_) (asked-mapped f g (c (f w)))

  plus-minus : (a b : Nat) → a ≤ b → a + (b - a) ≡ b
  plus-minus zero    b       l = refl
  plus-minus (suc a) (suc b) l = cong suc (plus-minus a b l)

  minus-small : (b a : Nat) → b - a ≤ b
  minus-small b       zero    = ≤-refl b
  minus-small zero    (suc a) = tt
  minus-small (suc b) (suc a) = ≤-suc (b - a) b (minus-small b a)

  minus-all : (a b : Nat) → b ≤ a → b - a ≡ 0
  minus-all a       zero    l = none a
    where
    none : (a : Nat) → 0 - a ≡ 0
    none zero    = refl
    none (suc a) = refl
  minus-all (suc a) (suc b) l = minus-all a b l

  below-or : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  below-or a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (t : Bool) → Means a b t → (a ≤ b) ⊎ (suc b ≤ a)
    by true  p = inl p
    by false p = inr p

  never : (n : Nat) → suc n ≤ n → ⊥
  never (suc n) l = never n l

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  -- The two halves of a width.
  one-up : (c w : Nat) → div-helper (suc c) 1 w 1 ≡ suc (div-helper c 1 w 1)
  one-up c zero          = refl
  one-up c (suc zero)    = refl
  one-up c (suc (suc w)) = one-up (suc c) w

  two-halves : (w : Nat) → half w + half (suc w) ≡ w
  two-halves zero          = refl
  two-halves (suc zero)    = refl
  two-halves (suc (suc w)) = trans (cong (_+ half (suc (suc (suc w)))) (one-up 0 w)) (cong suc (trans (cong (half w +_) (one-up 0 (suc w))) (trans (+-suc (half w) (half (suc w))) (cong suc (two-halves w)))))

  -- A half that isn't 0 is less than the width.
  half-less : (w : Nat) {m : Nat} → half w ≡ suc m → suc (half w) ≤ w
  half-less zero          ()
  half-less (suc zero)    ()
  half-less (suc (suc w)) e = subst (suc (half (suc (suc w))) ≤_) (two-halves (suc (suc w))) (subst (λ n → suc (half (suc (suc w))) ≤ half (suc (suc w)) + n) (sym (one-up 0 (suc w))) (more (half (suc (suc w))) (half (suc w))))
    where
    more : (a b : Nat) → suc a ≤ a + suc b
    more a b = subst (suc a ≤_) (sym (+-suc a b)) (up a b)
      where
      up : (a b : Nat) → a ≤ a + b
      up zero    b = tt
      up (suc a) b = up a b

All-below : Nat → List Nat → Set
All-below n []       = ⊤
All-below n (w ∷ ws) = (suc w ≤ n) × All-below n ws

-- `halve` asks only below the end of its width. So it may be told anything for the end.
module _ {f g : Nat → Nat} where

  record Same (n : Nat) (c : Caller (Maybe Nat)) : Set where
    constructor same
    field
      returned : told f c ≡ told g c
      quotas   : asked f c ≡ asked g c
      below    : All-below n (asked f c)

  halve-same : (d k lo w : Nat) → ((j : Nat) → suc j ≤ lo + w → f j ≡ g j) → Same (lo + w) (halve d k lo w)
  halve-same zero    k lo w e = same refl refl tt
  halve-same (suc d) k lo w e = by (half w) refl
    where
    by : (m : Nat) → half w ≡ m → Same (lo + w) (halve-at d k lo w m)
    by zero      h = same refl refl tt
    by m@(suc _) h = go (e (lo + m) less)
      where
      plus-less : (lo : Nat) {a b : Nat} → suc a ≤ b → suc (lo + a) ≤ lo + b
      plus-less zero     l = l
      plus-less (suc lo) l = plus-less lo l
      less : suc (lo + m) ≤ lo + w
      less = plus-less lo (subst (λ m → suc m ≤ w) h (half-less w h))
      ends : (lo + m) + half (suc w) ≡ lo + w
      ends = trans (cong (λ m → (lo + m) + half (suc w)) (sym h)) (trans (assoc lo (half w) (half (suc w))) (cong (lo +_) (two-halves w)))
      weaker : (ws : List Nat) → All-below (lo + m) ws → All-below (lo + w) ws
      weaker []       a       = tt
      weaker (v ∷ ws) (l , a) = ≤-trans (suc v) (lo + m) (lo + w) l (≤-trans (lo + m) (suc (lo + m)) (lo + w) (≤-suc (lo + m) (lo + m) (≤-refl (lo + m))) less) , weaker ws a
      then : (t : Bool) → Same (lo + w) (halve-for d k lo w m t)
      then true  = by-left (halve-same d k lo m λ j l → e j (≤-trans (suc j) (lo + m) (lo + w) l (≤-trans (lo + m) (suc (lo + m)) (lo + w) (≤-suc (lo + m) (lo + m) (≤-refl (lo + m))) less)))
        where
        by-left : Same (lo + m) (halve d k lo m) → Same (lo + w) (halve d k lo m)
        by-left (same r q b) = same r q (weaker _ b)
      then false = subst (λ n → Same n (halve d k (lo + m) (half (suc w)))) ends (halve-same d k (lo + m) (half (suc w)) λ j l → e j (subst (suc j ≤_) ends l))
      go : f (lo + m) ≡ g (lo + m) → Same (lo + w) (look (lo + m) λ n → halve-for d k lo w m (k ≤ᵇ n))
      go s = wrap (then (k ≤ᵇ f (lo + m)))
        where
        wrap : Same (lo + w) (halve-for d k lo w m (k ≤ᵇ f (lo + m))) → Same (lo + w) (look (lo + m) λ n → halve-for d k lo w m (k ≤ᵇ n))
        wrap (same r q b) = same (trans r (cong (λ n → told g (halve-for d k lo w m (k ≤ᵇ n))) s)) (cong ((lo + m) ∷_) (trans q (cong (λ n → asked g (halve-for d k lo w m (k ≤ᵇ n))) s))) (less , b)

------------------------------------------------------------------------
-- For any number that grows as answers do

module _ (k-1 L : Nat) (f : Nat → Nat) (grow : (i j : Nat) → i ≤ j → f i ≤ f j) (few : (j : Nat) → f j ≤ j) (most : (j : Nat) → f j ≤ suc k-1) where

  private
    k = suc k-1

    -- The same up to L, and k at L + 1.
    capped : Bool → Nat → Nat
    capped true  j = f j
    capped false j = k
    f⁺ : Nat → Nat
    f⁺ j = capped (j ≤ᵇ L) j

    inside : (j : Nat) → j ≤ L → f⁺ j ≡ f j
    inside j l = by (j ≤ᵇ L) (tested j L)
      where
      by : (t : Bool) → Means j L t → capped t j ≡ f j
      by true  _ = refl
      by false p = ⊥-elim (never L (≤-trans (suc L) j L p l))

    at-end : f⁺ (suc L) ≡ k
    at-end = cong (λ t → capped t (suc L)) (test-false (suc L) L (≤-refl L))

    f⁺-most : (j : Nat) → f⁺ j ≤ k
    f⁺-most j = by (j ≤ᵇ L)
      where
      by : (t : Bool) → capped t j ≤ k
      by true  = most j
      by false = ≤-refl k

    f⁺-grows : Grows (suc L) f⁺
    f⁺-grows i j p l = by (below-or j L)
      where
      by : (j ≤ L) ⊎ (suc L ≤ j) → f⁺ i ≤ f⁺ j
      by (inl q) = subst (_≤ f⁺ j) (sym (inside i (≤-trans i j L p q))) (subst (f i ≤_) (sym (inside j q)) (grow i j p))
      by (inr q) = subst (f⁺ i ≤_) (sym (cong (λ t → capped t j) (test-false j L q))) (f⁺-most i)

    -- A least place up to L + 1 is one up to L, or there is none.
    back : (r : Maybe Nat) → Least k (suc L) f⁺ r → Least k L f (within L r)
    back nothing  p = ⊥-elim (never k (subst (λ n → suc n ≤ k) at-end p))
    back (just e) (l , (p , a)) = by (e ≤ᵇ L) (tested e L)
      where
      by : (t : Bool) → Means e L t → Least k L f (within-if e t)
      by true  q = q , (subst (k ≤_) (inside e q) p , λ j s → subst (λ n → suc n ≤ k) (inside j (≤-trans j e L (≤-trans j (suc j) e (≤-suc j j (≤-refl j)) s) q)) (a j s))
      by false q = subst (λ n → suc n ≤ k) (inside L (≤-refl L)) (a L q)

    w = suc L - k-1

  balanced-on : (Least k L f (told f (balanced k L))) × All-below (suc L) (asked f (balanced k L))
  balanced-on = by (below-or k-1 L)
    where
    halving = halve (suc L) k k-1 w
    by : (k-1 ≤ L) ⊎ (suc L ≤ k-1) → (Least k L f (told f (balanced k L))) × All-below (suc L) (asked f (balanced k L))
    by (inl p) = finish (halve-same {f} {f⁺} (suc L) k k-1 w λ j l → sym (inside j (subst (suc j ≤_) ends l)))
      where
      ends : k-1 + w ≡ suc L
      ends = plus-minus k-1 (suc L) (≤-trans k-1 L (suc L) p (≤-suc L L (≤-refl L)))
      least : Least k (suc L) f⁺ (told f⁺ halving)
      least = halve-right k f⁺ (suc L) (suc L) k-1 w f⁺-grows (≤-suc w (suc L) (minus-small (suc L) k-1)) (subst (_≤ suc L) (sym ends) (≤-refl L))
        (subst (_≤ k-1) (sym (inside k-1 p)) (few k-1) , subst (k ≤_) (sym (trans (cong f⁺ ends) at-end)) (≤-refl k))
      finish : Same (k-1 + w) halving → (Least k L f (told f (balanced k L))) × All-below (suc L) (asked f (balanced k L))
      finish s = subst (Least k L f) (sym (trans (told-mapped f (within L) halving) (cong (within L) (returned s)))) (back (told f⁺ halving) least)
               , subst (All-below (suc L)) (sym (asked-mapped f (within L) halving)) (subst (λ n → All-below n (asked f halving)) ends (below s))
        where open Same
    -- More answers are wanted than there are transitions. No probe is made.
    by (inr p) = subst (λ w → Least k L f (told f (mapped (within L) (halve (suc L) k k-1 w)))) (sym none) (subst (Least k L f) (sym above) (≤-trans (suc (f L)) (suc L) k (few L) (≤-trans L (suc L) k-1 (≤-suc L L (≤-refl L)) p)))
             , subst (λ w → All-below (suc L) (asked f (mapped (within L) (halve (suc L) k k-1 w)))) (sym none) tt
      where
      none : w ≡ 0
      none = minus-all k-1 (suc L) p
      above : within-if (k-1 + 0) ((k-1 + 0) ≤ᵇ L) ≡ nothing
      above = trans (cong (λ n → within-if n (n ≤ᵇ L)) (+-zero k-1)) (cong (within-if k-1) (test-false k-1 L p))

  absent-first-on : Least k L f (told f (absent-first k L))
  absent-first-on = by (k ≤ᵇ f L) (tested k (f L))
    where
    by : (t : Bool) → Means k (f L) t → Least k L f (told f (absent-if k-1 L t))
    by false p = p
    by true  p = halve-right k f L L k-1 (L - k-1) (λ i j q _ → grow i j q) (≤-suc (L - k-1) L (minus-small L k-1)) (subst (_≤ L) (sym ends) (≤-refl L))
      (few k-1 , subst (λ n → k ≤ f n) (sym ends) p)
      where
      ends : k-1 + (L - k-1) ≡ L
      ends = plus-minus k-1 L (≤-trans k-1 k L (≤-suc k-1 k-1 (≤-refl k-1)) (≤-trans k (f L) L p (few L)))

  absent-one : suc (f L) ≤ k → asked f (absent-first k L) ≡ L ∷ []
  absent-one p = cong (λ t → L ∷ asked f (absent-if k-1 L t)) (test-false k (f L) p)

-- The number of probes, whatever the replies are.
balanced-few : (f : Nat → Nat) (n k-1 L : Nat) → suc L - k-1 ≤ 2^ n → length (asked f (balanced (suc k-1) L)) ≤ n
balanced-few f n k-1 L p = subst (λ ws → length ws ≤ n) (sym (asked-mapped f (within L) (halve (suc L) (suc k-1) k-1 (suc L - k-1)))) (halve-few (suc k-1) f n (suc L) k-1 (suc L - k-1) p)

absent-first-few : (f : Nat → Nat) (n k-1 L : Nat) → L - k-1 ≤ 2^ n → length (asked f (absent-first (suc k-1) L)) ≤ suc n
absent-first-few f n k-1 L p = by (suc k-1 ≤ᵇ f L)
  where
  by : (t : Bool) → length (asked f (absent-if k-1 L t)) ≤ n
  by true  = halve-few (suc k-1) f n L k-1 (L - k-1) p
  by false = tt

-- With k = 0, and with k above L, `balanced` asks nothing.
none-wanted : (f : Nat → Nat) (L : Nat) → asked f (balanced 0 L) ≡ []
none-wanted f L = refl
too-many-wanted : (f : Nat → Nat) (k-1 L : Nat) → suc L ≤ suc k-1 → length (asked f (balanced (suc k-1) L)) ≤ 0
too-many-wanted f k-1 L p = balanced-few f 0 k-1 L (one k-1 L p)
  where
  one : (a b : Nat) → b ≤ a → suc b - a ≤ 1
  one zero    zero    l = tt
  one (suc a) zero    l = subst (_≤ 1) (sym (minus-all a 0 tt)) tt
  one (suc a) (suc b) l = one a b l

------------------------------------------------------------------------
-- On a session

gives-few : (h : Keeping) (k : Nat) (x : SessionIn h A) (w : Nat) → gives h k x w ≤ w
gives-few h k x w = subst (_≤ w) (sym (gives-is h w k w x (≤-refl w))) (by k w (notes h w x))
  where
  by : (k w : Nat) (t : Trace _) → gives-from k t w ≤ w
  by zero    w       t            = tt
  by (suc k) zero    t            = tt
  by (suc k) (suc w) ended        = tt
  by (suc k) (suc w) going        = tt
  by (suc k) (suc w) (silent t)   = ≤-suc (gives-from (suc k) t w) w (by (suc k) w t)
  by (suc k) (suc w) (yields _ t) = by k w t

module _ (h : Keeping) (k L : Nat) (x : SessionIn h A) where

  balanced-right : Least k L (gives h k x) (told (gives h k x) (balanced k L))
  balanced-right = by k x
    where
    by : (k : Nat) (x : SessionIn h A) → Least k L (gives h k x) (told (gives h k x) (balanced k L))
    by zero      x = tt , (tt , λ j ())
    by (suc k-1) x = fst (balanced-on k-1 L (gives h (suc k-1) x) (grows h (suc k-1) x) (gives-few h (suc k-1) x) (at-most-k h (suc k-1) x))

  quotas-within : All-below (suc L) (asked (gives h k x) (balanced k L))
  quotas-within = by k x
    where
    by : (k : Nat) (x : SessionIn h A) → All-below (suc L) (asked (gives h k x) (balanced k L))
    by zero      x = tt
    by (suc k-1) x = snd (balanced-on k-1 L (gives h (suc k-1) x) (grows h (suc k-1) x) (gives-few h (suc k-1) x) (at-most-k h (suc k-1) x))

  absent-first-right : Least k L (gives h k x) (told (gives h k x) (absent-first k L))
  absent-first-right = by k x
    where
    by : (k : Nat) (x : SessionIn h A) → Least k L (gives h k x) (told (gives h k x) (absent-first k L))
    by zero      x = tt , (tt , λ j ())
    by (suc k-1) x = absent-first-on k-1 L (gives h (suc k-1) x) (grows h (suc k-1) x) (gives-few h (suc k-1) x) (at-most-k h (suc k-1) x)

  absent-in-one : suc (gives h k x L) ≤ k → asked (gives h k x) (absent-first k L) ≡ L ∷ []
  absent-in-one = by k x
    where
    by : (k : Nat) (x : SessionIn h A) → suc (gives h k x L) ≤ k → asked (gives h k x) (absent-first k L) ≡ L ∷ []
    by (suc k-1) x = absent-one k-1 L (gives h (suc k-1) x) (grows h (suc k-1) x) (gives-few h (suc k-1) x) (at-most-k h (suc k-1) x)

  ----------------------------------------------------------------------
  -- The work

  private
    cost = costs h k x

    each : (c : Nat) (ws : List Nat) → ((w : Nat) → suc w ≤ suc L → cost w ≤ c) → All-below (suc L) ws → total cost ws ≤ length ws * c
    each c []       p a       = tt
    each c (w ∷ ws) p (l , a) = ≤-both (cost w) c (total cost ws) (length ws * c) (p w l) (each c ws p a)

  -- A probe never goes past the place, if there is one, and never past L.
  work-found : (e : Nat) → told (gives h k x) (balanced k L) ≡ just e → total cost (asked (gives h k x) (balanced k L)) ≤ length (asked (gives h k x) (balanced k L)) * e
  work-found e r = each e _ (λ w l → no-further h k x e w L (fst least) l (fst (snd least))) quotas-within
    where
    least : Least k L (gives h k x) (just e)
    least = subst (Least k L (gives h k x)) r balanced-right

  work-absent : total cost (asked (gives h k x) (balanced k L)) ≤ length (asked (gives h k x) (balanced k L)) * L
  work-absent = each L _ (λ w l → ≤-trans (cost w) w L (within-quota h k x w) l) quotas-within

  work-absent-first : suc (gives h k x L) ≤ k → total cost (asked (gives h k x) (absent-first k L)) ≤ L
  work-absent-first p = subst (λ ws → total cost ws ≤ L) (sym (absent-in-one p)) (subst (_≤ L) (sym (+-zero (cost L))) (within-quota h k x L))

  -- What CA26I's program counts for it.
  balanced-tallied : probing h k x (balanced k L) 0 0 ≡ tally (told (gives h k x) (balanced k L)) (length (asked (gives h k x) (balanced k L))) (total cost (asked (gives h k x) (balanced k L)))
  balanced-tallied = tallied h k x (balanced k L) 0 0
