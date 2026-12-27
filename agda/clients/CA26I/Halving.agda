{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, halving on any number that only grows. There are no sessions here: f says how
-- many answers a quota gives, and all that is used is that f grows and begins with 0.
module CA26I.Halving where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Agda.Builtin.Nat using (div-helper)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA11F.Machine using (length)
open import CA13D.Arithmetic using (Means; tested; test-false; _≤ᵇ_)
open import CA19J.Runs using (≤-trans; ≤-both; ≤-antisym; +-suc; one-too-many)
open import CA26I.Probing

------------------------------------------------------------------------
-- What it is to be right: the least quota within L that gives k, or that L doesn't

Least : (k L : Nat) → (Nat → Nat) → Maybe Nat → Set
Least k L f (just e) = (e ≤ L) × ((k ≤ f e) × ((j : Nat) → suc j ≤ e → suc (f j) ≤ k))
Least k L f nothing  = suc (f L) ≤ k

Grows : Nat → (Nat → Nat) → Set
Grows L f = (i j : Nat) → i ≤ j → j ≤ L → f i ≤ f j

private
  below-or : (a b : Nat) → (a ≤ b) ⊎ (suc b ≤ a)
  below-or a b = by (a ≤ᵇ b) (tested a b)
    where
    by : (t : Bool) → Means a b t → (a ≤ b) ⊎ (suc b ≤ a)
    by true  p = inl p
    by false p = inr p

  no-both : (k n : Nat) → k ≤ n → suc n ≤ k → ⊥
  no-both k n p q = one-too-many n (≤-trans (suc n) k n q p)

-- At most one result is right.
one-result : (k L : Nat) (f : Nat → Nat) → Grows L f → (r s : Maybe Nat) → Least k L f r → Least k L f s → r ≡ s
one-result k L f g (just d) (just e) (_ , (p , a)) (_ , (q , b)) = cong just (≤-antisym d e (under d e q a) (under e d p b))
  where
  under : (d e : Nat) → k ≤ f e → ((j : Nat) → suc j ≤ d → suc (f j) ≤ k) → d ≤ e
  under d e q a = by (below-or d e)
    where
    by : (d ≤ e) ⊎ (suc e ≤ d) → d ≤ e
    by (inl l) = l
    by (inr l) = ⊥-elim (no-both k (f e) q (a e l))
one-result k L f g (just d) nothing  (l , (p , _)) n = ⊥-elim (no-both k (f L) (≤-trans k (f d) (f L) p (g d L l (≤-refl L))) n)
one-result k L f g nothing  (just e) n (l , (p , _)) = ⊥-elim (no-both k (f L) (≤-trans k (f e) (f L) p (g e L l (≤-refl L))) n)
one-result k L f g nothing  nothing  _ _ = refl

------------------------------------------------------------------------
-- Halves

private
  halves : Nat → Nat
  halves zero          = zero
  halves (suc zero)    = zero
  halves (suc (suc w)) = suc (halves w)

  half-from : (c w : Nat) → div-helper c 1 w 1 ≡ c + halves w
  half-from c zero          = sym (zero-right c)
    where
    zero-right : (c : Nat) → c + 0 ≡ c
    zero-right zero    = refl
    zero-right (suc c) = cong suc (zero-right c)
  half-from c (suc zero)    = half-from c zero
  half-from c (suc (suc w)) = trans (half-from (suc c) w) (sym (+-suc c (halves w)))

  half-is : (w : Nat) → half w ≡ halves w
  half-is = half-from 0

  both-halves : (w : Nat) → halves w + halves (suc w) ≡ w
  both-halves zero          = refl
  both-halves (suc zero)    = refl
  both-halves (suc (suc w)) = cong suc (trans (+-suc (halves w) (halves (suc w))) (cong suc (both-halves w)))

  up-small : (w : Nat) → halves (suc w) ≤ w
  up-small zero          = tt
  up-small (suc zero)    = tt
  up-small (suc (suc w)) = ≤-suc (halves (suc w)) w (up-small w)

  down-small : (w : Nat) → halves w ≤ halves (suc w)
  down-small zero          = tt
  down-small (suc zero)    = tt
  down-small (suc (suc w)) = down-small w

2^ : Nat → Nat
2^ zero    = 1
2^ (suc n) = 2^ n + 2^ n

------------------------------------------------------------------------
-- The caller, for one k and one f

module _ (k : Nat) (f : Nat → Nat) where

  private
    -- The place lies above lo, and at lo + w at the latest.
    Between : Nat → Nat → Set
    Between lo w = (suc (f lo) ≤ k) × (k ≤ f (lo + w))

    all-below : (L lo : Nat) → Grows L f → lo ≤ L → suc (f lo) ≤ k → (j : Nat) → j ≤ lo → suc (f j) ≤ k
    all-below L lo g l p j q = ≤-trans (suc (f j)) (suc (f lo)) k (g j lo q l) p

    -- With a width of 1 it is lo + 1. A width of 0 can't be.
    at-last : (L lo w : Nat) → Grows L f → halves w ≡ 0 → lo + w ≤ L → Between lo w → Least k L f (just (lo + w))
    at-last L lo zero g h l (p , q) = ⊥-elim (no-both k (f (lo + 0)) q (subst (λ m → suc (f m) ≤ k) (sym (plus-zero lo)) p))
      where
      plus-zero : (c : Nat) → c + 0 ≡ c
      plus-zero zero    = refl
      plus-zero (suc c) = cong suc (plus-zero c)
    at-last L lo (suc zero) g h l (p , q) = l , (q , λ j s → all-below L lo g (≤-trans lo (lo + 1) L (up lo) l) p j (subst (suc j ≤_) one-up s))
      where
      up : (lo : Nat) → lo ≤ lo + 1
      up zero     = tt
      up (suc lo) = up lo
      one-up : lo + 1 ≡ suc lo
      one-up = trans (+-suc lo 0) (cong suc (plus-zero lo))
        where
        plus-zero : (c : Nat) → c + 0 ≡ c
        plus-zero zero    = refl
        plus-zero (suc c) = cong suc (plus-zero c)
    at-last L lo (suc (suc w)) g () l b

    assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
    assoc zero    b c = refl
    assoc (suc a) b c = cong suc (assoc a b c)

    -- The two parts end where the whole does.
    upper : (lo w : Nat) → (lo + halves w) + halves (suc w) ≡ lo + w
    upper lo w = trans (assoc lo (halves w) (halves (suc w))) (cong (lo +_) (both-halves w))

    lower-in : (lo w : Nat) → lo + halves w ≤ lo + w
    lower-in lo w = ≤-both lo lo (halves w) w (≤-refl lo) (≤-trans (halves w) (halves (suc w)) w (down-small w) (up-small w))

    small : (d w : Nat) → w ≤ suc (suc d) → halves (suc w) ≤ suc d
    small d zero          p = tt
    small d (suc zero)    p = tt
    small d (suc (suc w)) p = ≤-trans (halves (suc w)) w d (up-small w) p

  halve-right : (d L lo w : Nat) → Grows L f → w ≤ suc d → lo + w ≤ L → Between lo w → Least k L f (told f (halve d k lo w))
  halve-right zero    L lo w g s l b = at-last L lo w g (none w s) l b
    where
    none : (w : Nat) → w ≤ 1 → halves w ≡ 0
    none zero       s = refl
    none (suc zero) s = refl
    none (suc (suc w)) ()
  halve-right (suc d) L lo w g s l b@(p , q) = subst (λ m → Least k L f (told f (halve-at d k lo w m))) (sym (half-is w)) (by (halves w) refl)
    where
    by : (m : Nat) → halves w ≡ m → Least k L f (told f (halve-at d k lo w m))
    by zero      e = at-last L lo w g e l b
    by m@(suc _) e = then (k ≤ᵇ f (lo + m)) (tested k (f (lo + m)))
      where
      then : (t : Bool) → Means k (f (lo + m)) t → Least k L f (told f (halve-for d k lo w m t))
      then true  r = halve-right d L lo m g (subst (_≤ suc d) e (≤-trans (halves w) (halves (suc w)) (suc d) (down-small w) (small d w s)))
        (≤-trans (lo + m) (lo + w) L (subst (λ m → lo + m ≤ lo + w) e (lower-in lo w)) l) (p , r)
      then false r = subst (λ v → Least k L f (told f (halve d k (lo + m) v))) (sym (half-is (suc w)))
        (halve-right d L (lo + m) (halves (suc w)) g (small d w s) (subst (_≤ L) (sym ends) l) (r , subst (λ v → k ≤ f v) (sym ends) q))
        where
        ends : (lo + m) + halves (suc w) ≡ lo + w
        ends = trans (cong (λ m → (lo + m) + halves (suc w)) (sym e)) (upper lo w)

  -- Each probe but the first halves what is left.
  halve-few : (n d lo w : Nat) → w ≤ 2^ n → length (asked f (halve d k lo w)) ≤ n
  halve-few n zero    lo w s = tt
  halve-few n (suc d) lo w s = subst (λ m → length (asked f (halve-at d k lo w m)) ≤ n) (sym (half-is w)) (by n (halves w) refl s)
    where
    halved : (n w : Nat) → w ≤ n + n → halves (suc w) ≤ n
    halved n       zero          s = tt
    halved (suc n) (suc zero)    s = tt
    halved (suc n) (suc (suc w)) s = halved n w (subst (suc w ≤_) (+-suc n n) s)
    none : halves w ≡ 0 → {m : Nat} → halves w ≡ suc m → ⊥
    none a b = zero-not (trans (sym a) b)
      where
      zero-not : {m : Nat} → 0 ≡ suc m → ⊥
      zero-not ()
    one : (w : Nat) → w ≤ 1 → halves w ≡ 0
    one zero       s = refl
    one (suc zero) s = refl
    one (suc (suc w)) ()
    by : (n m : Nat) → halves w ≡ m → w ≤ 2^ n → length (asked f (halve-at d k lo w m)) ≤ n
    by n       zero      e s = tt
    by zero    (suc m)   e s = ⊥-elim (none (one w s) e)
    by (suc n) m@(suc _) e s = then (k ≤ᵇ f (lo + m))
      where
      then : (t : Bool) → length (asked f (halve-for d k lo w m t)) ≤ n
      then true  = halve-few n d lo m (subst (_≤ 2^ n) e (≤-trans (halves w) (halves (suc w)) (2^ n) (down-small w) (halved (2^ n) w s)))
      then false = halve-few n d (lo + m) (half (suc w)) (subst (_≤ 2^ n) (sym (half-is (suc w))) (halved (2^ n) w s))

------------------------------------------------------------------------
-- The whole caller

module _ (f : Nat → Nat) where

  -- It finds the least number, or says rightly that L isn't enough.
  locate-right : f 0 ≡ 0 → (k L : Nat) → Grows L f → Least k L f (told f (locate k L))
  locate-right none zero      L g = tt , (tt , λ j ())
  locate-right none k@(suc _) L g = by (k ≤ᵇ f L) (tested k (f L))
    where
    by : (t : Bool) → Means k (f L) t → Least k L f (told f (locate-if k L t))
    by true  p = halve-right k f L L 0 L g (≤-suc L L (≤-refl L)) (≤-refl L) (subst (λ n → suc n ≤ k) (sym none) tt , p)
    by false p = p

  -- No more than 1 + n probes if L is at most 2^n.
  locate-few : (n k L : Nat) → L ≤ 2^ n → length (asked f (locate k L)) ≤ suc n
  locate-few n zero      L p = tt
  locate-few n k@(suc _) L p = by (k ≤ᵇ f L)
    where
    by : (t : Bool) → length (asked f (locate-if k L t)) ≤ n
    by true  = halve-few k f n L 0 L p
    by false = tt

  -- That L isn't enough takes one probe.
  one-probe : (k L : Nat) → suc (f L) ≤ k → asked f (locate k L) ≡ L ∷ []
  one-probe k@(suc _) L p = cong (λ t → L ∷ asked f (locate-if k L t)) (test-false k (f L) p)
