{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, the two bounds together. With L = k-1 + m there are m + 1 = L - k + 2 places.
--
--   `Enough m n`   there is a caller that is right on every session of either store and makes
--                  at most n probes on each;
--   `enough`       so it is if m + 1 ≤ 2^n;
--   `not-enough`   and only then, also for callers that see answers and status, and that need be
--                  right only on the searches of CA27T.Family. So the least number is the
--                  logarithm of L - k + 2 to base 2, rounded up;
--   `absent-first-enough`, `absent-first-not-enough`  the same with one probe where there is
--                  no k-th answer: 1 more than the logarithm of L - k + 1.
module CA27T.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.RoundsStores using (Keeping; SessionIn; list)
open import CA19J.Runs using (≤-trans; ≤-both; +-suc)
open import CA23C.Trace using (Shown)
open import CA26I.Halving using (Least; 2^)
open import CA26I.Probing using (Caller; told; asked)
open import CA26I.Reading using (gives)
open import CA27T.Balanced
open import CA27T.Family
open import CA27T.Needed
open import CA27T.Right

private
  minus-first : (a b : Nat) → (a + b) - a ≡ b
  minus-first zero    b = refl
  minus-first (suc a) b = minus-first a b

  2^-grows : (d n : Nat) → d ≤ n → 2^ d ≤ 2^ n
  2^-grows zero    zero    l = tt
  2^-grows zero    (suc n) l = ≤-trans 1 (2^ n) (2^ n + 2^ n) (2^-grows zero n tt) (up (2^ n) (2^ n))
    where
    up : (a b : Nat) → a ≤ a + b
    up zero    b = tt
    up (suc a) b = up a b
  2^-grows (suc d) (suc n) l = ≤-both (2^ d) (2^ n) (2^ d) (2^ n) (2^-grows d n l) (2^-grows d n l)

module _ {A : Set} (k-1 m : Nat) where

  private
    k = suc k-1
    L = k-1 + m

    places : suc L - k-1 ≡ suc m
    places = trans (cong (_- k-1) (sym (+-suc k-1 m))) (minus-first k-1 (suc m))

  -- On every session, by the number of answers alone.
  Right-always : Caller (Maybe Nat) → Set
  Right-always P = (h : Keeping) (x : SessionIn h A) → Least k L (gives h k x) (told (gives h k x) P)

  Enough : Nat → Set
  Enough n = Σ (Caller (Maybe Nat)) λ P → Right-always P × ((h : Keeping) (x : SessionIn h A) → length (asked (gives h k x) P) ≤ n)

  enough : (n : Nat) → suc m ≤ 2^ n → Enough n
  enough n l = balanced k L , ((λ h x → balanced-right h k L x) , λ h x → balanced-few (gives h k x) n k-1 L (subst (_≤ 2^ n) (sym places) l))

  not-enough : (v : A) (h : Keeping) (n : Nat) (P : Asker (Shown A) (Maybe Nat)) → Right-on v h k-1 m P
             → ((c : Nat) → c ≤ m → length (requests (see v h k-1 m c) P) ≤ n) → suc m ≤ 2^ n
  not-enough v h n P right few = by (needed-probes v h k-1 m P right)
    where
    by : (Σ Nat λ c → (c ≤ m) × (suc m ≤ 2^ (length (requests (see v h k-1 m c) P)))) → suc m ≤ 2^ n
    by (c , (l , q)) = ≤-trans (suc m) (2^ (length (requests (see v h k-1 m c) P))) (2^ n) q (2^-grows (length (requests (see v h k-1 m c) P)) n (few c l))

  -- One of CA26I's callers that is right always is right on these searches, with as many probes.
  among : (v : A) (h : Keeping) (P : Caller (Maybe Nat)) → Right-always P
        → Right-on v h k-1 m (as-asker k P) × ((c : Nat) → length (requests (see v h k-1 m c) (as-asker k P)) ≡ length (asked (gives h k (candidate v h k-1 m c)) P))
  among v h P right = (λ c l → subst (Least k L _) (sym (same-return h k (candidate v h k-1 m c) P)) (right h (candidate v h k-1 m c))) , λ c → same-requests h k (candidate v h k-1 m c) P

  -- So n probes are enough just if L - k + 2 ≤ 2^n. A value is needed for the searches.
  only-then : A → (n : Nat) → Enough n → suc m ≤ 2^ n
  only-then v n (P , (right , few)) = not-enough v h n (as-asker k P) (fst (among v h P right))
      λ c l → subst (_≤ n) (sym (snd (among v h P right) c)) (few h (candidate v h k-1 m c))
    where h = list

------------------------------------------------------------------------
-- One probe where there is no k-th answer. There are m + 1 = L - k + 1 other places.

module _ {A : Set} (k-1 m : Nat) where

  private
    k = suc k-1
    L = k-1 + suc m

  absent-first-enough : (n : Nat) → suc m ≤ 2^ n → (h : Keeping) (x : SessionIn h A)
                      → Least k L (gives h k x) (told (gives h k x) (absent-first k L))
                      × ((length (asked (gives h k x) (absent-first k L)) ≤ suc n)
                      × (suc (gives h k x L) ≤ k → asked (gives h k x) (absent-first k L) ≡ L ∷ []))
  absent-first-enough n l h x = absent-first-right h k L x , (absent-first-few (gives h k x) n k-1 L (subst (_≤ 2^ n) (sym (minus-first k-1 (suc m))) l) , absent-in-one h k L x)

  absent-first-not-enough : (v : A) (h : Keeping) (n : Nat) (P : Asker (Shown A) (Maybe Nat)) → Right-on v h k-1 (suc m) P
                          → length (requests (see v h k-1 (suc m) (suc m)) P) ≤ 1
                          → ((c : Nat) → c ≤ suc m → length (requests (see v h k-1 (suc m) c) P) ≤ suc n) → suc m ≤ 2^ n
  absent-first-not-enough v h n P right one few = by (needed-absent-first v h k-1 m P right one)
    where
    by : (Σ Nat λ c → (suc c ≤ suc m) × Σ Nat λ d → (length (requests (see v h k-1 (suc m) c) P) ≡ suc d) × (suc m ≤ 2^ d)) → suc m ≤ 2^ n
    by (c , (l , (d , (e , q)))) = ≤-trans (suc m) (2^ d) (2^ n) q (2^-grows d n (subst (_≤ suc n) e (few c (≤-suc c m l))))
