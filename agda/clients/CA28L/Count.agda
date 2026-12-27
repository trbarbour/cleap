{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, without lines and coins: among the numbers p 0 to p n, how many are within a
-- limit, and which one is the k-th least. Three shapes: p never falls, p never rises, and p
-- is the same everywhere but at the two ends, where it is not more.
module CA28L.Count where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA28L.Least using (larger; in-order; from-end; by-ends)

private
  before : (n : Nat) → n ≤ suc n
  before n = more 1 n

module _ (p : Nat → Nat) where

  -- Of the n numbers from p a on, those within g
  under : (g a n : Nat) → Nat
  under g a zero    = 0
  under g a (suc n) = choose (p a ≤ᵇ g) 1 0 + under g (suc a) n

  -- f is the least limit with at least k of the first n.
  Cut : (n k f : Nat) → Set
  Cut n k f = (g : Nat) → (f ≤ g → k ≤ under g 0 n) × (suc g ≤ f → suc (under g 0 n) ≤ k)

  module _ (g : Nat) where

    under-+ : (a n o : Nat) → under g a (n + o) ≡ under g a n + under g (a + n) o
    under-+ a zero    o = cong (λ i → under g i o) (sym (+-zero a))
    under-+ a (suc n) o = trans (cong (choose (p a ≤ᵇ g) 1 0 +_) (trans (under-+ (suc a) n o) (cong (λ i → under g (suc a) n + under g i o) (sym (+-suc a n)))))
      (sym (+-assoc (choose (p a ≤ᵇ g) 1 0) (under g (suc a) n) (under g (a + suc n) o)))

    under-few : (a n : Nat) → under g a n ≤ n
    under-few a zero    = tt
    under-few a (suc n) = +-mono (choose (p a ≤ᵇ g) 1 0) 1 (under g (suc a) n) n (by (p a ≤ᵇ g)) (under-few (suc a) n)
      where
      by : (d : Bool) → choose d 1 0 ≤ 1
      by true  = tt
      by false = tt

    private
      here : (a n : Nat) → suc a ≤ a + suc n
      here a n = subst (suc a ≤_) (sym (+-suc a n)) (subst (a ≤_) (+-comm n a) (more n a))

    all-under : (a n : Nat) → ((i : Nat) → a ≤ i → suc i ≤ a + n → p i ≤ g) → under g a n ≡ n
    all-under a zero    h = refl
    all-under a (suc n) h = trans (cong (λ d → choose d 1 0 + under g (suc a) n) (test-true (p a) g (h a (≤-refl a) (here a n))))
      (cong suc (all-under (suc a) n λ i l u → h i (≤-trans a (suc a) i (before a) l) (subst (suc i ≤_) (sym (+-suc a n)) u)))

    none-under : (a n : Nat) → ((i : Nat) → a ≤ i → suc i ≤ a + n → suc g ≤ p i) → under g a n ≡ 0
    none-under a zero    h = refl
    none-under a (suc n) h = trans (cong (λ d → choose d 1 0 + under g (suc a) n) (test-false (p a) g (h a (≤-refl a) (here a n))))
      (none-under (suc a) n λ i l u → h i (≤-trans a (suc a) i (before a) l) (subst (suc i ≤_) (sym (+-suc a n)) u))

    -- Two parts: of the first at most u, and of the second at most v
    parted : (n o u v : Nat) → under g 0 n ≤ u → under g n o ≤ v → under g 0 (n + o) ≤ u + v
    parted n o u v l r = subst (_≤ u + v) (sym (under-+ 0 n o)) (+-mono (under g 0 n) u (under g n o) v l r)

  ----------------------------------------------------------------------
  -- p never falls.

  module _ (n i : Nat) (l : i ≤ n) (up : (u v : Nat) → u ≤ v → v ≤ n → p u ≤ p v) where

    in-order-cut : Cut (suc n) (suc i) (in-order p n i)
    in-order-cut g = by (rest i n l)
      where
      by : (Σ Nat λ r → i + r ≡ n) → (p i ≤ g → suc i ≤ under g 0 (suc n)) × (suc g ≤ p i → suc (under g 0 (suc n)) ≤ suc i)
      by (r , q) = enough , few
        where
        enough : p i ≤ g → suc i ≤ under g 0 (suc n)
        enough k = subst (λ z → suc i ≤ under g 0 (suc z)) q (subst (suc i ≤_) (sym (under-+ g 0 (suc i) r))
          (subst (λ z → suc i ≤ z + under g (suc i) r) (sym (all-under g 0 (suc i) λ v _ u → ≤-trans (p v) (p i) g (up v i u l) k))
            (subst (suc i ≤_) (+-comm (under g (suc i) r) (suc i)) (more (under g (suc i) r) (suc i)))))
        few : suc g ≤ p i → under g 0 (suc n) ≤ i
        few k = subst (λ z → under g 0 z ≤ i) (trans (+-suc i r) (cong suc q)) (subst (under g 0 (i + suc r) ≤_) (+-zero i)
          (parted g i (suc r) i 0 (under-few g 0 i) (reflexive (none-under g i (suc r) λ v a u →
            ≤-trans (suc g) (p i) (p v) k (up i v a (subst (v ≤_) q (subst (suc v ≤_) (+-suc i r) u)))))))

  ----------------------------------------------------------------------
  -- p never rises.

  module _ (n i : Nat) (l : i ≤ n) (down : (u v : Nat) → u ≤ v → v ≤ n → p v ≤ p u) where

    from-end-cut : Cut (suc n) (suc i) (from-end p n i)
    from-end-cut g = enough , few
      where
      q : Nat
      q = n - i
      whole : q + i ≡ n
      whole = trans (+-comm q i) (restores n i l)
      q-low : q ≤ n
      q-low = subst (q ≤_) (restores n i l) (more i q)
      enough : p q ≤ g → suc i ≤ under g 0 (suc n)
      enough k = subst (λ z → suc i ≤ under g 0 z) (trans (+-suc q i) (cong suc whole)) (subst (suc i ≤_) (sym (under-+ g 0 q (suc i)))
        (subst (λ z → suc i ≤ under g 0 q + z) (sym (all-under g q (suc i) λ v a u → ≤-trans (p v) (p q) g (down q v a (subst (v ≤_) whole (subst (suc v ≤_) (+-suc q i) u))) k))
          (more (under g 0 q) (suc i))))
      few : suc g ≤ p q → under g 0 (suc n) ≤ i
      few k = subst (λ z → under g 0 (suc z) ≤ i) whole (parted g (suc q) i 0 i
        (reflexive (none-under g 0 (suc q) λ v _ u → ≤-trans (suc g) (p q) (p v) k (down v q u q-low))) (under-few g (suc q) i))

  ----------------------------------------------------------------------
  -- The same between the ends, and the ends aren't more.

  private
    least-of : (g m n : Nat) → (smaller m n ≤ g → (m ≤ g) ⊎ (n ≤ g)) × (suc g ≤ smaller m n → (suc g ≤ m) × (suc g ≤ n))
    least-of g m n = by (m ≤ᵇ n) , smaller-fits m n (suc g)
      where
      by : (d : Bool) → choose d m n ≤ g → (m ≤ g) ⊎ (n ≤ g)
      by true  = inl
      by false = inr

    most-of : (g m n : Nat) → (larger m n ≤ g → (m ≤ g) × (n ≤ g)) × (suc g ≤ larger m n → (suc g ≤ m) ⊎ (suc g ≤ n))
    most-of g m n = by (m ≤ᵇ n) (tested m n) , on (m ≤ᵇ n)
      where
      by : (d : Bool) → Means m n d → choose d n m ≤ g → (m ≤ g) × (n ≤ g)
      by true  l k = ≤-trans m n g l k , k
      by false l k = k , ≤-trans n m g (≤-trans n (suc n) m (before n) l) k
      on : (d : Bool) → suc g ≤ choose d n m → (suc g ≤ m) ⊎ (suc g ≤ n)
      on true  = inr
      on false = inl

  -- One number alone is both ends.
  by-ends-one : Cut 1 1 (by-ends p 0 0)
  by-ends-one g = enough , few
    where
    enough : smaller (p 0) (p 0) ≤ g → 1 ≤ under g 0 1
    enough k = by (fst (least-of g (p 0) (p 0)) k)
      where
      is : p 0 ≤ g → 1 ≤ under g 0 1
      is l = subst (λ z → 1 ≤ z) (sym (all-under g 0 1 λ { zero _ _ → l ; (suc v) _ () })) tt
      by : (p 0 ≤ g) ⊎ (p 0 ≤ g) → 1 ≤ under g 0 1
      by (inl l) = is l
      by (inr l) = is l
    few : suc g ≤ smaller (p 0) (p 0) → under g 0 1 ≤ 0
    few k = reflexive (none-under g 0 1 λ { zero _ _ → fst (snd (least-of g (p 0) (p 0)) k) ; (suc v) _ () })

  module _ (n q : Nat) (same : (v : Nat) → 1 ≤ v → v ≤ n → p v ≡ q) (first : p 0 ≤ q) (last : p (suc n) ≤ q) where
    private
      -- The first one, the n between, and the last one
      three : (g : Nat) → under g 0 (suc (suc n)) ≡ choose (p 0 ≤ᵇ g) 1 0 + (under g 1 n + choose (p (suc n) ≤ᵇ g) 1 0)
      three g = cong (choose (p 0 ≤ᵇ g) 1 0 +_) (trans (cong (under g 1) (+-comm 1 n)) (trans (under-+ g 1 n 1) (cong (under g 1 n +_) (+-zero (choose (p (suc n) ≤ᵇ g) 1 0)))))

      one : (g u : Nat) → u ≤ g → choose (u ≤ᵇ g) 1 0 ≡ 1
      one g u l = cong (λ d → choose d 1 0) (test-true u g l)

      no-one : (g u : Nat) → suc g ≤ u → choose (u ≤ᵇ g) 1 0 ≡ 0
      no-one g u l = cong (λ d → choose d 1 0) (test-false u g l)

      up-to-one : (g u : Nat) → choose (u ≤ᵇ g) 1 0 ≤ 1
      up-to-one g u = by (u ≤ᵇ g)
        where
        by : (d : Bool) → choose d 1 0 ≤ 1
        by true  = tt
        by false = tt

      none-between : (g : Nat) → suc g ≤ q → under g 1 n ≡ 0
      none-between g k = none-under g 1 n λ v a u → subst (suc g ≤_) (sym (same v a u)) k

    by-ends-cut : (i : Nat) → i ≤ suc n → Cut (suc (suc n)) (suc i) (by-ends p (suc n) i)
    by-ends-cut zero l g = enough , few
      where
      A B : Nat
      A = choose (p 0 ≤ᵇ g) 1 0
      B = choose (p (suc n) ≤ᵇ g) 1 0
      enough : smaller (p 0) (p (suc n)) ≤ g → 1 ≤ under g 0 (suc (suc n))
      enough k = subst (1 ≤_) (sym (three g)) (by (fst (least-of g (p 0) (p (suc n))) k))
        where
        by : (p 0 ≤ g) ⊎ (p (suc n) ≤ g) → 1 ≤ A + (under g 1 n + B)
        by (inl u) = subst (λ z → 1 ≤ z + (under g 1 n + B)) (sym (one g (p 0) u)) tt
        by (inr u) = ≤-trans 1 (under g 1 n + B) (A + (under g 1 n + B)) (subst (λ z → 1 ≤ under g 1 n + z) (sym (one g (p (suc n)) u)) (more (under g 1 n) 1)) (more A (under g 1 n + B))
      few : suc g ≤ smaller (p 0) (p (suc n)) → under g 0 (suc (suc n)) ≤ 0
      few k = by (snd (least-of g (p 0) (p (suc n))) k)
        where
        by : (suc g ≤ p 0) × (suc g ≤ p (suc n)) → under g 0 (suc (suc n)) ≤ 0
        by (u , v) = subst (_≤ 0) (sym (three g)) (+-mono A 0 (under g 1 n + B) 0 (reflexive (no-one g (p 0) u))
          (+-mono (under g 1 n) 0 B 0 (reflexive (none-between g (≤-trans (suc g) (p 0) q u first))) (reflexive (no-one g (p (suc n)) v))))
    by-ends-cut (suc zero) l g = enough , few
      where
      A B : Nat
      A = choose (p 0 ≤ᵇ g) 1 0
      B = choose (p (suc n) ≤ᵇ g) 1 0
      enough : larger (p 0) (p (suc n)) ≤ g → 2 ≤ under g 0 (suc (suc n))
      enough k = by (fst (most-of g (p 0) (p (suc n))) k)
        where
        by : (p 0 ≤ g) × (p (suc n) ≤ g) → 2 ≤ under g 0 (suc (suc n))
        by (u , v) = subst (2 ≤_) (sym (three g)) (+-mono 1 A 1 (under g 1 n + B) (reflexive (sym (one g (p 0) u)))
          (subst (λ z → 1 ≤ under g 1 n + z) (sym (one g (p (suc n)) v)) (more (under g 1 n) 1)))
      few : suc g ≤ larger (p 0) (p (suc n)) → under g 0 (suc (suc n)) ≤ 1
      few k = subst (_≤ 1) (sym (three g)) (by (snd (most-of g (p 0) (p (suc n))) k))
        where
        by : (suc g ≤ p 0) ⊎ (suc g ≤ p (suc n)) → A + (under g 1 n + B) ≤ 1
        by (inl u) = +-mono A 0 (under g 1 n + B) 1 (reflexive (no-one g (p 0) u))
          (+-mono (under g 1 n) 0 B 1 (reflexive (none-between g (≤-trans (suc g) (p 0) q u first))) (up-to-one g (p (suc n))))
        by (inr u) = +-mono A 1 (under g 1 n + B) 0 (up-to-one g (p 0))
          (+-mono (under g 1 n) 0 B 0 (reflexive (none-between g (≤-trans (suc g) (p (suc n)) q u last))) (reflexive (no-one g (p (suc n)) u)))
    by-ends-cut (suc (suc i)) l g = enough , few
      where
      A B : Nat
      A = choose (p 0 ≤ᵇ g) 1 0
      B = choose (p (suc n) ≤ᵇ g) 1 0
      some : p 1 ≡ q
      some = same 1 tt (≤-trans 1 (suc i) n tt l)
      enough : p 1 ≤ g → suc (suc (suc i)) ≤ under g 0 (suc (suc n))
      enough k = subst (suc (suc (suc i)) ≤_) (sym (all-under g 0 (suc (suc n)) λ v _ u → each v u)) l
        where
        within : q ≤ g
        within = subst (_≤ g) some k
        each : (v : Nat) → v ≤ suc n → p v ≤ g
        each zero    u = ≤-trans (p 0) q g first within
        each (suc v) u = by (splits v n u)
          where
          by : (v ≡ n) ⊎ (suc v ≤ n) → p (suc v) ≤ g
          by (inl e) = subst (λ z → p (suc z) ≤ g) (sym e) (≤-trans (p (suc n)) q g last within)
          by (inr w) = subst (_≤ g) (sym (same (suc v) tt w)) within
      few : suc g ≤ p 1 → under g 0 (suc (suc n)) ≤ suc (suc i)
      few k = subst (_≤ suc (suc i)) (sym (three g)) (+-mono A 1 (under g 1 n + B) (suc i) (up-to-one g (p 0))
        (+-mono (under g 1 n) 0 B (suc i) (reflexive (none-between g (subst (suc g ≤_) some k))) (≤-trans B 1 (suc i) (up-to-one g (p (suc n))) tt)))
