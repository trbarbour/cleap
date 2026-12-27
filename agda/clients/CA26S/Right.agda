{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S: the count and the stretch are right. For all worths above 0, every target, both
-- bounds and every fuel they give the answers of CA25L's two draws, in order.
module CA26S.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; status; _≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (ended; sign)
open import CA13D.General using (size)
open import CA24G.Price using (price; toll)
open import CA24G.Runs using (sift)
open import CA25L.Draws using (request₂; toll-whole)
open import CA25L.Enumerate using (line₂)
open import CA25L.Right using (any-worths)
open import CA26S.Line
open import CA26S.Points

------------------------------------------------------------------------
-- The slope

Slopes : Nat → Nat → Which → Set
Slopes k j (rising d)  = suc k ≡ suc j + suc d
Slopes k j (falling d) = suc j ≡ suc k + suc d
Slopes k j (level d)   = suc k ≡ suc j

slope-is : (k j : Nat) → Slopes k j (slope k j)
slope-is k j = by (k ≤ᵇ j) (tested k j)
  where
  apart : (a b : Nat) → suc a ≤ b → suc b ≡ suc a + suc (b - suc a)
  apart a b l = trans (cong suc (sym (restores b (suc a) l))) (cong suc (sym (+-suc a (b - suc a))))
  by : (d : Bool) → Means k j d → Slopes k j (choose d (choose (j ≤ᵇ k) (level 0) (falling (j - suc k))) (rising (k - suc j)))
  by false l = apart j k l
  by true  l = on (j ≤ᵇ k) (tested j k)
    where
    on : (d : Bool) → Means j k d → Slopes k j (choose d (level 0) (falling (j - suc k)))
    on true  r = cong suc (only-one k j l r)
    on false r = apart k j r

private
  spread : (i p q : Nat) → i * (p + q) ≡ i * p + i * q
  spread zero    p q = refl
  spread (suc i) p q = trans (cong ((p + q) +_) (spread i p q)) (arrange (p ∷ q ∷ i * p ∷ i * q ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3)) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3)) refl)

  -- A test and what it stands for
  decides : (p q : Nat) → p ≤ q → (p ≤ᵇ q) ≡ true
  decides = test-true

  refuses : (p q : Nat) → (p ≤ q → ⊥) → (p ≤ᵇ q) ≡ false
  refuses p q h = by (p ≤ᵇ q) (tested p q)
    where
    by : (d : Bool) → Means p q d → d ≡ false
    by true  l = ⊥-elim (h l)
    by false l = refl

  positive : (n : Nat) → 1 ≤ n → sign n ≡ 1
  positive (suc n) l = refl

------------------------------------------------------------------------
-- One line of points

module _ (b c fuel x y k j n : Nat) (low : x ≤ b) (last-x : suc n * suc k ≤ x) (last-y : y + suc n * suc j ≤ c) where

  private
    need have : Nat
    need = 2 + (b + c)
    have = fuel + (x + y)

    P : Nat × Nat → Bool
    P = passes b c fuel

    Pays : Nat → Set
    Pays i = need + i * suc k ≤ have + i * suc j

    pt : Nat → Nat × Nat
    pt = point x y k j

    -- The price between the ends
    module _ (i : Nat) (from : 1 ≤ i) (to : i ≤ n) where
      private
        u v : Nat
        u = x - i * suc k
        v = y + i * suc j

        inside : suc i * suc k ≤ x
        inside = ≤-trans (suc i * suc k) (suc n * suc k) x (*-mono (suc k) (suc i) (suc n) to) last-x

        i-low : i * suc k ≤ x
        i-low = ≤-trans (i * suc k) (suc i * suc k) x (more (suc k) (i * suc k)) inside

        u-is : i * suc k + u ≡ x
        u-is = restores x (i * suc k) i-low

        u-positive : 1 ≤ u
        u-positive = ≤-trans 1 (suc k) u tt (≤-cancel (i * suc k) (suc k) u (subst (i * suc k + suc k ≤_) (sym u-is) (subst (_≤ x) (+-comm (suc k) (i * suc k)) inside)))

        v-positive : 1 ≤ v
        v-positive = ≤-trans 1 (i * suc j) v (≤-trans 1 (1 * suc j) (i * suc j) tt (*-mono (suc j) 1 i from)) (more y (i * suc j))

        u-low : u ≤ b
        u-low = ≤-trans u x b (subst (u ≤_) u-is (more (i * suc k) u)) low

        v-low : v ≤ c
        v-low = ≤-trans v (y + suc n * suc j) c (+-mono y y (i * suc j) (suc n * suc j) (≤-refl y) (*-mono (suc j) i (suc n) (≤-trans i n (suc n) to (more 1 n)))) last-y

      price-is : price b c (u , v) + (x + y + i * suc j) ≡ need + i * suc k
      price-is = trans (cong (λ w → price b c (u , v) + (w + y + i * suc j)) (sym u-is))
        (trans (arrange (toll b u ∷ toll c v ∷ i * suc k ∷ u ∷ y ∷ i * suc j ∷ []) ((# 0 ⊕ # 1) ⊕ ((# 2 ⊕ # 3) ⊕ # 4 ⊕ # 5)) (((# 3 ⊕ # 0) ⊕ ((# 4 ⊕ # 5) ⊕ # 1)) ⊕ # 2) refl)
        (cong (_+ i * suc k) (trans (cong (_+ (v + toll c v)) (trans (toll-whole b u u-low) (cong (b +_) (positive u u-positive))))
          (trans (cong ((b + 1) +_) (trans (toll-whole c v v-low) (cong (c +_) (positive v v-positive))))
            (arrange (b ∷ 1 ∷ c ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 1)) (# 1 ⊕ # 1 ⊕ (# 0 ⊕ # 2)) refl)))))

      pays-to : Pays i → P (pt i) ≡ true
      pays-to p = decides (price b c (u , v)) fuel (≤-cancel (x + y + i * suc j) (price b c (u , v)) fuel
        (subst (_≤ (x + y + i * suc j) + fuel) (trans (sym price-is) (+-comm (price b c (u , v)) (x + y + i * suc j)))
          (subst (need + i * suc k ≤_) (trans (+-assoc fuel (x + y) (i * suc j)) (+-comm fuel (x + y + i * suc j))) p)))

      pays-not : (Pays i → ⊥) → P (pt i) ≡ false
      pays-not h = refuses (price b c (u , v)) fuel λ l → h (subst (_≤ have + i * suc j) price-is
        (subst (price b c (u , v) + (x + y + i * suc j) ≤_) (sym (+-assoc fuel (x + y) (i * suc j))) (+-mono (price b c (u , v)) fuel (x + y + i * suc j) (x + y + i * suc j) l (≤-refl (x + y + i * suc j)))))

    Middle : Which → Set
    Middle w = sift P (stretch x y k j 1 n) ≡ stretch x y k j (fst (inner w need have n)) (snd (inner w need have n))

    below : (i n : Nat) → suc i ≤ 1 + n → i ≤ n
    below i n l = l

    -- The first u pass and the others don't.
    front-passes : (u : Nat) → u ≤ n → ((i : Nat) → 1 ≤ i → i ≤ u → i ≤ n → Pays i) → ((i : Nat) → 1 ≤ i → suc u ≤ i → i ≤ n → Pays i → ⊥)
                 → sift P (stretch x y k j 1 n) ≡ stretch x y k j 1 u
    front-passes u l yes no = trans (cong (λ z → sift P (stretch x y k j 1 z)) (sym (restores n u l)))
      (trans (cong (sift P) (stretch-++ x y k j 1 u (n - u)))
      (trans (sift-++ P (stretch x y k j 1 u) (stretch x y k j (1 + u) (n - u)))
      (trans (cong (_++ sift P (stretch x y k j (1 + u) (n - u))) (sift-all x y k j P 1 u λ i f t → pays-to i f (≤-trans i u n t l) (yes i f t (≤-trans i u n t l))))
      (trans (cong (stretch x y k j 1 u ++_) (sift-none x y k j P (1 + u) (n - u) λ i f t →
          let t′ = subst (i ≤_) (restores n u l) t ; f′ = ≤-trans 1 (1 + u) i tt f in pays-not i f′ t′ (no i f′ f t′)))
        (nothing-more (stretch x y k j 1 u))))))
      where
      nothing-more : {A : Set} (vs : List A) → vs ++ [] ≡ vs
      nothing-more []       = refl
      nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

    -- The first u don't pass and the others do.
    end-passes : (u : Nat) → u ≤ n → ((i : Nat) → 1 ≤ i → i ≤ u → i ≤ n → Pays i → ⊥) → ((i : Nat) → 1 ≤ i → suc u ≤ i → i ≤ n → Pays i)
               → sift P (stretch x y k j 1 n) ≡ stretch x y k j (suc u) (n - u)
    end-passes u l no yes = trans (cong (λ z → sift P (stretch x y k j 1 z)) (sym (restores n u l)))
      (trans (cong (sift P) (stretch-++ x y k j 1 u (n - u)))
      (trans (sift-++ P (stretch x y k j 1 u) (stretch x y k j (1 + u) (n - u)))
      (trans (cong (_++ sift P (stretch x y k j (1 + u) (n - u))) (sift-none x y k j P 1 u λ i f t → pays-not i f (≤-trans i u n t l) (no i f t (≤-trans i u n t l))))
        (sift-all x y k j P (1 + u) (n - u) λ i f t →
          let t′ = subst (i ≤_) (restores n u l) t ; f′ = ≤-trans 1 (1 + u) i tt f in pays-to i f′ t′ (yes i f′ f t′)))))

    ----------------------------------------------------------------------
    -- Rising, falling, level

    middle-is : (w : Which) → Slopes k j w → Middle w
    middle-is (rising d) s = front-passes m (fst fit) yes no
      where
      q m : Nat
      q = quotient (have - need) d
      m = smaller n q
      fit : (m ≤ n) × (m ≤ q)
      fit = smaller-fits n q m (≤-refl m)
      -- i j is taken from both sides.
      linear : (i : Nat) → i * suc j + (need + i * suc d) ≡ need + i * suc k
      linear i = trans (arrange (i * suc j ∷ need ∷ i * suc d ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl) (cong (need +_) (trans (sym (spread i (suc j) (suc d))) (cong (i *_) (sym s))))
      yes : (i : Nat) → 1 ≤ i → i ≤ m → i ≤ n → Pays i
      yes i f t _ = subst (_≤ have + i * suc j) (linear i) (subst (i * suc j + (need + i * suc d) ≤_) (+-comm (i * suc j) have) (+-mono (i * suc j) (i * suc j) (need + i * suc d) have (≤-refl (i * suc j)) (fill (need ≤ᵇ have) (tested need have))))
        where
        small : i * suc d ≤ have - need
        small = quotient-fits (have - need) d i (≤-trans i m q t (snd fit))
        fill : (z : Bool) → Means need have z → need + i * suc d ≤ have
        fill true  l = subst (need + i * suc d ≤_) (restores have need l) (+-mono need need (i * suc d) (have - need) (≤-refl need) small)
        fill false l = ⊥-elim (never 0 (≤-trans 1 (i * suc d) 0 (≤-trans 1 (1 * suc d) (i * suc d) tt (*-mono (suc d) 1 i f)) (subst (i * suc d ≤_) (nothing-left have need (≤-trans have (suc have) need (more 1 have) l)) small)))
      no : (i : Nat) → 1 ≤ i → suc m ≤ i → i ≤ n → Pays i → ⊥
      no i f t r p = never m (≤-trans (suc m) i m t (smaller-greatest n q i r (quotient-greatest (have - need) d i
          (≤-cancel need (i * suc d) (have - need) (subst (need + i * suc d ≤_) (sym (restores have need enough)) total)))))
        where
        total : need + i * suc d ≤ have
        total = ≤-cancel (i * suc j) (need + i * suc d) have (subst (_≤ i * suc j + have) (sym (linear i)) (subst (need + i * suc k ≤_) (+-comm have (i * suc j)) p))
        enough : need ≤ have
        enough = ≤-trans need (need + i * suc d) have (subst (need ≤_) (+-comm (i * suc d) need) (more (i * suc d) need)) total
    middle-is (falling d) s = by (roundup (need - have) d) refl
      where
      linear : (i : Nat) → have + i * suc j ≡ i * suc k + (have + i * suc d)
      linear i = trans (cong (have +_) (trans (cong (i *_) s) (spread i (suc k) (suc d)))) (arrange (have ∷ i * suc k ∷ i * suc d ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
      yes : (i : Nat) → roundup (need - have) d ≤ i → Pays i
      yes i t = subst (need + i * suc k ≤_) (sym (linear i)) (subst (_≤ i * suc k + (have + i * suc d)) (+-comm (i * suc k) need)
        (+-mono (i * suc k) (i * suc k) need (have + i * suc d) (≤-refl (i * suc k)) (difference-covers need have (i * suc d) (roundup-covers (need - have) d i t))))
      no : (i : Nat) → suc i ≤ roundup (need - have) d → Pays i → ⊥
      no i t p = never i (≤-trans (suc i) (roundup (need - have) d) i t (roundup-least (need - have) d i (difference-least need have (i * suc d)
        (≤-cancel (i * suc k) need (have + i * suc d) (subst (_≤ i * suc k + (have + i * suc d)) (+-comm need (i * suc k)) (subst (need + i * suc k ≤_) (linear i) p))))))
      by : (r : Nat) → r ≡ roundup (need - have) d → Middle (falling d)
      by r q = trans (on r q) (cong (λ z → stretch x y k j (fst (from-number n z)) (snd (from-number n z))) q)
        where
        on : (r : Nat) → r ≡ roundup (need - have) d → sift P (stretch x y k j 1 n) ≡ stretch x y k j (fst (from-number n r)) (snd (from-number n r))
        on zero    q = front-passes n (≤-refl n) (λ i f t _ → yes i (subst (_≤ i) q tt)) (λ i f t r _ → never n (≤-trans (suc n) i n t r))
        on (suc r) q = pick (r ≤ᵇ n) (tested r n)
          where
          pick : (z : Bool) → Means r n z → sift P (stretch x y k j 1 n) ≡ stretch x y k j (suc r) (n - r)
          pick true  l = end-passes r l (λ i f t _ → no i (subst (suc i ≤_) q t)) (λ i f t _ → yes i (subst (_≤ i) q t))
          pick false l = trans (sift-none x y k j P 1 n λ i f t → pays-not i f t (no i (subst (suc i ≤_) q (≤-trans i n r t (≤-trans n (suc n) r (more 1 n) l)))))
            (cong (stretch x y k j (suc r)) (sym (nothing-left n r (≤-trans n (suc n) r (more 1 n) l))))
    middle-is (level _) s = by (need ≤ᵇ have) (tested need have)
      where
      linear : (i : Nat) → Pays i → need ≤ have
      linear i p = ≤-cancel (i * suc k) need have (subst (_≤ i * suc k + have) (+-comm need (i * suc k)) (subst (need + i * suc k ≤_) (trans (cong (λ z → have + i * z) (sym s)) (+-comm have (i * suc k))) p))
      by : (z : Bool) → Means need have z → sift P (stretch x y k j 1 n) ≡ stretch x y k j 1 (choose z n 0)
      by true  l = front-passes n (≤-refl n) (λ i f t _ → subst (need + i * suc k ≤_) (cong (λ z → have + i * z) s) (+-mono need have (i * suc k) (i * suc k) l (≤-refl (i * suc k)))) (λ i f t r _ → never n (≤-trans (suc n) i n t r))
      by false l = front-passes 0 tt (λ i f t _ → ⊥-elim (never 0 (≤-trans 1 i 0 f t))) (λ i f t r p → never have (≤-trans (suc have) need have l (linear i p)))

  middle-right : sift P (stretch x y k j 1 n) ≡ stretch x y k j (fst (middle (split b c fuel x y k j (suc n)))) (snd (middle (split b c fuel x y k j (suc n))))
  middle-right = middle-is (slope k j) (slope-is k j)

------------------------------------------------------------------------
-- The whole list

module _ (e m t b c fuel : Nat) where

  listed-right : listed b c fuel (prepare e m t b c) ≡ sift (passes b c fuel) (line₂ e m t b c)
  listed-right = trans (by (prepare e m t b c) (fits e m t b c)) (cong (sift (passes b c fuel)) (points-are e m t b c))
    where
    P : Nat × Nat → Bool
    P = passes b c fuel
    by : (f : Found) → Fits e m t b c f → listed b c fuel f ≡ sift P (points f)
    by none                    h = refl
    by (found x y k j zero)    h = tail (one-if (P (point x y k j 0)) (point x y k j 0))
      where
      tail : (vs : List (Nat × Nat)) → vs ++ [] ≡ vs
      tail []       = refl
      tail (v ∷ vs) = cong (v ∷_) (tail vs)
    by (found x y k j (suc n)) (l , p , q) = sym (trans (first-one (P (point x y k j 0)))
        (cong (one-if (P (point x y k j 0)) (point x y k j 0) ++_)
          (trans (cong (λ z → sift P (stretch x y k j 1 z)) (+-comm 1 n))
          (trans (cong (sift P) (stretch-++ x y k j 1 n 1))
          (trans (sift-++ P (stretch x y k j 1 n) (stretch x y k j (1 + n) 1))
            (cong (_++ sift P (stretch x y k j (1 + n) 1)) (middle-right b c fuel x y k j n l p q)))))))
      where
      first-one : (d : Bool) → choose d (point x y k j 0 ∷ sift P (stretch x y k j 1 (suc n))) (sift P (stretch x y k j 1 (suc n))) ≡ one-if d (point x y k j 0) ++ sift P (stretch x y k j 1 (suc n))
      first-one true  = refl
      first-one false = refl

  -- The answers of the draws and their status
  answers-right : request₂ e m t b c fuel ≡ outcome (listed b c fuel (prepare e m t b c)) (ended ((b + c) ≤ᵇ fuel))
  answers-right = trans (any-worths e m t b c fuel) (cong (λ vs → outcome vs (ended ((b + c) ≤ᵇ fuel))) (sym listed-right))

  -- Their number, without the list
  counted-right : counted b c fuel (prepare e m t b c) ≡ size (answers (request₂ e m t b c fuel))
  counted-right = trans (by (prepare e m t b c)) (cong (λ o → size (answers o)) (sym answers-right))
    where
    by : (f : Found) → counted b c fuel f ≡ size (listed b c fuel f)
    by none              = refl
    by (found x y k j n) = sym (trans (size-++ (first s) (stretch x y k j (fst (middle s)) (snd (middle s)) ++ last s))
      (cong (size (first s) +_) (trans (size-++ (stretch x y k j (fst (middle s)) (snd (middle s))) (last s))
        (cong (_+ size (last s)) (stretch-size x y k j (fst (middle s)) (snd (middle s)))))))
      where
      s = split b c fuel x y k j n
