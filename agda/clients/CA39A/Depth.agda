{-# OPTIONS --safe --cubical-compatible #-}

module CA39A.Depth where

open import Agda.Builtin.Nat using (_-_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths
open import CA35B.Language using (Condition; ≤-self; ≤-up; less; back)

Draw = Nat → Maybe Bool

bit : Bool → Nat
bit true = 1
bit false = 0

sum : Nat → (Nat → Nat) → Nat
sum zero p = p 0
sum (suc n) p = p (suc n) + sum n p

plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
plus zero zero c d h g = g
plus zero (suc b) c d h g = ≤-up c (b + d) (plus 0 b c d tt g)
plus (suc a) (suc b) c d h g = plus a b c d h g

mono : (n : Nat) (p q : Nat → Nat) → ((i : Nat) → i ≤ n → p i ≤ q i) → sum n p ≤ sum n q
mono zero p q h = h 0 tt
mono (suc n) p q h = plus (p (suc n)) (q (suc n)) (sum n p) (sum n q)
  (h (suc n) (≤-self (suc n))) (mono n p q λ i l → h i (≤-up i n l))

split≤ : (i n : Nat) → i ≤ suc n → (i ≡ suc n) ⊎ (i ≤ n)
split≤ zero zero l = inr tt
split≤ zero (suc n) l = inr tt
split≤ (suc zero) zero l = inl refl
split≤ (suc i) (suc n) l with split≤ i n l
... | inl e = inl (cong suc e)
... | inr p = inr p

some : (n : Nat) (p : Nat → Bool) → (Σ Nat λ i → (i ≤ n) × (p i ≡ true)) ⊎
  ((i : Nat) → i ≤ n → p i ≡ false)
some zero p with p 0 in e
... | true = inl (0 , tt , e)
... | false = inr λ { zero _ → e }
some (suc n) p with p (suc n) in e
... | true = inl (suc n , ≤-self n , e)
... | false with some n p
...   | inl (i , l , r) = inl (i , ≤-up i n l , r)
...   | inr h = inr λ i l → go i (split≤ i n l)
  where
  go : (i : Nat) → (i ≡ suc n) ⊎ (i ≤ n) → p i ≡ false
  go ._ (inl refl) = e
  go i (inr r) = h i r

active : Condition → Nat → Bool
active H x = not (every x λ y → not (H x y))

hit : (H : Condition) (x y : Nat) → y ≤ x → H x y ≡ true → active H x ≡ true
hit H x y l r with every x (λ i → not (H x i)) in e
... | false = refl
... | true = never r (not-true _ (every-is x _ e y l))

witness : (H : Condition) (x : Nat) → active H x ≡ true → Σ Nat λ y → (y ≤ x) × (H x y ≡ true)
witness H x h with some x (H x)
... | inl w = w
... | inr g = never h (cong not (is-every x (λ i → not (H x i)) λ i l → is-false (g i l)))

-- At each step x is the remaining bound. The y coordinate stays absolute.
tail : Condition → Condition
tail H x y = H (suc x) y

end skip : Nat → Condition → Bool
end m H = every m λ x → every x λ y → not (H (suc x) y)
skip m H = every m λ x → not (H (suc x) (suc x))

best : Nat → Condition → Draw
best zero H j = nothing
best (suc m) H zero = choose (end m H) (skip m H)
best (suc m) H (suc j) = best m (tail H) j

row : Draw → Condition
row d x y = keeps d x (x - y)

shift : (d : Draw) (x y : Nat) → y ≤ x → row d (suc x) y ≡ (not-yes (d 0) && row (later d) x y)
shift d x y l = cong (keeps d (suc x)) (step x y l)
  where
  step : (a b : Nat) → b ≤ a → suc a - b ≡ suc (a - b)
  step a zero p = refl
  step (suc a) (suc b) p = step a b p

top : (d : Draw) (x : Nat) → row d (suc x) (suc x) ≡ not-no (d 0)
top d x = cong (keeps d (suc x)) (back (suc x) 0 tt)

Covers : Nat → Condition → Draw → Set
Covers m H d = (x : Nat) → x ≤ m → (y : Nat) → y ≤ x → H x y ≡ true → row d x y ≡ true

covers : (m : Nat) (H : Condition) → Covers m H (best m H)
covers m H zero l zero p h = refl
covers (suc m) H (suc x) l y p h with split≤ y x p
... | inl refl = trans (top (best (suc m) H) x) (go (end m H) (skip m H) refl)
  where
  go : (a b : Bool) → skip m H ≡ b → not-no (choose a b) ≡ true
  go true b e = refl
  go false false e = refl
  go false true e = never h (not-true _ (every-is m _ e x l))
... | inr r = trans (shift (best (suc m) H) x y r)
  (both-true (go (end m H) (skip m H) refl) (covers m (tail H) x l y r h))
  where
  go : (a b : Bool) → end m H ≡ a → not-yes (choose a b) ≡ true
  go false false e = refl
  go false true e = refl
  go true b e = never h (not-true _ (every-is x _ (every-is m _ e x l) y r))

mass : (Nat → Bool) → Nat → Nat
mass p n = sum n λ i → bit (p i)

size : Draw → Nat → Nat
size d x = mass (row d x) x

zeroes : (n : Nat) → sum n (λ _ → 0) ≡ 0
zeroes zero = refl
zeroes (suc n) = zeroes n

same : (n : Nat) (p q : Nat → Nat) → ((i : Nat) → i ≤ n → p i ≡ q i) → sum n p ≡ sum n q
same zero p q h = h 0 tt
same (suc n) p q h rewrite h (suc n) (≤-self n) = cong (q (suc n) +_) (same n p q λ i l → h i (≤-up i n l))

positive : (n : Nat) (p : Nat → Bool) (i : Nat) → i ≤ n → p i ≡ true → 1 ≤ mass p n
positive zero p zero l h rewrite h = tt
positive (suc n) p i l h with split≤ i n l
... | inl refl rewrite h = tt
... | inr r with p (suc n)
...   | true = tt
...   | false = positive n p i r h

one : (d : Draw) (x : Nat) → 1 ≤ size d x
one d x = let k , l , h = gives d x in positive x (row d x) (x - k) (less x k)
  (trans (cong (keeps d x) (back x k l)) h)

cost : Maybe Bool → Nat → Nat
cost a n = bit (not-no a) + (bit (not-yes a) Agda.Builtin.Nat.* n)

step-size : (d : Draw) (x : Nat) → size d (suc x) ≡ cost (d 0) (size (later d) x)
step-size d x rewrite top d x = cong (bit (not-no (d 0)) +_)
  (trans (same x _ (λ i → bit (not-yes (d 0) && row (later d) x i))
    (λ i l → cong bit (shift d x i l))) (go (not-yes (d 0))))
  where
  go : (a : Bool) → mass (λ i → a && row (later d) x i) x ≡ bit a Agda.Builtin.Nat.* size (later d) x
  go false = zeroes x
  go true = sym (right (size (later d) x))
    where
    right : (n : Nat) → n + 0 ≡ n
    right zero = refl
    right (suc n) = cong suc (right n)

minimum-row : (m : Nat) (H : Condition) (d : Draw) → Covers m H d →
  (x : Nat) → x ≤ m → size (best m H) x ≤ size d x
minimum-row m H d h zero l = tt
minimum-row (suc m) H d h (suc x) l rewrite step-size (best (suc m) H) x | step-size d x =
  go (end m H) (skip m H) (d 0) refl refl refl
  where
  no-end : not-yes (d 0) ≡ false → end m H ≡ true
  no-end e = is-every m _ λ i r → is-every i _ λ j s → is-false
    (absent i r j s (H (suc i) j) refl)
    where
    absent : (i : Nat) → i ≤ m → (j : Nat) → j ≤ i → (a : Bool) → H (suc i) j ≡ a → a ≡ false
    absent i r j s false p = refl
    absent i r j s true p = never (h (suc i) r j (≤-up j i s) p)
      (trans (shift d i j s) (cong (_&& row (later d) i j) e))

  no-stop : not-no (d 0) ≡ false → skip m H ≡ true
  no-stop e = is-every m _ λ i r → is-false (absent i r (H (suc i) (suc i)) refl)
    where
    absent : (i : Nat) → i ≤ m → (a : Bool) → H (suc i) (suc i) ≡ a → a ≡ false
    absent i r false p = refl
    absent i r true p = never (h (suc i) r (suc i) (≤-self i) p) (trans (top d i) e)

  more : Covers m (tail H) (later d)
  more i r j s p = and-right (not-yes (d 0)) _
    (trans (sym (shift d i j s)) (h (suc i) r j (≤-up j i s) p))

  a₁ = size (best m (tail H)) x
  a₂ = size (later d) x
  ih : a₁ + 0 ≤ a₂ + 0
  ih = plus a₁ a₂ 0 0 (minimum-row m (tail H) (later d) more x l) tt

  go : (u v : Bool) (a : Maybe Bool) → end m H ≡ u → skip m H ≡ v → d 0 ≡ a →
    cost (choose u v) a₁ ≤ cost a a₂
  go true v a p q e = subst (λ z → 1 ≤ z) (trans (step-size d x) (cong (λ z → cost z a₂) e)) (one d (suc x))
  go false v (just false) p q e = never (no-end (cong not-yes e)) p
  go false false (just true) p q e = never (no-stop (cong not-no e)) q
  go false true (just true) p q e = ih
  go false false nothing p q e = ih
  go false true nothing p q e = ≤-up (a₁ + 0) (a₂ + 0) ih
