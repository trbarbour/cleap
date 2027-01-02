{-# OPTIONS --safe --cubical-compatible #-}

-- Three compulsory stops in one active row suffice. Search in ascending
-- order, independently for each stop, then for a row missing all three.
module CA39B.Stops where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (cong; sym; trans)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths
open import CA35B.Language using (Condition; Fits; ≤-up; ≤-self; less; back)
open import CA36A.Wider using (pair-at)
open import CA38B.Choose using (or-both; Double; double-guard)
open import CA35B.Language using (list; about-x; about-y; exact)

any : Nat → (Nat → Bool) → Bool
any n p = not (every n λ i → not (p i))

some : (n : Nat) (p : Nat → Bool) → any n p ≡ true → Σ Nat λ i → (i ≤ n) × (p i ≡ true)
some zero p h with p 0 in e
... | true = 0 , tt , e
some (suc n) p h with p 0 in e
... | true = 0 , tt , e
... | false = let i , l , q = some n (later p) h in suc i , l , q

-- A depth-k witness has positive y, hence its draw really asks question k.
-- In contrast, y = 0 suffices to establish activity in the last test.
holes : Condition → Nat → Bool
holes H x = not (H x x) && not (H x (x - 1)) && not (H x (x - 2)) && any x (H x)

test : Condition → Nat → Bool
test H b = any (3 + b) (λ i → H (1 + i) (1 + i))
        && any (2 + b) (λ i → H (2 + i) (1 + i))
        && any (1 + b) (λ i → H (3 + i) (1 + i))
        && any (1 + b) (λ i → holes H (3 + i))

early : Condition → Nat → Bool
early H (suc (suc (suc (suc b)))) = test H b
early H _ = false

same-stop : (d : Nat → Maybe Bool) (k i j : Nat) →
  keeps d (k + suc i) k ≡ keeps d (k + suc j) k
same-stop d zero i j = refl
same-stop d (suc k) i j = cong (not-yes (d 0) &&_) (same-stop (later d) k i j)

different : (x : Nat) → x ≡ suc x → ⊥
different (suc x) e = different x (cong (_- 1) e)

twice : (x : Nat) → x ≡ suc (suc x) → ⊥
twice (suc x) e = twice x (cong (_- 1) e)

-- Three different second coordinates cannot all come from two pairs.
three : (x v w : Nat) → ((x ≡ v) ⊎ (x ≡ w)) → ((suc x ≡ v) ⊎ (suc x ≡ w)) →
  ((suc (suc x) ≡ v) ⊎ (suc (suc x) ≡ w)) → ⊥
three x v w (inl a) (inl b) c = different x (trans a (sym b))
three x v w (inr a) (inr b) c = different x (trans a (sym b))
three x v w (inl a) (inr b) (inl c) = twice x (trans a (sym c))
three x v w (inr a) (inl b) (inr c) = twice x (trans a (sym c))
three x v w (inl a) (inr b) (inr c) = different (suc x) (trans b (sym c))
three x v w (inr a) (inl b) (inl c) = different (suc x) (trans b (sym c))

equal : (x y : Nat) → (x == y) ≡ true → x ≡ y
equal zero zero e = refl
equal (suc x) (suc y) e = cong suc (equal x y e)

hole : (H : Condition) (u v w z x y : Nat) → H x y ≡ false → or-both u v w z H x y ≡ true →
  (y ≡ v) ⊎ (y ≡ z)
hole H u v w z x y no yes rewrite no with pair-at u v x y in e
... | true = inl (equal y v (and-right (x == u) _ e))
... | false = inr (equal y z (and-right (x == w) _ yes))

unpack : {a b c d : Bool} → (a && b && c && d) ≡ true →
  (a ≡ true) × (b ≡ true) × (c ≡ true) × (d ≡ true)
unpack {true} {true} {true} h = refl , refl , refl , h

reject : (H : Condition) (b : Nat) → test H b ≡ true → Double H (4 + b) → ⊥
reject H b h (double-guard u v w z _ _ n) =
  three (1 + j) v z (missing 2 tt p₂ (stop 2 (1 + b) (λ i l → l) a₂ j))
    (missing 1 tt p₁ (stop 1 (2 + b) (λ i l → l) a₁ (1 + j)))
    (missing 0 tt p₀ (stop 0 (3 + b) (λ i l → l) a₀ (2 + j)))
  where
  a = unpack h
  a₀ = fst a
  a₁ = fst (snd a)
  a₂ = fst (snd (snd a))
  row = some (1 + b) (λ i → holes H (3 + i)) (snd (snd (snd a)))
  j = fst row
  x = 3 + j
  l : x ≤ 4 + b
  l = fst (snd row)
  p = unpack (snd (snd row))
  p₀ = fst p
  p₁ = fst (snd p)
  p₂ = fst (snd (snd p))
  f = about-x (list n) (4 + b)
  d = about-y (list n)

  wanted : (i y : Nat) → i ≤ 4 + b → y ≤ i → H i y ≡ true →
    (keeps f (4 + b) ((4 + b) - i) && keeps d i (i - y)) ≡ true
  wanted i y r s q = trans (exact n i y r s) (extend (H i y) q)
    where
    extend : (t : Bool) → t ≡ true → ((t || pair-at u v i y) || pair-at w z i y) ≡ true
    extend true _ = refl

  present : keeps f (4 + b) ((4 + b) - x) ≡ true
  present = let y , r , q = some x (H x) (snd (snd (snd p))) in
    and-left _ _ (wanted x y l r q)

  stop : (k m : Nat) → ((i : Nat) → i ≤ m → k + suc i ≤ 4 + b) →
    any m (λ i → H (k + suc i) (suc i)) ≡ true → (t : Nat) → keeps d (k + suc t) k ≡ true
  stop k m bound seen t = let i , r , q = some m (λ i → H (k + suc i) (suc i)) seen in
    trans (same-stop d k t i) (trans (sym (cong (keeps d (k + suc i)) (minus k (suc i))))
      (and-right (keeps f (4 + b) ((4 + b) - (k + suc i))) _ (wanted (k + suc i) (suc i) (bound i r) (le k (suc i)) q)))
    where
    le : (k y : Nat) → y ≤ k + y
    le zero y = ≤-self y
    le (suc k) y = ≤-up y (k + y) (le k y)
    minus : (k y : Nat) → (k + y) - y ≡ k
    minus k zero = right k
      where
      right : (i : Nat) → i + 0 ≡ i
      right zero = refl
      right (suc i) = cong suc (right i)
    minus k (suc y) = trans (cong (_- suc y) (up k y)) (minus k y)
      where
      up : (i j : Nat) → i + suc j ≡ suc (i + j)
      up zero j = refl
      up (suc i) j = cong suc (up i j)

  missing : (k : Nat) → k ≤ x → not (H x (x - k)) ≡ true → keeps d x k ≡ true →
    ((x - k) ≡ v) ⊎ ((x - k) ≡ z)
  missing k r absent kept = hole H u v w z x (x - k) (not-true _ absent)
    (trans (sym (exact n x (x - k) l (less x k))) (both-true present
      (trans (cong (keeps d x) (back x k r)) kept)))

impossible : (H : Condition) (b : Nat) → early H b ≡ true → Double H b → ⊥
impossible H (suc (suc (suc (suc b)))) = reject H b
impossible H zero ()
impossible H (suc zero) ()
impossible H (suc (suc zero)) ()
impossible H (suc (suc (suc zero))) ()
