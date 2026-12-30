{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: requests that are never refused, whatever the bounds are, and what the pairs of a result
-- tell about x and y.
module CA35B.Supported where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime hiding (exact; run)
open import CA34A.Bundle using (weight)
open import CA35B.Depths
open import CA35B.Rows
open import CA35B.Language
open import CA35B.Run

private
  sure : (n : Nat) → (n == n) ≡ true
  sure zero    = refl
  sure (suc n) = sure n

  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal zero    (suc n) e = never refl (sym e)
  equal (suc m) zero    e = never refl (sym e)
  equal (suc m) (suc n) e = cong suc (equal m n e)

  larger : (x a : Nat) → a ≤ x → (suc x == a) ≡ false
  larger x       zero    h = refl
  larger zero    (suc a) h = ⊥-elim h
  larger (suc x) (suc a) h = larger x a h

  smaller : (x a : Nat) → a ≤ x → (a == suc x) ≡ false
  smaller x       zero    h = refl
  smaller zero    (suc a) h = ⊥-elim h
  smaller (suc x) (suc a) h = smaller x a h

  +0 : (n : Nat) → (n + 0) ≡ n
  +0 zero    = refl
  +0 (suc n) = cong suc (+0 n)

  +suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +suc zero    n = refl
  +suc (suc m) n = cong suc (+suc m n)

  much-more : (a k : Nat) → (a == (a + suc k)) ≡ false
  much-more zero    k = refl
  much-more (suc a) k = much-more a k

  or-true : (a : Bool) → (a || true) ≡ true
  or-true true  = refl
  or-true false = refl

------------------------------------------------------------------------
-- 1. Never refused

Supported : Request → Nat → Set
Supported r b = No-names (meant r) b → ⊥

not-refused : (s : Supply) (r : Request) (b t c fuel : Nat) → Supported r b → interpret s r b t c fuel ≡ nothing → ⊥
not-refused s r b t c fuel ok e = ok (subst (Honest r b t c) e (interpret-right s r b t c fuel))

-- Absolute, with a settled bound: x is u, and any condition on y that some y up to u meets
settled-bound : (r : Request) (b u : Nat) (P : Nat → Bool) → u ≤ b → ((x y : Nat) → y ≤ x → meant r x y ≡ ((x == u) && P y))
              → (y : Nat) → y ≤ u → P y ≡ true → Supported r b
settled-bound r b u P u≤ m y y≤ p un =
  let f , is-f = one-draw (λ j → (b - j) == u) b (b - u) (less b u) (trans (cong (_== u) (back b u u≤)) (sure u))
      d , is-d = one-draw (λ j → P (u - j)) u (u - y) (less u y) (trans (cong P (back u y y≤)) p)
  in un f d λ x y x≤ y≤ → trans (cong (_&& keeps d x (x - y)) (trans (is-f (b - x) (less b x)) (cong (_== u) (back b x x≤))))
    (trans (at x y y≤ d is-d (x == u) refl) (sym (m x y y≤)))
  where
  at : (x y : Nat) → y ≤ x → (d : Nat → Maybe Bool) → ((j : Nat) → j ≤ u → keeps d u j ≡ P (u - j)) → (a : Bool) → (x == u) ≡ a → ((x == u) && keeps d x (x - y)) ≡ ((x == u) && P y)
  at x y y≤ d h false e = trans (cong (_&& keeps d x (x - y)) e) (sym (cong (_&& P y) e))
  at x y y≤ d h true  e = cong ((x == u) &&_) (subst (λ u → ((j : Nat) → j ≤ u → keeps d u j ≡ P (u - j)) → keeps d x (x - y) ≡ P y) (equal x u e)
    (λ h → trans (h (x - y) (less x y)) (cong P (back x y y≤))) h)

private
  and-true : (a : Bool) → (a && true) ≡ a
  and-true true  = refl
  and-true false = refl

-- Relative: one statement about the number below x, at every bound
private
  up-to-yes only-no : Nat → Nat → Maybe Bool
  up-to-yes zero    zero    = just false
  up-to-yes zero    (suc j) = nothing
  up-to-yes (suc k) zero    = just true
  up-to-yes (suc k) (suc j) = up-to-yes k j
  only-no zero    zero    = just true
  only-no zero    (suc j) = nothing
  only-no (suc k) zero    = nothing
  only-no (suc k) (suc j) = only-no k j

  all-open : (x j : Nat) → keeps (λ _ → nothing) x j ≡ true
  all-open zero    j       = refl
  all-open (suc x) zero    = refl
  all-open (suc x) (suc j) = all-open x j

  yes-keeps : (k x j : Nat) → j ≤ x → keeps (up-to-yes k) x j ≡ ((x - j) == (x - k))
  yes-keeps zero    zero    zero    h = refl
  yes-keeps (suc k) zero    zero    h = refl
  yes-keeps k       zero    (suc j) h = ⊥-elim h
  yes-keeps zero    (suc x) zero    h = sym (sure x)
  yes-keeps (suc k) (suc x) zero    h = sym (larger x (x - k) (less x k))
  yes-keeps zero    (suc x) (suc j) h = sym (smaller x (x - j) (less x j))
  yes-keeps (suc k) (suc x) (suc j) h = yes-keeps k x j h

  no-keeps : (k x j : Nat) → j ≤ x → keeps (only-no k) x j ≡ (((x - j) == 0) || not (x == ((x - j) + k)))
  no-keeps k       zero    zero    h = refl
  no-keeps k       zero    (suc j) h = ⊥-elim h
  no-keeps zero    (suc x) zero    h = sym (cong not (trans (cong (x ==_) (+0 x)) (sure x)))
  no-keeps (suc k) (suc x) zero    h = sym (cong not (much-more x k))
  no-keeps zero    (suc x) (suc j) h = trans (all-open x j) (sym (trans (cong (λ b → ((x - j) == 0) || not b) (trans (cong (suc x ==_) (+0 (x - j))) (larger x (x - j) (less x j)))) (or-true _)))
  no-keeps (suc k) (suc x) (suc j) h = trans (no-keeps k x j h) (sym (cong (λ n → ((x - j) == 0) || not (suc x == n)) (+suc (x - j) k)))

relative : (b k : Nat) → Supported (y-less k ∷ []) b × Supported (y-not-less k ∷ []) b
relative b k =
  (λ un → un (λ _ → nothing) (up-to-yes k) λ x y x≤ y≤ → trans (cong (_&& _) (all-open b (b - x)))
    (trans (yes-keeps k x (x - y) (less x y)) (trans (cong (_== (x - k)) (back x y y≤)) (sym (and-true _))))) ,
  λ un → un (λ _ → nothing) (only-no k) λ x y x≤ y≤ → trans (cong (_&& _) (all-open b (b - x)))
    (trans (no-keeps k x (x - y) (less x y)) (trans (cong (λ y → (y == 0) || not (x == (y + k))) (back x y y≤)) (sym (and-true _))))

-- One exclusion in one branch: names, or else the guard
one-exclusion : (s : Supply) (u v b t c fuel : Nat) → interpret s (not-both u v ∷ []) b t c fuel ≡ nothing → ⊥
one-exclusion s u v b t c fuel with names? (meant (not-both u v ∷ [])) b
... | inl _ = λ ()
... | inr _ with names? (meant []) b
...   | inl _  = λ ()
...   | inr un = λ _ → un (λ _ → nothing) (λ _ → nothing) λ x y _ _ → trans (cong (_&& _) (all-open b (b - x))) (all-open x (x - y))

------------------------------------------------------------------------
-- 2. The hidden x and y. A pair (x + y , z) is all that a user sees.

-- With the target they are known: x + 2y + 1 + 3z less x + y less 1 + 3z is y.
recover : (t : Nat) → Nat × Nat → Nat × Nat
recover t (n , z) = n - y , y
  where y = (t - suc (z + (z + z))) - n

private
  take-off : (a n : Nat) → ((a + n) - n) ≡ a
  take-off a zero    = +0 a
  take-off a (suc n) = trans (cong (_- suc n) (+suc a n)) (take-off a n)

  assoc : (a b c : Nat) → ((a + b) + c) ≡ (a + (b + c))
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  comm : (a b : Nat) → (a + b) ≡ (b + a)
  comm a zero    = +0 a
  comm a (suc b) = trans (+suc a b) (cong suc (comm a b))

recovered : (x y z : Nat) → recover (weight x y z) (shown (x , y , z)) ≡ (x , y)
recovered x y z = trans (cong (λ v → (x + y) - v , v) is-y) (cong (_, y) (take-off x y))
  where
  w = z + (z + z)
  is-y : ((weight x y z - suc w) - (x + y)) ≡ y
  is-y = trans (cong (λ n → (n - suc w) - (x + y)) (trans (assoc x (suc (y + y)) w) (trans (+suc x ((y + y) + w)) (trans (cong suc (sym (assoc x (y + y) w))) (sym (+suc (x + (y + y)) w))))))
    (trans (cong (_- (x + y)) (take-off (x + (y + y)) (suc w)))
    (trans (cong (_- (x + y)) (trans (sym (assoc x y y)) (comm (x + y) y))) (take-off y (x + y))))

-- So two rows for the same target that look the same are the same.
same-row : (x y z x′ y′ z′ : Nat) → weight x y z ≡ weight x′ y′ z′ → shown (x , y , z) ≡ shown (x′ , y′ , z′) → (x , y) ≡ (x′ , y′)
same-row x y z x′ y′ z′ e f = trans (sym (recovered x y z)) (trans (cong (λ t → recover t (shown (x , y , z))) e) (trans (cong (recover (weight x′ y′ z′)) f) (recovered x′ y′ z′)))

-- Without the target they aren't known: (2 , 0) and (1 , 1) look the same, with targets 3 and 4.
unknown : (shown (2 , 0 , 0) ≡ shown (1 , 1 , 0)) × (weight 2 0 0 ≡ 3) × (weight 1 1 0 ≡ 4)
unknown = refl , refl , refl

no-reader : (f : Nat × Nat → Nat × Nat) → ((x y z : Nat) → y ≤ x → f (shown (x , y , z)) ≡ (x , y)) → ⊥
no-reader f h = no-one (cong snd (trans (sym (h 2 0 0 tt)) (h 1 1 0 tt)))
  where
  no-one : 0 ≡ 1 → ⊥
  no-one ()
