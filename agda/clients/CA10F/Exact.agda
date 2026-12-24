{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F: which answers there are, for every number. An answer is described by
-- inequalities alone, and the closed form of CA10F.Closed isn't mentioned in the
-- statements at the end. Each position of an exhausted run is one of the
-- inequalities' solutions, and through CA8's certificate so is each source derivation.
module CA10F.Exact where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_)
open import Search.Certificate using (Translation; complete)
open import Agda.Builtin.Nat using (_*_)
open import CA10F.Workload
open import CA10F.Linked
open import CA10F.Closed

------------------------------------------------------------------------
-- Inequalities

≤-prop : (m n : Nat) (p q : m ≤ n) → p ≡ q
≤-prop zero    n       p q = refl
≤-prop (suc m) (suc n) p q = ≤-prop m n p q

≤-trans : (k m n : Nat) → k ≤ m → m ≤ n → k ≤ n
≤-trans zero    m       n       p q = tt
≤-trans (suc k) (suc m) (suc n) p q = ≤-trans k m n p q

private
  zero≢suc : {n : Nat} → zero ≡ suc n → ⊥
  zero≢suc e = subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt

  not-above : (n : Nat) → suc n ≤ n → ⊥
  not-above (suc n) p = not-above n p

  split-≤ : (x m : Nat) → x ≤ suc m → (suc m ≡ x) ⊎ (x ≤ m)
  split-≤ zero          m       p = inr tt
  split-≤ (suc zero)    zero    p = inl refl
  split-≤ (suc x)       (suc m) p with split-≤ x m p
  ... | inl e = inl (cong suc e)
  ... | inr q = inr q

------------------------------------------------------------------------
-- The numbers from m down to 0: each of them once

down : Nat → List Nat
down zero    = zero ∷ []
down (suc m) = suc m ∷ down m

private
  one-of : (m x : Nat) → (suc m ≡ x) ⊎ (x ≤ m) → x ≤ suc m
  one-of m x (inl e) = subst (_≤ suc m) e (≤-refl m)
  one-of m x (inr p) = ≤-suc x m p

  only-one : (m x : Nat) (p q : (suc m ≡ x) ⊎ (x ≤ m)) → p ≡ q
  only-one m x (inl e) (inl f) = cong inl (unique _≟_ e f)
  only-one m x (inl e) (inr q) = ⊥-elim (not-above m (subst (_≤ m) (sym e) q))
  only-one m x (inr p) (inl f) = ⊥-elim (not-above m (subst (_≤ m) (sym f) p))
  only-one m x (inr p) (inr q) = cong inr (≤-prop x m p q)

  only-zero : (x : Nat) → (zero ≡ x) ⊎ ⊥ ≅ x ≤ zero
  only-zero zero    = iso (λ _ → tt) (λ _ → inl refl) (λ { (inl e) → cong inl (unique _≟_ refl e) }) (λ _ → refl)
  only-zero (suc x) = iso (λ { (inl e) → zero≢suc e }) (λ ()) (λ { (inl e) → ⊥-elim (zero≢suc e) }) (λ ())

down≅ : (m x : Nat) → x ∈ down m ≅ x ≤ m
down≅ zero    x = only-zero x
down≅ (suc m) x = (id≅ ⊎≅ down≅ m x) ∘≅ iso (one-of m x) (split-≤ x m) (λ p → only-one m x _ p) (λ q → ≤-prop x (suc m) _ q)

------------------------------------------------------------------------
-- With enough fuel, a walk is an enumeration

private
  _⧺[] : {A : Set} (xs : List A) → (xs ++ []) ≡ xs
  [] ⧺[]       = refl
  (x ∷ xs) ⧺[] = cong (x ∷_) (xs ⧺[])

  joined : {A : Set} {o o′ : Outcome A} {xs ys : List A} → o ≡ outcome xs exhausted → o′ ≡ outcome ys exhausted
         → join o o′ ≡ outcome (xs ++ ys) exhausted
  joined refl refl = refl

  -- The rest needs `c` of its own, after any number drawn.
  enough : {A : Set} (c m f : Nat) (K : Nat → Nat → Outcome A) (L : Nat → List A) → (m + c) ≤ f
         → ((x g : Nat) → c ≤ g → K x g ≡ outcome (L x) exhausted) → walk f m K ≡ outcome (each (down m) L) exhausted
  enough c zero    f       K L e h = trans (h zero f e) (cong (λ xs → outcome xs exhausted) (sym (L zero ⧺[])))
  enough c (suc m) (suc f) K L e h = joined (h (suc m) f (≤-trans c (m + c) f (more m c) e)) (enough c m f K L e h)
    where
    more : (m c : Nat) → c ≤ (m + c)
    more zero    c = ≤-refl c
    more (suc m) c = ≤-suc c (m + c) (more m c)

  -- The rest needs the number drawn. One choice more than the greatest number is enough.
  enough-shared : {A : Set} (m f : Nat) (K : Nat → Nat → Outcome A) (L : Nat → List A) → suc m ≤ f
                → ((x g : Nat) → x ≤ g → K x g ≡ outcome (L x) exhausted) → walk f m K ≡ outcome (each (down m) L) exhausted
  enough-shared zero    f       K L e h = trans (h zero f tt) (cong (λ xs → outcome xs exhausted) (sym (L zero ⧺[])))
  enough-shared (suc m) (suc f) K L e h = joined (h (suc m) f e) (enough-shared m f K L e h)

  +0 : (m f : Nat) → m ≤ f → (m + zero) ≤ f
  +0 zero    f       p = tt
  +0 (suc m) (suc f) p = +0 m f p

  chosen : {A : Set} (k : Nat → A) (m f : Nat) → m ≤ f
         → walk f m (λ y _ → single (k y)) ≡ outcome (each (down m) λ y → one (k y)) exhausted
  chosen k m f p = enough zero m f _ (λ y → one (k y)) (+0 m f p) λ _ _ _ → refl

-- The bags, as nested enumerations in the order of the search.
pairs loose-pairs : Nat → List (Nat × Nat)
pairs       n = each (down n) λ x → each (down x) λ y → one (x , y)
loose-pairs n = each (down n) λ x → each (down n) λ b → each (down b) λ y → one (x , y)

pairs-found : (n fuel : Nat) → suc n ≤ fuel → result full n fuel ≡ outcome (pairs n) exhausted
pairs-found n fuel e = trans (closed full n fuel) (enough-shared n fuel _ _ e λ x g p → chosen (x ,_) x g p)

firsts-found : (n fuel : Nat) → n ≤ fuel → result lazy-first n fuel ≡ outcome (each (down n) one) exhausted
firsts-found n fuel e = trans (closed lazy-first n fuel) (chosen (λ x → x) n fuel e)

seconds-found : (n fuel : Nat) → suc n ≤ fuel → result lazy-second n fuel ≡ outcome (each (down n) λ x → each (down x) one) exhausted
seconds-found n fuel e = trans (closed lazy-second n fuel) (enough-shared n fuel _ _ e λ x g p → chosen (λ y → y) x g p)

loose-found : (n fuel : Nat) → (n + suc n) ≤ fuel → result independent n fuel ≡ outcome (loose-pairs n) exhausted
loose-found n fuel e = trans (closed independent n fuel)
  (enough (suc n) n fuel _ _ e λ x g p → enough-shared n g _ _ p λ b h q → chosen (x ,_) b h q)

------------------------------------------------------------------------
-- The same bags, by inequalities

private
  both≡ : {a b c d : Nat} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  both≡ refl refl = refl

  -- An equation of pairs is two equations.
  fields : {a b c d : Nat} → ((a , b) ∈ one (c , d)) ≅ (c ≡ a) × (d ≡ b)
  fields = ∈-one ∘≅ iso (λ e → cong fst e , cong snd e) (λ { (e , f) → both≡ e f }) back forth
    where
    back : {x y : Nat × Nat} (e : x ≡ y) → both≡ (cong fst e) (cong snd e) ≡ e
    back refl = refl
    forth : {a b c d : Nat} (p : (a ≡ c) × (b ≡ d)) → (cong fst (both≡ (fst p) (snd p)) , cong snd (both≡ (fst p) (snd p))) ≡ p
    forth (refl , refl) = refl

pairs≅ : (n a b : Nat) → (a , b) ∈ pairs n ≅ (b ≤ a) × (a ≤ n)
pairs≅ n a b = ∈-each (down n) _ ∘≅ Σ≅ (λ x → ×≅ (down≅ n x) (∈-each (down x) _ ∘≅ Σ≅ λ y → ×≅ (down≅ x y) fields)) ∘≅ iso
  (λ { (_ , p , _ , q , refl , refl) → q , p }) (λ { (q , p) → a , p , b , q , refl , refl })
  (λ { (_ , p , _ , q , refl , refl) → refl }) (λ _ → refl)

loose-pairs≅ : (n a b : Nat) → (a , b) ∈ loose-pairs n ≅ (a ≤ n) × Σ Nat λ c → (c ≤ n) × (b ≤ c)
loose-pairs≅ n a b =
  ∈-each (down n) _ ∘≅ Σ≅ (λ x → ×≅ (down≅ n x)
    (∈-each (down n) _ ∘≅ Σ≅ λ c → ×≅ (down≅ n c) (∈-each (down c) _ ∘≅ Σ≅ λ y → ×≅ (down≅ c y) fields))) ∘≅ iso
  (λ { (_ , p , c , r , _ , q , refl , refl) → p , c , r , q }) (λ { (p , c , r , q) → a , p , c , r , b , q , refl , refl })
  (λ { (_ , p , _ , _ , _ , _ , refl , refl) → refl }) (λ _ → refl)

private
  -- The source derivations of an exhausted run whose list is known.
  meaning : (f : Family) (n fuel : Nat) {xs : List _} → result f n fuel ≡ outcome xs exhausted
          → {v : _} → _yields_ {type f} (source-of f n) v ≅ v ∈ xs
  meaning f n fuel {xs} e {v} = flip≅ (subst (λ o → (x : Exhausted (status o)) → v ∈ answers o ≅ _yields_ {type f} (source-of f n) v) e
    (λ x → complete (certified f n fuel) x) tt)

-- For every number: the source yields exactly the pairs (a , b) with b ≤ a ≤ n, and
-- each in one way, since an inequality has one proof.
triangle-yields : (n a b : Nat) → _yields_ {type full} (source-of full n) (a , b) ≅ (b ≤ a) × (a ≤ n)
triangle-yields n a b = meaning full n (suc n) (pairs-found n (suc n) (≤-refl n)) ∘≅ pairs≅ n a b

-- With a bound of its own, one way for each bound that allows the second field.
loose-yields : (n a b : Nat) → _yields_ {type independent} (source-of independent n) (a , b) ≅ (a ≤ n) × Σ Nat λ c → (c ≤ n) × (b ≤ c)
loose-yields n a b = meaning independent n (n + suc n) (loose-found n (n + suc n) (≤-refl (n + suc n))) ∘≅ loose-pairs≅ n a b

-- (0 , 1) tells the two apart at every number but 0.
never-shared : (n : Nat) → _yields_ {type full} (source-of full n) (0 , 1) → ⊥
never-shared n d = fst (to (triangle-yields n 0 1) d)

unshared : (n : Nat) → _yields_ {type independent} (source-of independent (suc n)) (0 , 1)
unshared n = from (loose-yields (suc n) 0 1) (tt , 1 , tt , tt)

-- So the program with the second draw translates the source with one draw at no
-- number but 0, whatever proof is offered.
no-translation : (n : Nat) → Translation {type full} (source-of full (suc n)) (tree independent (suc n)) → ⊥
no-translation n t = never-shared (suc n) (from (t (0 , 1)) (to (translation-of independent (suc n) (0 , 1)) (unshared n)))

------------------------------------------------------------------------
-- How many

size : {A : Set} → List A → Nat
size []       = zero
size (_ ∷ xs) = suc (size xs)

triangular : Nat → Nat
triangular zero    = 1
triangular (suc n) = suc (suc n) + triangular n

private
  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ (size xs + size ys)
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  size-row : {A : Set} (k : Nat → A) (m : Nat) → size (each (down m) λ y → one (k y)) ≡ suc m
  size-row k zero    = refl
  size-row k (suc m) = cong suc (size-row k m)

  plus : {a b c d : Nat} → a ≡ b → c ≡ d → (a + c) ≡ (b + d)
  plus refl refl = refl

  +-suc : (m n : Nat) → (m + suc n) ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : (m n : Nat) → (m + n) ≡ (n + m)
  +-comm zero    n = sym (zero-right n)
    where
    zero-right : (n : Nat) → (n + zero) ≡ n
    zero-right zero    = refl
    zero-right (suc n) = cong suc (zero-right n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-assoc : (a b c : Nat) → ((a + b) + c) ≡ (a + (b + c))
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  *-suc : (m n : Nat) → (m * suc n) ≡ (m + (m * n))
  *-suc zero    n = refl
  *-suc (suc m) n = cong suc (trans (plus {n} refl (*-suc m n)) (trans (sym (+-assoc n m (m * n)))
    (trans (plus (+-comm n m) refl) (+-assoc m n (m * n)))))

pairs-size : (n : Nat) → size (pairs n) ≡ triangular n
pairs-size zero    = refl
pairs-size (suc n) = trans (size-++ (each (down (suc n)) λ y → one (suc n , y)) (pairs n)) (plus (size-row (suc n ,_) (suc n)) (pairs-size n))

-- Twice the count is (n + 1)(n + 2).
twice-triangular : (n : Nat) → (triangular n + triangular n) ≡ (suc n * suc (suc n))
twice-triangular zero    = refl
twice-triangular (suc n) = trans (rearrange (suc (suc n)) (triangular n))
  (trans (plus {a = suc (suc n) + suc (suc n)} refl (twice-triangular n)) (sym goal))
  where
  rearrange : (a b : Nat) → ((a + b) + (a + b)) ≡ ((a + a) + (b + b))
  rearrange a b = trans (+-assoc a b (a + b)) (trans (plus {a} refl (trans (sym (+-assoc b a b)) (trans (plus (+-comm b a) refl) (+-assoc a b b))))
    (sym (+-assoc a a (b + b))))
  goal : (suc (suc n) * suc (suc (suc n))) ≡ ((suc (suc n) + suc (suc n)) + (suc n * suc (suc n)))
  goal = trans (*-suc (suc (suc n)) (suc (suc n))) (sym (+-assoc (suc (suc n)) (suc (suc n)) (suc n * suc (suc n))))

------------------------------------------------------------------------
-- How much fuel: one more choice than the greatest number, and no less

private
  too-few : {A : Set} (m f : Nat) (K : Nat → Nat → Outcome A) → suc f ≤ m → status (walk f m K) ≡ cut
  too-few (suc m) zero    K e = refl
  too-few (suc m) (suc f) K e = after (status (K (suc m) f)) (too-few m f K e)
    where
    after : (s : Status) {t : Status} → t ≡ cut → both s t ≡ cut
    after exhausted e = e
    after cut       e = refl

full-needs-one-more : (n : Nat) → status (result full (suc n) (suc n)) ≡ cut
full-needs-one-more n = trans (cong status (closed full (suc n) (suc n)))
  (cong (λ s → both s (status (walk n n λ x f → walk f x λ y _ → single (x , y)))) (too-few (suc n) n (λ y _ → single (suc n , y)) (≤-refl n)))

lazy-first-needs-less : (n : Nat) → status (result lazy-first n n) ≡ exhausted
lazy-first-needs-less n = cong status (firsts-found n n (≤-refl n))
