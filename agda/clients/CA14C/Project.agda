{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14C, returning a part of the row. A visible part comes back once for each way
-- to fill the hidden places. So its copies are counted by a sum over the hidden rows,
-- and the counts of all visible parts add up to the number of models.
module CA14C.Project where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order

private variable
  A B : Set

-- `true` for a place that is returned
Mask : Nat → Set
Mask = Bits

shown hidden : (n : Nat) → Mask n → Nat
shown zero    _           = zero
shown (suc n) (true , m)  = suc (shown n m)
shown (suc n) (false , m) = shown n m
hidden zero    _           = zero
hidden (suc n) (true , m)  = hidden n m
hidden (suc n) (false , m) = suc (hidden n m)

see : (n : Nat) (m : Mask n) → Bits n → Bits (shown n m)
see zero    _           ρ       = tt
see (suc n) (true , m)  (b , ρ) = b , see n m ρ
see (suc n) (false , m) (b , ρ) = see n m ρ

rest : (n : Nat) (m : Mask n) → Bits n → Bits (hidden n m)
rest zero    _           ρ       = tt
rest (suc n) (true , m)  (b , ρ) = rest n m ρ
rest (suc n) (false , m) (b , ρ) = b , rest n m ρ

fill : (n : Nat) (m : Mask n) → Bits (shown n m) → Bits (hidden n m) → Bits n
fill zero    _           v       h       = tt
fill (suc n) (true , m)  (b , v) h       = b , fill n m v h
fill (suc n) (false , m) v       (b , h) = b , fill n m v h

fill-back : (n : Nat) (m : Mask n) (ρ : Bits n) → fill n m (see n m ρ) (rest n m ρ) ≡ ρ
fill-back zero    _           ρ       = refl
fill-back (suc n) (true , m)  (b , ρ) = cong (b ,_) (fill-back n m ρ)
fill-back (suc n) (false , m) (b , ρ) = cong (b ,_) (fill-back n m ρ)

see-fill : (n : Nat) (m : Mask n) (v : Bits (shown n m)) (h : Bits (hidden n m)) → see n m (fill n m v h) ≡ v
see-fill zero    _           v       h       = refl
see-fill (suc n) (true , m)  (b , v) h       = cong (b ,_) (see-fill n m v h)
see-fill (suc n) (false , m) v       (b , h) = see-fill n m v h

rest-fill : (n : Nat) (m : Mask n) (v : Bits (shown n m)) (h : Bits (hidden n m)) → rest n m (fill n m v h) ≡ h
rest-fill zero    _           v       h       = refl
rest-fill (suc n) (true , m)  (b , v) h       = rest-fill n m v h
rest-fill (suc n) (false , m) v       (b , h) = cong (b ,_) (rest-fill n m v h)

------------------------------------------------------------------------
-- One path for each extension that satisfies the conjunction

private
  Σ-same : {P : A → Set} → ((a : A) (p q : P a) → p ≡ q) → {x y : Σ A P} → fst x ≡ fst y → x ≡ y
  Σ-same {P = P} only {a , p} {.a , q} refl = cong {A = P a} (a ,_) (only a p q)

module _ (n : Nat) (m : Mask n) (gs : Guards n) (v : Bits (shown n m)) where

  extensions : (Σ (Bits n) λ ρ → Sat n ρ gs × (see n m ρ ≡ v)) ≅ Σ (Bits (hidden n m)) λ h → Sat n (fill n m v h) gs
  extensions = iso
    (λ { (ρ , s , e) → rest n m ρ , subst (λ σ → Sat n σ gs) (sym (whole ρ e)) s })
    (λ { (h , s) → fill n m v h , s , see-fill n m v h })
    (λ { (ρ , s , e) → Σ-same only (whole ρ e) })
    (λ { (h , s) → Σ-same (λ h → Sat-unique n (fill n m v h) gs) (rest-fill n m v h) })
    where
    whole : (ρ : Bits n) → see n m ρ ≡ v → fill n m v (rest n m ρ) ≡ ρ
    whole ρ e = trans (cong (λ v → fill n m v (rest n m ρ)) (sym e)) (fill-back n m ρ)
    only : (ρ : Bits n) (p q : Sat n ρ gs × (see n m ρ ≡ v)) → p ≡ q
    only ρ (s , e) (s′ , e′) = pair (Sat-unique n ρ gs s s′) (unique (bits≟ (shown n m)) e e′)
      where
      pair : s ≡ s′ → e ≡ e′ → (s , e) ≡ (s′ , e′)
      pair refl refl = refl

  visible-paths : (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks
                → Derivation δ (program n ks gs (see n m)) v ≅ Σ (Bits (hidden n m)) λ h → Sat n (fill n m v h) gs
  visible-paths δ ks d u = result-paths n δ ks d u gs (see n m) v ∘≅ extensions

------------------------------------------------------------------------
-- The same in numbers

tick : Bool → Nat → Nat
tick true  k = suc k
tick false k = k

number : (A → Bool) → List A → Nat
number p []       = 0
number p (x ∷ xs) = tick (p x) (number p xs)

size : List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

total : List A → (A → Nat) → Nat
total []       f = 0
total (x ∷ xs) f = f x + total xs f

same-row : (n : Nat) → Bits n → Bits n → Bool
same-row zero    _       _       = true
same-row (suc n) (a , σ) (b , ρ) = same-bit a b && same-row n σ ρ

copies : (n : Nat) → Bits n → List (Bits n) → Nat
copies n v = number (same-row n v)

number-cong : {p q : A → Bool} → ((x : A) → p x ≡ q x) → (xs : List A) → number p xs ≡ number q xs
number-cong e []       = refl
number-cong {p = p} {q = q} e (x ∷ xs) = trans (cong (λ b → tick b (number p xs)) (e x)) (cong (tick (q x)) (number-cong e xs))

number-++ : (p : A → Bool) (xs ys : List A) → number p (xs ++ ys) ≡ number p xs + number p ys
number-++ p []       ys = refl
number-++ p (x ∷ xs) ys with p x
... | true  = cong suc (number-++ p xs ys)
... | false = number-++ p xs ys

number-map : (p : B → Bool) (f : A → B) (xs : List A) → number p (map f xs) ≡ number (λ x → p (f x)) xs
number-map p f []       = refl
number-map p f (x ∷ xs) = cong (tick (p (f x))) (number-map p f xs)

number-select : (p q : A → Bool) (xs : List A) → number q (select p xs) ≡ number (λ x → p x && q x) xs
number-select p q []       = refl
number-select p q (x ∷ xs) with p x
... | true  = cong (tick (q x)) (number-select p q xs)
... | false = number-select p q xs

number-none : (xs : List A) → number (λ _ → false) xs ≡ 0
number-none []       = refl
number-none (x ∷ xs) = number-none xs

size-select : (p : A → Bool) (xs : List A) → size (select p xs) ≡ number p xs
size-select p []       = refl
size-select p (x ∷ xs) with p x
... | true  = cong suc (size-select p xs)
... | false = size-select p xs

private
  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  plus refl refl = refl

  crossed : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  crossed a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_)
    (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  &&-false : (p : Bool) → (p && false) ≡ false
  &&-false true  = refl
  &&-false false = refl

number-rows : (n : Nat) (p : Bits (suc n) → Bool)
            → number p (rows (suc n)) ≡ number (λ ρ → p (false , ρ)) (rows n) + number (λ ρ → p (true , ρ)) (rows n)
number-rows n p = trans (number-++ p (map (false ,_) (rows n)) _) (plus (number-map p (false ,_) (rows n)) (number-map p (true ,_) (rows n)))

-- The rows that show `v`, whatever is asked of them
extended : (n : Nat) (m : Mask n) (p : Bits n → Bool) (v : Bits (shown n m))
         → number (λ ρ → p ρ && same-row (shown n m) v (see n m ρ)) (rows n) ≡ number (λ h → p (fill n m v h)) (rows (hidden n m))
extended zero    _           p v           = cong (λ b → tick b 0) (&&-true (p tt))
  where
  &&-true : (p : Bool) → (p && true) ≡ p
  &&-true true  = refl
  &&-true false = refl
extended (suc n) (true , m)  p (false , v) = trans (number-rows n _) (trans
  (plus (extended n m (λ ρ → p (false , ρ)) v) (trans (number-cong (λ ρ → &&-false (p (true , ρ))) (rows n)) (number-none (rows n)))) (+-zero _))
extended (suc n) (true , m)  p (true , v)  = trans (number-rows n _)
  (plus (trans (number-cong (λ ρ → &&-false (p (false , ρ))) (rows n)) (number-none (rows n))) (extended n m (λ ρ → p (true , ρ)) v))
extended (suc n) (false , m) p v           = trans (number-rows n _) (trans
  (plus (extended n m (λ ρ → p (false , ρ)) v) (extended n m (λ ρ → p (true , ρ)) v)) (sym (number-rows (hidden n m) _)))

total-++ : (xs ys : List A) (f : A → Nat) → total (xs ++ ys) f ≡ total xs f + total ys f
total-++ []       ys f = refl
total-++ (x ∷ xs) ys f = trans (cong (f x +_) (total-++ xs ys f)) (sym (+-assoc (f x) (total xs f) (total ys f)))

total-map : (g : A → B) (xs : List A) (f : B → Nat) → total (map g xs) f ≡ total xs (λ x → f (g x))
total-map g []       f = refl
total-map g (x ∷ xs) f = cong (f (g x) +_) (total-map g xs f)

total-plus : (xs : List A) (f g : A → Nat) → total xs (λ x → f x + g x) ≡ total xs f + total xs g
total-plus []       f g = refl
total-plus (x ∷ xs) f g = trans (cong ((f x + g x) +_) (total-plus xs f g)) (crossed (f x) (g x) (total xs f) (total xs g))

total-cong : (xs : List A) {f g : A → Nat} → ((x : A) → f x ≡ g x) → total xs f ≡ total xs g
total-cong []       e = refl
total-cong (x ∷ xs) e = plus (e x) (total-cong xs e)

-- Every row is counted under its own visible part, and only there.
regrouped : (n : Nat) (m : Mask n) (p : Bits n → Bool)
          → total (rows (shown n m)) (λ v → number (λ h → p (fill n m v h)) (rows (hidden n m))) ≡ number p (rows n)
regrouped zero    _           p = +-zero _
regrouped (suc n) (true , m)  p = trans (total-++ (half false) (half true) all) (trans (plus (side false) (side true)) (sym (number-rows n p)))
  where
  half : Bool → List (Bits (suc (shown n m)))
  half b = map (b ,_) (rows (shown n m))
  all : Bits (suc (shown n m)) → Nat
  all (b , v) = number (λ h → p (b , fill n m v h)) (rows (hidden n m))
  side : (b : Bool) → total (half b) all ≡ number (λ ρ → p (b , ρ)) (rows n)
  side b = trans (total-map (b ,_) (rows (shown n m)) all) (regrouped n m (λ ρ → p (b , ρ)))
regrouped (suc n) (false , m) p = trans (total-cong (rows (shown n m)) (λ v → number-rows (hidden n m) _)) (trans
  (total-plus (rows (shown n m)) _ _)
  (trans (plus (regrouped n m (λ ρ → p (false , ρ))) (regrouped n m (λ ρ → p (true , ρ)))) (sym (number-rows n p))))

module _ (n : Nat) (m : Mask n) (gs : Guards n) where

  -- How many hidden rows complete `v` to a model
  completions : Bits (shown n m) → Nat
  completions v = number (λ h → satisfies n gs (fill n m v h)) (rows (hidden n m))

  model-copies : (v : Bits (shown n m)) → copies (shown n m) v (map (see n m) (models n gs)) ≡ completions v
  model-copies v = trans (number-map _ (see n m) (models n gs)) (trans (number-select (satisfies n gs) _ (rows n)) (extended n m (satisfies n gs) v))

  model-total : total (rows (shown n m)) completions ≡ size (models n gs)
  model-total = trans (regrouped n m (satisfies n gs)) (sym (size-select (satisfies n gs) (rows n)))

  -- And so for what the search returns
  answer-copies : (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → (f : Nat) → n ≤ f → (v : Bits (shown n m))
                → copies (shown n m) v (answers (search f δ (program n ks gs (see n m)))) ≡ completions v
  answer-copies δ ks d u f p v = trans (cong (λ o → copies (shown n m) v (answers o)) (ordered n δ ks d u gs (see n m) f p)) (model-copies v)
