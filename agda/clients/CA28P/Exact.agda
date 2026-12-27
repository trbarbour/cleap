{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28P, the theorems. For any three blocks, whatever their names, selections and
-- conditions: a list of the tuples that at least one of them shows, each once, together with
-- the three pairs is as long as the three blocks together with the triple. Nothing is
-- subtracted in that statement. Each overlap is a joint block, with a row for each shared tuple.
module CA28P.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong)
open import CA13H.Language using (Val ; _≐_ ; Problem ; _⇔_)
open import CA15C.Finite using (size ; val-discrete)
open import CA15D.Rows using (map)
open import CA21J.Tuples using (Selection)
open import CA27F.Exact using (Shows ; joint-exact ; Lists ; shown ; shown-lists ; tuples-right ; union ; union-lists ; sum)
open import CA27F.Union
open import CA28P.Lists
open import CA28P.Three

private variable
  A B : Set
  j : Nat

------------------------------------------------------------------------
-- 1. What the triple shows

triple-exact : (a b c : Block j) (v : Val j) → Shows (triple a b c) v ⇔ ((Shows a v × Shows b v) × Shows c v)
triple-exact a b c v = (λ s → let p , q = fst (joint-exact (joint a b) c v) s in fst (joint-exact a b v) p , q)
                     , λ (p , q) → snd (joint-exact (joint a b) c v) (snd (joint-exact a b v) p , q)

-- At least one of the three
Any : Block j → Block j → Block j → Val j → Set
Any a b c v = (Shows a v ⊎ Shows b v) ⊎ Shows c v

------------------------------------------------------------------------
-- 2. The numbers

private
  plus-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  plus-suc zero    n = refl
  plus-suc (suc m) n = cong suc (plus-suc m n)

  plus-zero : (m : Nat) → m + 0 ≡ m
  plus-zero zero    = refl
  plus-zero (suc m) = cong suc (plus-zero m)

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a zero    c = refl
  swap a (suc b) c = trans (plus-suc a (b + c)) (cong suc (swap a b c))

  taken-back : (m n : Nat) → (m + n) - n ≡ m
  taken-back m zero    = plus-zero m
  taken-back m (suc n) = trans (cong (_- suc n) (plus-suc m n)) (taken-back m n)

  -- u is the union of all three, v that of the first two, and w what v has in common with the third.
  balance : (u v w a b c ab ac bc t : Nat) → u + w ≡ v + c → w + t ≡ ac + bc → v + ab ≡ a + b → u + ((ab + ac) + bc) ≡ ((a + b) + c) + t
  balance u v w a b c ab ac bc t with-third in-common first-two =
    trans (cong (u +_) (trans (assoc ab ac bc) (trans (cong (ab +_) (sym in-common)) (swap ab w t))))
    (trans (sym (assoc u w (ab + t)))
    (trans (cong (_+ (ab + t)) with-third)
    (trans (assoc v c (ab + t))
    (trans (cong (v +_) (swap c ab t))
    (trans (sym (assoc v ab (c + t)))
    (trans (cong (_+ (c + t)) first-two) (sym (assoc (a + b) c t))))))))

module _ (a b c : Block j) where

  private
    d : Discrete (Val j)
    d = val-discrete j
    n = numbers-of a b c

    -- What the third block has in common with one of the first two
    shared : Σ (List (Val j)) (Listing d (λ v → Shows (joint a c) v ⊎ Shows (joint b c) v))
    shared = united d (shown (joint a c)) (shown (joint b c)) (shown-lists (joint a c)) (shown-lists (joint b c))

    W = fst shared

    -- The two pairs with the third block have the triple in common.
    triple-common : Listing d (λ v → Shows (joint a c) v × Shows (joint b c) v) (shown (triple a b c))
    triple-common = fst T , λ v → (λ m → let (p , q) , r = fst (triple-exact a b c v) (fst (snd T v) m) in snd (joint-exact a c v) (p , r) , snd (joint-exact b c v) (q , r))
                                , λ (s , t) → let p , r = fst (joint-exact a c v) s ; q , _ = fst (joint-exact b c v) t in snd (snd T v) (snd (triple-exact a b c v) ((p , q) , r))
      where T = shown-lists (triple a b c)

    shared-with-third : Listing d (λ v → (Shows a v ⊎ Shows b v) × Shows c v) W
    shared-with-third = fst (snd shared) , λ v → (λ m → into v (fst (snd (snd shared) v) m)) , λ s → snd (snd (snd shared) v) (back v s)
      where
      into : (v : Val j) → Shows (joint a c) v ⊎ Shows (joint b c) v → (Shows a v ⊎ Shows b v) × Shows c v
      into v (inl s) = let p , r = fst (joint-exact a c v) s in inl p , r
      into v (inr s) = let q , r = fst (joint-exact b c v) s in inr q , r
      back : (v : Val j) → (Shows a v ⊎ Shows b v) × Shows c v → Shows (joint a c) v ⊎ Shows (joint b c) v
      back v (inl p , r) = inl (snd (joint-exact a c v) (p , r))
      back v (inr q , r) = inr (snd (joint-exact b c v) (q , r))

    sums : {m m′ n n′ : Nat} → m ≡ m′ → n ≡ n′ → m + n ≡ m′ + n′
    sums refl refl = refl

    number : (e : Block j) → size (shown e) ≡ tuples e
    number e = tuples-right e (shown e) (shown-lists e)

  -- For any list of the union: union + pairs = blocks + triple
  sum-of-three : (us : List (Val j)) → Lists (Any a b c) us → size us + pairs n ≡ alone n + all-three n
  sum-of-three us U = balance (size us) (size (union a b)) (size W) (tuples a) (tuples b) (tuples c) (tuples (joint a b)) (tuples (joint a c)) (tuples (joint b c)) (tuples (triple a b c))
    (trans (either-and-both d (union a b) (shown c) us W (union-lists a b) (shown-lists c) U shared-with-third) (cong (size (union a b) +_) (number c)))
    (trans (cong (size W +_) (sym (number (triple a b c))))
      (trans (either-and-both d (shown (joint a c)) (shown (joint b c)) W (shown (triple a b c)) (shown-lists (joint a c)) (shown-lists (joint b c)) (snd shared) triple-common) (sums (number (joint a c)) (number (joint b c)))))
    (sum a b (union a b) (union-lists a b))

  -- So the computed number is the length of any such list, and there is one.
  any-right : (us : List (Val j)) → Lists (Any a b c) us → size us ≡ in-any a b c
  any-right us U = trans (sym (taken-back (size us) (pairs n))) (cong (_- pairs n) (sum-of-three us U))

  union-of-three : Σ (List (Val j)) (Lists (Any a b c))
  union-of-three = united d (union a b) (shown c) (union-lists a b) (shown-lists c)

  -- If two of the blocks have no tuple in common, the triple has none, and needn't be solved.
  no-pair-no-triple : tuples (joint a b) ≡ 0 → tuples (triple a b c) ≡ 0
  no-pair-no-triple e = trans (sym (number (triple a b c))) (by (shown (triple a b c)) λ v m → nobody (shown (joint a b)) (trans (number (joint a b)) e) v
      (snd (snd (shown-lists (joint a b)) v) (fst (joint-exact (joint a b) c v) (fst (snd (shown-lists (triple a b c)) v) m) .fst)))
    where
    nobody : (xs : List (Val j)) → size xs ≡ 0 → (v : Val j) → v ∈ xs → ⊥
    nobody [] e v ()
    by : (xs : List (Val j)) → ((v : Val j) → v ∈ xs → ⊥) → size xs ≡ 0
    by []       h = refl
    by (x ∷ xs) h = ⊥-elim (h x (inl refl))

------------------------------------------------------------------------
-- 3. How large the joint blocks are: all names and conditions, and j equations for each join

private
  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-equations : (w j : Nat) (s t : Selection w j) → size (equations w j s t) ≡ j
  size-equations w zero    s       t       = refl
  size-equations w (suc j) (s , _) (t , _) = cong suc (size-equations w j s t)

joint-extent : (a b : Block j) → (names (joint a b) ≡ names b + names a) × (size (says (joint a b)) ≡ j + (size (says a) + size (says b)))
joint-extent {j} (block w₁ s₁ ds₁) (block w₂ s₂ ds₂) = refl
  , trans (size-++ (equations (w₂ + w₁) j _ _) _) (trans (cong (_+ size (map _ ds₁ ++ map _ ds₂)) (size-equations (w₂ + w₁) j _ _))
    (cong (j +_) (trans (size-++ (map _ ds₁) (map _ ds₂)) (sums (size-map _ ds₁) (size-map _ ds₂)))))
  where
  sums : {m m′ n n′ : Nat} → m ≡ m′ → n ≡ n′ → m + n ≡ m′ + n′
  sums refl refl = refl

triple-extent : (a b c : Block j) → (names (triple a b c) ≡ names c + (names b + names a))
              × (size (says (triple a b c)) ≡ j + ((j + (size (says a) + size (says b))) + size (says c)))
triple-extent {j} a b c = refl , trans (snd (joint-extent (joint a b) c)) (cong (λ n → j + (n + size (says c))) (snd (joint-extent a b)))
